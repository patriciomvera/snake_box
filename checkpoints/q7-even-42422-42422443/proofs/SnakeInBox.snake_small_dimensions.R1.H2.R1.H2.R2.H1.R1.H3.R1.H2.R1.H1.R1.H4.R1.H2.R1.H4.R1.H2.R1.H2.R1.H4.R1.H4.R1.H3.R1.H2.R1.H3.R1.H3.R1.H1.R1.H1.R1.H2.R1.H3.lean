import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 134153036005436) (lf 57349)) (node (lf 129204361715851) (lf 13825114190) (lf 129204361715851) (lf 129204361715851)) (node (lf 1062970472097464516) (lf 129755190755336) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449927727) (lf 7231925394598193938444) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217707533) (lf 3219847) (lf 120960775323736) (lf 42334217707533)) (node (lf 16443154611) (lf 8265060165114212745244) (lf 16443154611) (lf 16443154611)) (node (lf 65426780905495) (lf 1099000916034355242) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130803) (lf 945837291111645204) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046450943836164) (lf 6641611572038928285712) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115557187765) (lf 1117015860944044076) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321749) (lf 14496292952) (lf 6510321749) (lf 6510321749)) (node (lf 115457138689183988937637950) (lf 1098986069003108390) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730829) (lf 102266258800686) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466154191170060422) (lf 8855365002464456196160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 118753161838600) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 8707854092572713254962) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3211609) (lf 9002902928456405270596) (lf 872488965)) (node (lf 11142328850567594852366) (lf 136354072559706) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 9396019212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657386792662171752) (lf 7305757406889440149516) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 918820095555379332) (lf 11677491246) (lf 1062968266563846232) (lf 918820095555379332)) (node (lf 135252682399922) (lf 927837185984806956) (lf 135252682399922) (lf 135252682399922)) (node (lf 1777753) (lf 778296) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 8707745989688981749780) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159251) (lf 864770298930003984) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 7084387492795500675124) (lf 1581121) (lf 1581121)) (node (lf 1008927827197264028) (lf 1004423677276291154) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105473) (lf 846770192461004842) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 117659824472116) (lf 1319067) (lf 1319067)) (node (lf 14497161414) (lf 927851480038883400) (lf 14497161414) (lf 14497161414)) (node (lf 66528037642313) (lf 1062957271447273480) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391789) (lf 990899676335603768) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 8707836088069808390212) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 7379481341585722294300) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410953375891) (lf 9932890132) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 9002893890470824935436) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 100065222246416) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648923) (lf 918836583665713196) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930377) (lf 1004423675799896124) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007707) (lf 8117540251321749930004) (lf 1007707) (lf 1007707))) (node (node (lf 14698127515) (lf 9150593946049359642640) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 8265069185507607035956) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695200) (lf 882782497342062600) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248821441) (lf 115460130095146) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346525) (lf 105565599039546) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 8855419053356566134862) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 1098993765584617480) (lf 15906726059) (lf 15906726059)) (node (lf 3178809) (lf 990907372917112888) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10403029131) (lf 3457393) (lf 972886378143219782) (lf 10403029131)) (node (lf 1482805) (lf 8264979100320919928860) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 129757338239014) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 1062926485121990668) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570453523) (lf 7379400270195359711248) (lf 5570453523) (lf 5570453523)) (node (lf 4362575931) (lf 981894675969933356) (lf 4362575931) (lf 4362575931)) (node (lf 120410684874907) (lf 1099000917779185732) (lf 120410684874907) (lf 120410684874907)) (node (lf 7852499005) (lf 458790) (lf 7852499005) (lf 7852499005))) (node (node (lf 85837127663781805736230924) (lf 11677319212) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821735768226848834) (lf 8265006138411358617658) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106994141370981130044981282) (lf 93461307244552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 7305757427780161077298) (lf 3326217) (lf 3326217))) (node (node (lf 1876149) (lf 136352327729216) (lf 1876149) (lf 1876149)) (node (lf 59928551661581) (lf 14965587976) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693613) (lf 9002677717688710758412) (lf 7315693613) (lf 7315693613)) (node (lf 3178821) (lf 882808888037507132) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548869) (lf 3457359) (lf 972880880585080892) (lf 548869)) (node (lf 128655344099466) (lf 136353267253326) (lf 128655344099466) (lf 128655344099466)) (node (lf 8707854107422429315212) (lf 1004384090159480844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194319) (lf 8707664920497642422284) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 14764802140) (lf 81000834017453136196747268)) (node (lf 16443154581) (lf 963856087936303132) (lf 16443154581) (lf 16443154581)) (node (lf 135804250415315) (lf 1004410480989077554) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 1098959680723943444) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981059645553156100) (lf 6862999522521609830416) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 105565801365684) (lf 7600923345159537033262) (lf 105565801365684) (lf 105565801365684)) (node (lf 6510321693) (lf 14967079004) (lf 6510321693) (lf 6510321693)) (node (lf 2105567) (lf 14093533222) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939724) (lf 113261375242286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259987013) (lf 1080969471202066496) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007269) (lf 891816085010481160) (lf 2007269) (lf 2007269)) (node (lf 3490079) (lf 909830483788398648) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 115461874925636) (lf 4630618117)) (node (lf 1071961176664260750) (lf 783712100156801052) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 50033618231379) (lf 990896930777956364) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194349) (lf 8117414146134136815628) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154255887) (lf 16107044899) (lf 9003074078436385194076) (lf 3154255887)) (node (lf 66524279136309) (lf 864790088797028396) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348809) (lf 122610311200824) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445145505848) (lf 8707754996888236507156) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429905047) (lf 7600959357463881646096) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 7379562419573154644020) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 794719) (lf 1004423677678944344) (lf 794719) (lf 794719)) (node (lf 1056833) (lf 1062942977796014122) (lf 1056833) (lf 1056833))) (node (node (lf 1826977) (lf 136351522422836) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 1080973869248577608) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196222757368004680) (lf 990900775847247880) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359023) (lf 13288128568) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133315338245) (lf 3342691) (lf 9003002007648207601732) (lf 40133315338245)) (node (lf 133602945179827) (lf 9150368772665060474908) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089988771729391762) (lf 1062954525352886292) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 111060070252556) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224988445433233416) (lf 112159850332176) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816351084699) (lf 1116994970222805036) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354006221000) (lf 1099000917242314812) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315739) (lf 9003001981259928535060) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 98966515908636) (lf 14698111115) (lf 14698111115)) (node (lf 97926090784102505085681668) (lf 8265123228703135580212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942040) (lf 972854491231649800) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195139) (lf 129753781469226) (lf 3195139) (lf 3195139))) (node (node (lf 6510092321) (lf 119859250413626) (lf 6510092321) (lf 6510092321)) (node (lf 8634004080183119200394) (lf 1008926169741606996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 120953259130888) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 118754235842616) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624270987) (lf 3178869) (lf 9003074066341757288518) (lf 13624270987)) (node (lf 33538661834773) (lf 7600923335263932383260) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610181) (lf 1004406082405629994) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117027414004498612) (lf 9932423188) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161191059) (lf 8264843985735028801552) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 927853678659469356) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 13556768842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102023849557327932) (lf 882808885621522470) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 103914386186381) (lf 12885426220) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393167559) (lf 900822185693216826) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 93462246801416) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 7305793456577180106802) (lf 3326221) (lf 3326221))) (node (node (lf 10847144907794593103878) (lf 117661166649416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939107644646129676) (lf 122607492284424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 882782497342275596) (lf 132507057823949) (lf 132507057823949)) (node (lf 3293509) (lf 108864268189756) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 9003002003250161090620) (lf 1138821)) (node (lf 59926403964941) (lf 16107044948) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322848423038629232654) (lf 105012756152332) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911055) (lf 909804095509299212) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 3359103) (lf 16375513192) (lf 86321394720901)) (node (lf 31339772796951) (lf 1116978477548601372) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 1062972119552196658) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 8707709960891962720276) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 8855247882485865283600) (lf 85771907383428) (lf 85771907383428)) (node (lf 532543) (lf 8265042160611307880494) (lf 532543) (lf 532543)) (node (lf 105180088500219139439820828) (lf 15839256684) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2056415) (lf 15838576678) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 131953073193006) (lf 270351) (lf 270351)) (node (lf 57729259986953) (lf 8855419045659984740416) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 990895278289027080) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 990895278289027128) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 129755526299716) (lf 13221601413)) (node (lf 12953444497) (lf 918820090991181852) (lf 12953444497) (lf 12953444497)) (node (lf 63227757748243) (lf 1062972117002059788) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679251) (lf 7305793435686459179020) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 5637505059) (lf 5301985295) (lf 5301985295)) (node (lf 11511308769138242404404) (lf 1008905279020367916) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 66526963769429) (lf 134153237332024) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315284696) (lf 120956211920916) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3959660571) (lf 918813494458548240) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151776) (lf 900818887158333492) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843423) (lf 1062972122370768988) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 7748479281151949111338) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826971) (lf 112162400469046) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 9150666034429723279432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 13556596744) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 1062960569982206008) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1188989885118226438) (lf 3342697) (lf 115462009143366) (lf 1188989885118226438)) (node (lf 102816619585683) (lf 7527082315773431414812) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972369477) (lf 14965735462) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306159701) (lf 120955675049996) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956877) (lf 119856431841296) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029098) (lf 105558753935404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398278219) (lf 14966882372) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 846770192460890150) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 109961632350236) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840344261) (lf 8855274924974350483510) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909216) (lf 81367618715656) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3318163) (lf 9002983978956046925866) (lf 3318163) (lf 3318163))) (node (node (lf 12953329809) (lf 109964048269376) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688581) (lf 1117015860944044116) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194667) (lf 6567707499954620760076) (lf 7584194667) (lf 7584194667)) (node (lf 3350935) (lf 1062970465587003448) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7453250302387237781643) (lf 3252619) (lf 129755928952906) (lf 7453250302387237781643)) (node (lf 64325524332597) (lf 7527172387765978988572) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995510293) (lf 12819185706) (lf 51132995510293) (lf 51132995510293)) (node (lf 136355885383860) (lf 6567806583544469602324) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 14161240211) (lf 810727101253910544) (lf 14161240211) (lf 14161240211)) (node (lf 4362575925) (lf 963883575726948396) (lf 4362575925) (lf 4362575925)) (node (lf 53332555817045) (lf 1062960575552520266) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 990895278289027110) (lf 1056891) (lf 1056891))) (node (node (lf 103914654638229) (lf 688172) (lf 103914654638229) (lf 103914654638229)) (node (lf 118210990497927) (lf 9150593969139103825978) (lf 118210990497927) (lf 118210990497927)) (node (lf 1089999768121016514) (lf 891810587452260360) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3490065) (lf 108863597101106) (lf 3490065) (lf 3490065))) (node (node (lf 25841543503883) (lf 136352864600136) (lf 25841543503883) (lf 25841543503883)) (node (lf 112713566560397) (lf 122608163454984) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957302051020) (lf 76972793577484) (lf 131957302051020) (lf 131957302051020)) (node (lf 3227975) (lf 111063291478076) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 108864805060676) (lf 1204363)) (node (lf 11068532865973856059404) (lf 131955757547606) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 113813078204559) (lf 882810539720867852) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 76972793724940) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 3539327) (lf 9003002015344788996178) (lf 702640716170477700)) (node (lf 65424633258023) (lf 9150593952646429409308) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191327264458147414166) (lf 122608700391480) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 7748515297854340235284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 98966516703364) (lf 8264979093723850162192) (lf 98966516703364) (lf 98966516703364)) (node (lf 1581247) (lf 9150666020136072118318) (lf 1581247) (lf 1581247)) (node (lf 123709890863261) (lf 16376127604) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023615) (lf 129749620686886) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 109963242962996) (lf 188431) (lf 188431)) (node (lf 57730333745161) (lf 918844280784126024) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 13153894408) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 909834881834975288) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 945863680867319876) (lf 1543577607)) (node (lf 131954281660560) (lf 1080949679992438812) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438002440724053245970) (lf 105013293023252) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 7969876222341210996748) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 85771570872336) (lf 11745222795) (lf 11745222795)) (node (lf 33539064487979) (lf 900819985864507436) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691792317210438565960) (lf 12819333180) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140754200477912) (lf 7969939277134040809492) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 6107389979) (lf 1008885487811330064) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 8265060178308352278580) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1099008066416705644) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 107763548586026) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564815) (lf 119858981978166) (lf 1564815) (lf 1564815)) (node (lf 129207314784459) (lf 981897974504915022) (lf 129207314784459) (lf 129207314784459)) (node (lf 7181262891) (lf 851976) (lf 7181262891) (lf 7181262891)) (node (lf 3326259) (lf 852024) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033271307) (lf 3285391) (lf 129755660517446) (lf 5033271307)) (node (lf 1089973376620331187) (lf 8264952078723155656732) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 64327672045651) (lf 1826854) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131061) (lf 9002956940865608237068) (lf 8121131061) (lf 8121131061))) (node (node (lf 1543675923) (lf 702640709660016656) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 918844280247222316) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 107764958167108) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657936477) (lf 846774590507466790) (lf 8657936477) (lf 8657936477))) (node (node (lf 85837127537679366701088780) (lf 119857237147676) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8412634141899923931268) (lf 7379562422871689527354) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 945837291111350280) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 11945836594) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 117660629778496) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 9150593986731289870426) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722662957) (lf 81373255860236) (lf 62129722662957) (lf 62129722662957)) (node (lf 3473729) (lf 7305793462074738245692) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42332338626571) (lf 3473785) (lf 120960372670546) (lf 42332338626571)) (node (lf 12685058227) (lf 8265042150715703230492) (lf 12685058227) (lf 12685058227)) (node (lf 102762974726248130400632852) (lf 1004421475568648234) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 8707664924895688933396) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465171) (lf 79170474704912) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538661785629) (lf 136347495596076) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398294557) (lf 14093639762) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 13153894438) (lf 1007735) (lf 1007735))) (node (node (lf 121508719763613) (lf 16107044908) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023044231) (lf 8265042170506912530496) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258181) (lf 1062947375842476040) (lf 7047258181) (lf 7047258181)) (node (lf 3227925) (lf 120958225186866) (lf 3227925) (lf 3227925))) (node (node (lf 90068884532266470469812234) (lf 119860458373196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306960629957) (lf 1826824) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211051) (lf 93467883945996) (lf 7584211051) (lf 7584211051)) (node (lf 3195211) (lf 118759872987196) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 7969939299124273365052) (lf 90117)) (node (lf 102266259726474) (lf 119860592590926) (lf 102266259726474) (lf 102266259726474)) (node (lf 990904631520952460) (lf 129757338238984) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 7305712370893166362636) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217805837) (lf 3375485) (lf 14496366680) (lf 42334217805837)) (node (lf 134702322573461) (lf 927827290783072284) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 105015306289202) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 990873288056438804) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981059645553156114) (lf 7379481334988652527632) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 106115557187741) (lf 7379508373079091216430) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555767837) (lf 14967046232) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 13288128550) (lf 2105595) (lf 2105595))) (node (node (lf 6936696433977169445004) (lf 105564793733166) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 9150512907644345892928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 120952453529608) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 1062947375842918450) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 111063828348996) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 131956428636256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 14966423564) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200723052) (lf 103363488743436) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1171471) (lf 12482723875) (lf 1098997064119681112) (lf 1171471)) (node (lf 1107989974220161174) (lf 1116988373152940076) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 1826872) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943288) (lf 9002893894868871446548) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 8265006115321614434320) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 837768492375031860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 121510666272924) (lf 1062964973599031378) (lf 121510666272924) (lf 121510666272924)) (node (lf 1056889) (lf 882798990016839722) (lf 1056889) (lf 1056889))) (node (node (lf 1319063) (lf 119858847760436) (lf 1319063) (lf 1319063)) (node (lf 14497161412) (lf 8043708267617806041160) (lf 14497161412) (lf 14497161412)) (node (lf 108807751488355205487820872) (lf 1098986069003108360) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440941) (lf 107759119401016) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 9002983993249698086980) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 7600842270470639566876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605092909203) (lf 14966489108) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 108861046964236) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 102264245534736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001394393267) (lf 102260219002924) (lf 138001394393267) (lf 138001394393267)) (node (lf 1117015867454570696) (lf 105015977771068) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007675) (lf 9002983966861419020308) (lf 1007675) (lf 1007675))) (node (node (lf 12550627475) (lf 9150666003643397701648) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 8855364995867386429492) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450662432) (lf 891789696731021320) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1157561459784024256) (lf 118758665027626) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 6509830173) (lf 109963645616186) (lf 6509830173) (lf 6509830173)) (node (lf 129206509461643) (lf 8855446074954330406990) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 118754235842568) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 115455700910136) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11476770955) (lf 3482023) (lf 990900776652734534) (lf 11476770955)) (node (lf 33538930286643) (lf 8855274910680699322396) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076869) (lf 134155384815654) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905641320629) (lf 1098955282677825548) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 7600761199080276983824) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504365) (lf 1008916274136809516) (lf 33539064504365) (lf 33539064504365)) (node (lf 138003407855771) (lf 13288333382) (lf 138003407855771) (lf 138003407855771)) (node (lf 7315628093) (lf 118753161838630) (lf 7315628093) (lf 7315628093))) (node (node (lf 86322065875085) (lf 12080021548) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 8855301948771138011194) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 311304) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 103366038880306) (lf 3178765) (lf 3178765))) (node (node (lf 1876101) (lf 112163608428616) (lf 1876101) (lf 1876101)) (node (lf 59929625468941) (lf 105014769303560) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315497005) (lf 801717702841647116) (lf 7315497005) (lf 7315497005)) (node (lf 3195205) (lf 8707746011679214305340) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 8707836083671761879100) (lf 155655)) (node (lf 1053944579064422538) (lf 14362001492) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1062970472097415308) (lf 122604942049292) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194287) (lf 846753699786588172) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 3473789) (lf 129757136912476) (lf 86321394720907)) (node (lf 1098981675319574676) (lf 981870486714220572) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441748119) (lf 11946156082) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 7231970434992514236436) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626131) (lf 7379508356586416799760) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565801365660) (lf 7527172397661583638574) (lf 105565801365660) (lf 105565801365660)) (node (lf 6241820749) (lf 1564776) (lf 6241820749) (lf 6241820749)) (node (lf 2105535) (lf 14496235558) (lf 2105535) (lf 2105535))) (node (node (lf 8117414155484147122316) (lf 11677630510) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 8265105220901695832128) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876165) (lf 12616957960) (lf 1876165) (lf 1876165)) (node (lf 3162407) (lf 12616958008) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 118760409858116) (lf 4630683653)) (node (lf 1581231) (lf 810733698323677212) (lf 1581231) (lf 1581231)) (node (lf 63228026200147) (lf 1004423672578670604) (lf 63228026200147) (lf 63228026200147)) (node (lf 17248952557) (lf 846753702739410956) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301739535) (lf 16107044931) (lf 1099008059235991656) (lf 5301739535)) (node (lf 66524816023607) (lf 900818886352863276) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769431) (lf 12818645048) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 111060607123476) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 963870385950048390) (lf 900799095949033488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806492703664705568800) (lf 864790090139303988) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 778331) (lf 1062972122102333528) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 1098971775351849002) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 102266795671606) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 1117002666804412488) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044872) (lf 108858631045128) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408175) (lf 1062958370958917688) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1188959098322862084) (lf 3178857) (lf 1062957271447568452) (lf 1188959098322862084)) (node (lf 102816485367955) (lf 6862999529118679597084) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970752647314) (lf 1062972117538930708) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9224480056519836713138) (lf 8117477196528920117260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971784716) (lf 113259361976336) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001260109995) (lf 900825483422728236) (lf 138001260109995) (lf 138001260109995)) (node (lf 1117015867454570696) (lf 1004413780731969604) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846315707) (lf 1062930883168501780) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 100066027552796) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 8855419039062914973748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764448) (lf 76972793364488) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3219847) (lf 134151828045866) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 123157785346106) (lf 10805813393) (lf 10805813393)) (node (lf 8634058123378647646346) (lf 1080983764853276756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 129749620686856) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 1062968266563715128) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476885643) (lf 3195253) (lf 118760812511306) (lf 11476885643)) (node (lf 64325524299827) (lf 864776895999770652) (lf 64325524299827) (lf 64325524299827)) (node (lf 48933972254741) (lf 1004410480452206634) (lf 48933972254741) (lf 48933972254741)) (node (lf 136355885498548) (lf 945837291111497748) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 12013723795) (lf 8855139796094808195088) (lf 12013723795) (lf 12013723795)) (node (lf 4094124061) (lf 112155823800364) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 14966931530) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102023849020457020) (lf 891816085010481190) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 121506572230797) (lf 13422362668) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486189767) (lf 9150503897146556252218) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990887) (lf 846770192460890120) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 107764085456946) (lf 3375377) (lf 3375377))) (node (node (lf 10847144912192639614982) (lf 119860189937736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124504285601103884) (lf 12818251784) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1080994218402152652) (lf 891789696731234316) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3342661) (lf 7748524327043827548220) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 1062952873401057340) (lf 1204357)) (node (lf 59927477723149) (lf 16643981396) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920488879339945998) (lf 122604942196748) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 9395699724) (lf 16040911023) (lf 16040911023))) (node (node (lf 112709673787525) (lf 3383707) (lf 134156257230956) (lf 112709673787525)) (node (lf 65424767508531) (lf 8265105201110486532124) (lf 65424767508531) (lf 65424767508531)) (node (lf 118211661586583) (lf 1099000916571226162) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 9002857866071852417044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 98966516703378) (lf 7084387473004291375120) (lf 98966516703378) (lf 98966516703378)) (node (lf 516155) (lf 927837186387722286) (lf 516155) (lf 516155)) (node (lf 123709890977997) (lf 15838576735) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056383) (lf 16375513126) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 136351119769646) (lf 778273) (lf 778273)) (node (lf 57730333745221) (lf 9150566950839874437184) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 103361072824328) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 103361072824376) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3375457) (lf 134153572876356) (lf 1220741)) (node (lf 1581201) (lf 85767544471580) (lf 1581201) (lf 1581201)) (node (lf 63228026183699) (lf 1098983321835044876) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679219) (lf 7453367388276404027404) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 136347495268387) (lf 9731956875) (lf 9731956875)) (node (lf 1405189058262908980) (lf 1080962874132037676) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 66526426865737) (lf 134155384815672) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754200477940) (lf 9932963860) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6107144219) (lf 8043708236831480463376) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 8043681235024925491252) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 1099000919389798492) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 8117414162626811232298) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237135) (lf 113261912113206) (lf 1237135) (lf 1237135)) (node (lf 120410416455883) (lf 981896874993287244) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742763) (lf 14093533192) (lf 7315742763) (lf 7315742763)) (node (lf 3195187) (lf 14093533240) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1188989885118226436) (lf 3178861) (lf 118760544075846) (lf 1188989885118226436)) (node (lf 133603213631667) (lf 7600869292068403839004) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610195) (lf 122608700391462) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679253) (lf 9396092940) (lf 7852679253) (lf 7852679253))) (node (node (lf 10805715085) (lf 123154966773776) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150620029082) (lf 1008911876090232876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 1004418178778546244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1130536563082215610) (lf 891806189405683750) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 51129237020685) (lf 112160655638556) (lf 51129237020685) (lf 51129237020685)) (node (lf 112713432342661) (lf 8265006136212335362102) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 882786895388639240) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 1098971775352242218) (lf 3326211) (lf 3326211))) (node (node (lf 15100813457) (lf 112163071557696) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710789) (lf 1117024657037197396) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 6936642381429482881036) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375425) (lf 1098999263142838328) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155085) (lf 3375481) (lf 134153975529546) (lf 1155085)) (node (lf 64325255864341) (lf 7600959364060951412764) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045589) (lf 11409285162) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 93468420816916) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 837748699420786704) (lf 14161436819) (lf 14161436819)) (node (lf 35738221912093) (lf 1117005965339246636) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321755) (lf 1062972121162809418) (lf 6510321755) (lf 6510321755)) (node (lf 1056887) (lf 103361072824358) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682645) (lf 14362001452) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007083520135) (lf 9150666026733141884986) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876069) (lf 11945787400) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 891810589734125618) (lf 3522833) (lf 3522833))) (node (node (lf 58827831894059) (lf 113263388508236) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306960629963) (lf 122608700391432) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307833233612) (lf 1062926485121449996) (lf 130307833233612) (lf 130307833233612)) (node (lf 3293511) (lf 7969903270327254335548) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 7969885260326791331908) (lf 1597579)) (node (lf 1351139265865949196) (lf 136353804124246) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 131405532717199) (lf 1004410478438940684) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 1062926485121597452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918813498284261508) (lf 360483) (lf 1062964968028962898) (lf 918813498284261508)) (node (lf 93696104730989123407855638) (lf 9150666010240467468316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 122609103093816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 7969876226739257507860) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 8855274904083629555728) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 819754093865517108) (lf 1564859) (lf 1564859)) (node (lf 123160135155916) (lf 16375513183) (lf 123160135155916) (lf 123160135155916)) (node (lf 1958111) (lf 134148204068902) (lf 1958111) (lf 1958111))) (node (node (lf 516111) (lf 112162266251316) (lf 516111) (lf 516111)) (node (lf 119310502125765) (lf 8043699260418551283784) (lf 119310502125765) (lf 119310502125765)) (node (lf 135255904018630) (lf 945863679390810120) (lf 135255904018630) (lf 135255904018630)) (node (lf 3244331) (lf 13153894456) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 9002956971651933814852) (lf 2617319431)) (node (lf 1466419) (lf 1116978477548273692) (lf 1466419) (lf 1466419)) (node (lf 102158438020455122562727954) (lf 860290892853379092) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 8117450174931155845132) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 9664036880) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 1008906378532012076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509769) (lf 12617244732) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754200461528) (lf 8117513229723985657876) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10537361555) (lf 1116971880478834704) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 8855355988668131672116) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695256) (lf 76968364179464) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249018049) (lf 108863060230186) (lf 17249018049) (lf 17249018049))) (node (node (lf 8191210140627507527822) (lf 123157516910646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410282221707) (lf 1008919572671791182) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040960235) (lf 15838576648) (lf 16040960235) (lf 16040960235)) (node (lf 3375413) (lf 15838576696) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2885902347) (lf 3375473) (lf 134153707094086) (lf 2885902347)) (node (lf 1089971177462849682) (lf 8855247889082935050268) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 51132995624981) (lf 122609640030246) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305913909) (lf 972854492306014220) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1812111379) (lf 6420169578360718196752) (lf 1812111379) (lf 1812111379)) (node (lf 35738222026805) (lf 927851479636181036) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003542139083) (lf 1062957277017636932) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657936445) (lf 11945787430) (lf 8657936445) (lf 8657936445))) (node (node (lf 85837127663781805736280084) (lf 123155772080156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026930679425286276) (lf 7527136375461634375738) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843811) (lf 81370839941128) (lf 843811) (lf 843811)) (node (lf 3227913) (lf 97863514652722) (lf 3227913) (lf 3227913))) (node (node (lf 352291) (lf 119859653066816) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 14965792806) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194637) (lf 7748299120674179547148) (lf 7584194637) (lf 7584194637)) (node (lf 3506497) (lf 107764756545596) (lf 3506497) (lf 3506497)))) (node (node (node (lf 15944059559941) (lf 3506553) (lf 14093713490) (lf 15944059559941)) (node (lf 103915996995733) (lf 9150485866255372320796) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400518164) (lf 1004423674591936554) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896951) (lf 846758097833099284) (lf 7986896951) (lf 7986896951))) (node (node (lf 46731190509587) (lf 981863889644126224) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 1008923970718318636) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 14966997074) (lf 6241869901) (lf 6241869901)) (node (lf 1007727) (lf 945863679390810150) (lf 1007727) (lf 1007727))) (node (node (lf 103914386137229) (lf 16643981356) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489772093634) (lf 8043699256020504772672) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852630117) (lf 1098976173398310920) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 11946229810) (lf 3277077) (lf 3277077))) (node (node (lf 90068884532267569981440010) (lf 123158993305676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 122609640030216) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 9002776796880513089548) (lf 7584211047) (lf 7584211047)) (node (lf 3244363) (lf 120958896275516) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 9002956967253887303740) (lf 155653)) (node (lf 128655344124075) (lf 123159127523406) (lf 128655344124075) (lf 128655344124075)) (node (lf 1062962225558880396) (lf 134153237331976) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194347) (lf 97865930522636) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 129756868477016) (lf 81000833945388945089052676)) (node (lf 12685058197) (lf 8265069172313467502620) (lf 12685058197) (lf 12685058197)) (node (lf 103367511432038389123694614) (lf 860290894866645042) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130775) (lf 81370840236052) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981059645083369476) (lf 8264925050528321617936) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916399665309) (lf 810743596075876398) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510321741) (lf 14765514844) (lf 6510321741) (lf 6510321741)) (node (lf 2105591) (lf 1062958370958917670) (lf 2105591) (lf 2105591))) (node (node (lf 8117288054694580748428) (lf 109962840309806) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646665) (lf 981890277923520576) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 129749620293640) (lf 1941733) (lf 1941733)) (node (lf 3522845) (lf 882808885621522488) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 8117477227315245695044) (lf 4630585349)) (node (lf 11745452175) (lf 136354475212896) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 1004418175020449804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723048) (lf 7748479264659274694668) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973579) (lf 12482797626) (lf 9003074076237361938520) (lf 1140973579)) (node (lf 135252682399894) (lf 819754091852234796) (lf 135252682399894) (lf 135252682399894)) (node (lf 48934106603593) (lf 115461539381304) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643749955258445950812216) (lf 108861583835156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159239) (lf 8855301925681393827856) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 8264979113515059462196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123160135041180) (lf 1062972121699680338) (lf 123160135041180) (lf 123160135041180)) (node (lf 1056881) (lf 11408965674) (lf 1056881) (lf 1056881))) (node (node (lf 1319055) (lf 123157382692916) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 981894675970031688) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 13288128520) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457325) (lf 1062957271447273528) (lf 3457325) (lf 3457325)))) (node (node (node (lf 108861718642823) (lf 3228003) (lf 990899677141106756) (lf 108861718642823)) (node (lf 102816619602099) (lf 8264925057125391384604) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 1004421474092253204) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 891789699013197836) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 105562780467216) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 1008908577555300396) (lf 103916399583387) (lf 103916399583387)) (node (lf 123159866687688) (lf 1062954528037240892) (lf 123159866687688) (lf 123159866687688)) (node (lf 8255332411) (lf 990873288862040084) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698111123) (lf 10469343260) (lf 14698111123) (lf 14698111123)) (node (lf 46734412161093) (lf 981883680853753908) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474265) (lf 9395339272) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162371) (lf 120957688315946) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 112162668904506) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478226456770) (lf 981902372551442516) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943787) (lf 1062968266563715080) (lf 16040943787) (lf 16040943787)) (node (lf 3309881) (lf 1062964968028782648) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13624254603) (lf 3506545) (lf 1062958370959196230) (lf 13624254603)) (node (lf 31339638579221) (lf 9150422815860589019164) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672078421) (lf 105014769418282) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641205941) (lf 9003074034455920082956) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10403094675) (lf 702640712344371216) (lf 10403094675) (lf 10403094675)) (node (lf 4094124085) (lf 1080973869248479276) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 14966898758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102023849557459036) (lf 120952453529638) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 103914386186389) (lf 12214255660) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 9150449853951027707962) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 129749620146184) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 8117414167024857743410) (lf 3244301) (lf 3244301))) (node (node (lf 15302295684) (lf 113263120072776) (lf 15302295684) (lf 15302295684)) (node (lf 12249124504285601153092) (lf 122606955347976) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016382146554406048989228) (lf 76969572352012) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227973) (lf 9002893916859104002108) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 9002983988851651575868) (lf 77978150488493595035746308)) (node (lf 33538124898317) (lf 14630469716) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 860285394758287372) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 882782497342423052) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787531) (lf 3506557) (lf 134155183489116) (lf 112709673787531)) (node (lf 1499191) (lf 1008892084881096732) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 105015306682418) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 103364025614356) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 7600869285471334072336) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916332548252) (lf 7600959373956556062766) (lf 103916332548252) (lf 103916332548252)) (node (lf 6241820701) (lf 852063) (lf 6241820701) (lf 6241820701)) (node (lf 2056439) (lf 14764703782) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615890572) (lf 119858445107246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333745223) (lf 8855401031261475225664) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 945859281344233480) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 945859281344233528) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3244381) (lf 120959433146436) (lf 10000375941)) (node (lf 1433745) (lf 864776894657429532) (lf 1433745) (lf 1433745)) (node (lf 50033483997203) (lf 105012756545548) (lf 50033483997203) (lf 50033483997203)) (node (lf 140753663541484) (lf 8707709956493916209164) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301723147) (lf 105557411594275) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023605) (lf 918833285130780716) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882121) (lf 129755190755384) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554777) (lf 115458653700116) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1269787) (lf 8265042144118633463824) (lf 1269787) (lf 1269787)) (node (lf 12953559201) (lf 8265006135112823734324) (lf 12953559201) (lf 12953559201)) (node (lf 778327) (lf 1099000919121363032) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 7231970447087142141994) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 105565330604086) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 8265123239698251857992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860028488) (lf 1062958370958917640) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506479) (lf 13556596792) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 1098986069003403332) (lf 9740205138888510980100)) (node (lf 133603213615283) (lf 7084360458003596869660) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206034056095482002) (lf 1099000914557960212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 8707773006888699510796) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784712) (lf 9664364560) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138001260044443) (lf 918839882200645676) (lf 138001260044443) (lf 138001260044443)) (node (lf 136354476007624) (lf 13154902084) (lf 136354476007624) (lf 136354476007624)) (node (lf 16846250203) (lf 1098959680724336660) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 102265050841116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115941660810297348) (lf 8855446060660679245876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191840) (lf 1062926485121237000) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3285391) (lf 7969939289228668715050) (lf 3285391) (lf 3285391))) (node (node (lf 12953329821) (lf 131953878499386) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 1117012562409111636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 134148204068872) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 1098997064119550008) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624369291) (lf 3277173) (lf 120959835799626) (lf 13624369291)) (node (lf 64324987412501) (lf 8855301932278463594524) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 1004411579963850794) (lf 64327403610133) (lf 64327403610133)) (node (lf 1117027414004498612) (lf 1062930883167961108) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161207443) (lf 9150287701274697891856) (lf 14161207443) (lf 14161207443)) (node (lf 35738221977645) (lf 1008918473160097836) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956382669815962) (lf 1004418179181199434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020074998952721350716) (lf 12616957990) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 121508719730843) (lf 13690830892) (lf 121508719730843) (lf 121508719730843)) (node (lf 113812943986823) (lf 1008908577555513402) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 11408850952) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 882803390479368242) (lf 3408145) (lf 3408145))) (node (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 14965735432) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957302051044) (lf 9395552268) (lf 131957302051044) (lf 131957302051044)) (node (lf 3162439) (lf 891816087292264508) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1098981670956892220) (lf 1138823)) (node (lf 1351112876580225036) (lf 119861129461846) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12322920488879339913230) (lf 860290892316508172) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 972854491232010252) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479126669) (lf 3408255) (lf 8117540285406610391122) (lf 112710479126669)) (node (lf 65424767508503) (lf 8265123215508996046876) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 105015977410616) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 7305793440084505690132) (lf 2039929) (lf 2039929))) (node (node (lf 98966046916740) (lf 7379535378184181071888) (lf 98966046916740) (lf 98966046916740)) (node (lf 516151) (lf 9150512897748741242926) (lf 516151) (lf 516151)) (node (lf 123709890977949) (lf 15839518828) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 1062964968028782630) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 100067638165556) (lf 221207) (lf 221207)) (node (lf 48933166948361) (lf 8855446067257749012544) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1062952873400696840) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 1062952873400696888) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 7969939303522319876164) (lf 13221666949)) (node (lf 1974465) (lf 981870486713892892) (lf 1974465) (lf 1974465)) (node (lf 102158438020456222141603906) (lf 1099000914021089292) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896947) (lf 107761535320076) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956871) (lf 131948912214051) (lf 9731956871) (lf 9731956871)) (node (lf 1405189058732695606) (lf 837769590141796396) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 66526963769417) (lf 882810542942093372) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315284696) (lf 129752305074196) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3959644179) (lf 8265069165716397735952) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 8265042163909842763828) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 129755190755432) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 846770195413827626) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564823) (lf 12214501430) (lf 1564823) (lf 1564823)) (node (lf 129206509478091) (lf 1117004865827668044) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960523) (lf 14496235528) (lf 7449960523) (lf 7449960523)) (node (lf 3227955) (lf 14496235576) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1138699) (lf 3195245) (lf 120959567364166) (lf 1138699)) (node (lf 133603213598867) (lf 810733700471226396) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972369429) (lf 1564710) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131109) (lf 129751768203276) (lf 8121131109) (lf 8121131109))) (node (node (lf 87970662170764) (lf 131951059927056) (lf 87970662170764) (lf 87970662170764)) (node (lf 9224227824150619963546) (lf 1080969471201902636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 1004421477313478724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255283293) (lf 11408850982) (lf 8255283293) (lf 8255283293))) (node (node (lf 51131384569877) (lf 10469670940) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026932878649893058) (lf 900819986669961270) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942181) (lf 891794094777597960) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 9003074050948594499626) (lf 3350935) (lf 3350935))) (node (node (lf 15101075617) (lf 113262583201856) (lf 15101075617) (lf 15101075617)) (node (lf 42336231399437) (lf 8265123247394833252438) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 7231790286609372577804) (lf 7315742765) (lf 7315742765)) (node (lf 3408193) (lf 129749620686904) (lf 3408193) (lf 3408193)))) (node (node (node (lf 15944059559947) (lf 3424633) (lf 8707854105766852788298) (lf 15944059559947)) (node (lf 64325524299797) (lf 900805693018800156) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 14966669354) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147507) (lf 7231925398996240449556) (lf 8121147507) (lf 8121147507))) (node (node (lf 7748434236364146507923) (lf 864770297587662864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 119852807913516) (lf 4362575917) (lf 4362575917)) (node (lf 53332555816989) (lf 1099000918181838922) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 1062952873400696870) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638221) (lf 14630469676) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023109831) (lf 7527172407557188288576) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315726437) (lf 945853783786012680) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 8707755013380910923826) (lf 3178773) (lf 3178773))) (node (node (lf 58827026554891) (lf 13690896460) (lf 58827026554891) (lf 58827026554891)) (node (lf 121509793849485) (lf 1564680) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957302001868) (lf 1098955282677284876) (lf 131957302001868) (lf 131957302001868)) (node (lf 3342663) (lf 8117477222917199183932) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 873778601320824964) (lf 3424599) (lf 8117459212916736180292) (lf 873778601320824964)) (node (lf 1433647) (lf 123159932829786) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 1004411577950584844) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242088) (lf 1098955282677432332) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 918820095555379338) (lf 548908) (lf 1098993765584797778) (lf 918820095555379338)) (node (lf 135801968418967) (lf 864786790262095916) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 516152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 8117450179329202356244) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691175955) (lf 9150422809263519252496) (lf 3691175955) (lf 3691175955)) (node (lf 1564855) (lf 7896026217641687826484) (lf 1564855) (lf 1564855)) (node (lf 1008927827197264028) (lf 16376389748) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1958079) (lf 1099008059235991590) (lf 1958079) (lf 1958079))) (node (node (lf 778255) (lf 113261777895476) (lf 778255) (lf 778255)) (node (lf 13490503876) (lf 8265060189303468556360) (lf 13490503876) (lf 13490503876)) (node (lf 66528037642343) (lf 972885277557686280) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309867) (lf 945863679390810168) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 8117540277710028996676) (lf 4764803079)) (node (lf 32439284441139) (lf 6641611578635998052380) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222074355730) (lf 1004406080929234964) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 882782499758440460) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 95667175669776) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 864793387331960876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930391) (lf 14966816828) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056315) (lf 945837292588253204) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 8265123208911926280208) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 927840484922605620) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517664) (lf 801717702841434120) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17248952545) (lf 111062083518506) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (node (lf 129206375243915) (lf 1117005965339295822) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846266603) (lf 16375513096) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 16375513144) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5033517067) (lf 3408241) (lf 8707809067571555745862) (lf 5033517067)) (node (lf 1089973376486105234) (lf 7084387479601361141788) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 64327135158341) (lf 122610042732582) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852564565) (lf 9002983962463372509196) (lf 7852564565) (lf 7852564565))) (node (node (lf 3422724115) (lf 6641530507245635469328) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026797) (lf 109956800512044) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733373595) (lf 1062972120760156228) (lf 121510733373595) (lf 121510733373595)) (node (lf 7852630109) (lf 1062947375842476070) (lf 7852630109) (lf 7852630109))) (node (node (lf 85837127663781805736280076) (lf 131951865233436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026932878448541828) (lf 7600923351756606799930) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942187) (lf 1062930883167813640) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 1062947375842525234) (lf 3260681) (lf 3260681))) (node (node (lf 417827) (lf 123158187999296) (lf 417827) (lf 417827)) (node (lf 59929625468997) (lf 105012755791880) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194605) (lf 666609717644263436) (lf 7584194605) (lf 7584194605)) (node (lf 3522881) (lf 7748515319844572790844) (lf 3522881) (lf 3522881)))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 129756465823826) (lf 24740957921293)) (node (lf 134702859460787) (lf 918820091528314908) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 105014769811498) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 882786895388934164) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 1008885487811002384) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 1008926169741606956) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 14496235583) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 107759119400998) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 98967723868206) (lf 121506572181645) (lf 121506572181645)) (node (lf 7896134315035445444742) (lf 8265060184905422045248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693637) (lf 103358120001544) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 129754318340146) (lf 3293461) (lf 3293461))) (node (node (lf 102816082649227) (lf 131955086458956) (lf 102816082649227) (lf 102816082649227)) (node (lf 130305886822541) (lf 122610042732552) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 801717703244398604) (lf 7584211023) (lf 7584211023)) (node (lf 3260747) (lf 12617318460) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 8117540273311982485564) (lf 286725)) (node (lf 128654538793098) (lf 131955220676686) (lf 128654538793098) (lf 128654538793098)) (node (lf 1062970472097464460) (lf 134155384815624) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194343) (lf 801717706465624076) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 134154915053656) (lf 81000834017446539126980612)) (node (lf 16443220149) (lf 8855364982673246896156) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748167) (lf 882810542271004722) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 1062930883168108564) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840616371454885892) (lf 8855220860888101011472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115557138589) (lf 8855247898978539700270) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555702301) (lf 14764728412) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105583) (lf 13556596774) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939732) (lf 112161863598126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933166964805) (lf 1008911876090396736) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 882808885621522440) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 891816085010481208) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 8707773037675025088580) (lf 1409392645)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1004421473555382284) (lf 1728595) (lf 1728595)) (node (lf 1657395039200706664) (lf 7969840193544191967244) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1140973575) (lf 13423370312) (lf 1098999263142936668) (lf 1140973575)) (node (lf 35737953558581) (lf 837768490630152236) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882133) (lf 122609640030264) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643491687329514818043960) (lf 891794097059708948) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642887) (lf 7527172381168909221904) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 8855274923874838855732) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1826911) (lf 1099000918718709842) (lf 1826911) (lf 1826911)) (node (lf 1056865) (lf 93465468141610) (lf 1056865) (lf 1056865))) (node (node (lf 1564833) (lf 131953475846196) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 1008916274136907848) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282160193960349040712) (lf 972886377069330440) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506477) (lf 1098986069003108408) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133315338247) (lf 3309923) (lf 8707854102468317904964) (lf 40133315338247)) (node (lf 100617462112403) (lf 8855220867485170778140) (lf 100617462112403) (lf 100617462112403)) (node (lf 981902380672499858) (lf 1004423673115541524) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 9002902897670079692812) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 109960827043856) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393259) (lf 1080966172666970156) (lf 138001394393259) (lf 138001394393259)) (node (lf 136354476007638) (lf 1062972120223285308) (lf 136354476007638) (lf 136354476007638)) (node (lf 8255135803) (lf 8707854076080038838292) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 95667980976156) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943860034904130) (lf 1008905279020630068) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709890961569) (lf 945832893064773640) (lf 123709890961569) (lf 123709890961569)) (node (lf 3187075) (lf 11409358890) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 12482936890) (lf 6509830161) (lf 6509830161)) (node (lf 8043708269824413548682) (lf 1117010363385823316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 1098997064119549960) (lf 16846250187) (lf 16846250187)) (node (lf 3326265) (lf 1098993765584617528) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11476787339) (lf 3539313) (lf 1098987168515031110) (lf 11476787339)) (node (lf 64325255864371) (lf 7379562406379015110684) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133264076821) (lf 122606955462698) (lf 51133264076821) (lf 51133264076821)) (node (lf 136355885498596) (lf 882786895388786708) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12013707411) (lf 8043483056850111528976) (lf 12013707411) (lf 12013707411)) (node (lf 33539064438813) (lf 1117002666804314156) (lf 33539064438813) (lf 33539064438813)) (node (lf 8191345281055680184474) (lf 1004421477447696454) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102023849557459004) (lf 129749620293670) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 121506572230805) (lf 12482723884) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 7527172404258653405242) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 134148203528200) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 8707709977384637136946) (lf 3260685) (lf 3260685))) (node (node (lf 10846928735012479320070) (lf 13422461000) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124504285601153036) (lf 105015306240008) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057873101) (lf 846753699786440716) (lf 132507057873101) (lf 132507057873101)) (node (lf 3260741) (lf 7453376421863937851452) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 990895279094595644) (lf 1106053)) (node (lf 59927477723179) (lf 15033172052) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028197556295) (lf 1004400582834143244) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 891789696731381772) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093899) (lf 3539325) (lf 15838576744) (lf 112710479093899)) (node (lf 31339772796967) (lf 1080949679992766492) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 1062954527366152242) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 7969840197942238478356) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 810727103401459728) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565801316508) (lf 900815588623450158) (lf 105565801316508) (lf 105565801316508)) (node (lf 6241755165) (lf 1826920) (lf 6241755165) (lf 6241755165)) (node (lf 2056431) (lf 852006) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 123156980039726) (lf 270363) (lf 270363)) (node (lf 48933166964745) (lf 8265123235300205346880) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 972880879511109640) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 972880879511109688) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155205) (lf 3277149) (lf 13154189380) (lf 1155205)) (node (lf 1974447) (lf 900805692213264412) (lf 1974447) (lf 1974447)) (node (lf 63227623530515) (lf 1062954524816015372) (lf 63227623530515) (lf 63227623530515)) (node (lf 1990771) (lf 9002857861673805905932) (lf 1990771) (lf 1990771))) (node (node (lf 5301723143) (lf 105557613084716) (lf 5301723143) (lf 5301723143)) (node (lf 1405158271937331252) (lf 98961684070444) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287332425) (lf 129757338239032) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956283609) (lf 118757188632596) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1946378259) (lf 9150485859658302554128) (lf 1946378259) (lf 1946378259)) (node (lf 17248559293) (lf 7600959377255090946100) (lf 17248559293) (lf 17248559293)) (node (lf 778319) (lf 1062970471157170268) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 103365502009386) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 109963377180726) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 9150593976835685220424) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 1098987168514752520) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 990902974870536248) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1188989884648439812) (lf 3309929) (lf 9003074065242245660740) (lf 1188989884648439812)) (node (lf 133602810945683) (lf 7379508363183486566428) (lf 133602810945683) (lf 133602810945683)) (node (lf 51133264076883) (lf 122607492284454) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131123) (lf 118756651761676) (lf 8121131123) (lf 8121131123))) (node (node (lf 1224996691971768328) (lf 117657408552976) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 7010609527555859234970) (lf 927847081589604396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1794139) (lf 13154115652) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 93462246801446) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 97926681115943859833552900) (lf 7379535399074901999670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564941984) (lf 1098955282677071880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 8117540263416377835562) (lf 3293443) (lf 3293443))) (node (node (lf 15100813469) (lf 136351925076026) (lf 15100813469) (lf 15100813469)) (node (lf 1679437) (lf 1080987063388209236) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 666609713215078412) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 120953259130936) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13624500363) (lf 3309941) (lf 13556842570) (lf 13624500363)) (node (lf 33538930286613) (lf 9150449837458353291292) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045637) (lf 1004413778987139114) (lf 64327672045637) (lf 64327672045637)) (node (lf 134706416615604) (lf 1098959680723795988) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013756563) (lf 783705503087034384) (lf 12013756563) (lf 12013756563)) (node (lf 35738221977629) (lf 113255335444524) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810525) (lf 1004421477716131914) (lf 1810525) (lf 1810525)) (node (lf 14020102020550485573692) (lf 945859281344233510) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 88521223348365) (lf 13825065004) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023060679) (lf 1116994970223018042) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 882803388063301640) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 8707746006181656166450) (lf 3457297) (lf 3457297))) (node (node (lf 32438747504683) (lf 131954818023496) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871749) (lf 105015977410568) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 972854491231862796) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3211591) (lf 9002902924058358759484) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 9003074060844199149628) (lf 1204359)) (node (lf 1351139264859291660) (lf 123159664394326) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 131405532717255) (lf 1004406080392364044) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 990868890009927692) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112710479093893) (lf 3506559) (lf 9002984000946279481426) (lf 112710479093893)) (node (lf 30239992635415) (lf 8855446047466539712540) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 107764957872184) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 107762072190996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 810733704834072708) (lf 837748701165731856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516143) (lf 1116988373153251374) (lf 516143) (lf 516143)) (node (lf 121510733389981) (lf 16375513151) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023647) (lf 1098993765584617510) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 105565196386356) (lf 221199) (lf 221199)) (node (lf 57729259970569) (lf 9150666030031676768320) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 891820483057057800) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 1098981670956531768) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1613957) (lf 3440993) (lf 8117513256112264724548) (lf 1613957)) (node (lf 1974417) (lf 1008892084880769052) (lf 1974417) (lf 1974417)) (node (lf 102157552558725185994768402) (lf 122605478920212) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 7748515293456293724172) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 1117024657037197347) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 864791188308672556) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584173128) (lf 1004413780195098684) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905708437720) (lf 134150351650836) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6107127827) (lf 981863889644453904) (lf 6107127827) (lf 6107127827)) (node (lf 614467) (lf 918833285667848244) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 134153237332072) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 9002857878166480322602) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826967) (lf 117659958689846) (lf 1826967) (lf 1826967)) (node (lf 113813212455051) (lf 8265105227498765598796) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255266891) (lf 14764703752) (lf 8255266891) (lf 8255266891)) (node (lf 3309875) (lf 14764703800) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2885787659) (lf 3244397) (lf 13288407110) (lf 2885787659)) (node (lf 837769598330101906) (lf 8043591149838238384156) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 51132995625029) (lf 778278) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 134149814779916) (lf 8121131093) (lf 8121131093))) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 1116998268757737516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 1004423676336767044) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255283261) (lf 1098971775351734310) (lf 8255283261) (lf 8255283261))) (node (node (lf 51131384569869) (lf 117658213859356) (lf 51131384569869) (lf 51131384569869)) (node (lf 918844288368394372) (lf 1116992771199762486) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 942183) (lf 9932275720) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 846774590507515954) (lf 3178761) (lf 3178761))) (node (node (lf 1008911880453062800) (lf 12885590080) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59929625469003) (lf 8855446081551400173658) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194661) (lf 7305577262904345001996) (lf 7584194661) (lf 7584194661)) (node (lf 3440961) (lf 1099008059235991608) (lf 3440961) (lf 3440961)))) (node (node (node (lf 24740152582155) (lf 3449251) (lf 118761349382226) (lf 24740152582155)) (node (lf 11363716799950966136882) (lf 8043681221830785957916) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 102762974726248130400632900) (lf 1004418177033715754) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 97866467393556) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 900799095143497744) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 123151745450028) (lf 4362575901) (lf 4362575901)) (node (lf 6241869909) (lf 14094426194) (lf 6241869909) (lf 6241869909)) (node (lf 1056863) (lf 1098981670956531750) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682637) (lf 15033172012) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393151111) (lf 900825484228100160) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852597349) (lf 97863514603528) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 115460666966066) (lf 3195157) (lf 3195157))) (node (node (lf 90068884478223274941366282) (lf 117661435084876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 778248) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 765688906225369100) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 115461338054716) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1089541) (lf 3178841) (lf 8707755023276515573828) (lf 1089541)) (node (lf 25841409253391) (lf 131956025983066) (lf 25841409253391) (lf 25841409253391)) (node (lf 999912930287337614) (lf 12818939916) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242088) (lf 7231970430594467725324) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 918820095354028164) (lf 11677319203) (lf 9003002018643323879512) (lf 918820095354028164)) (node (lf 104465887019158) (lf 900815587817930796) (lf 104465887019158) (lf 104465887019158)) (node (lf 9076798001593970114710) (lf 1564728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 882786897804951572) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838921751) (lf 7379562399781945344016) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 8043600170231632674868) (lf 1564847) (lf 1564847)) (node (lf 123160135155868) (lf 1004421478253002834) (lf 123160135155868) (lf 123160135155868)) (node (lf 9445859000902036996286) (lf 6936777505910978658346) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 12080283700) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118760746303684) (lf 9150503904843137646664) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642341) (lf 990899676335603720) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326251) (lf 972885277557686328) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 972885278631592004) (lf 4765048839)) (node (lf 63225878437907) (lf 6862972507520915324956) (lf 63225878437907) (lf 63225878437907)) (node (lf 133605361377491) (lf 12819005460) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 8707745985290935238668) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 98965710602256) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648939) (lf 900822184887795756) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762043081) (lf 945860937725395004) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007731) (lf 9002956945263654748180) (lf 1007731) (lf 1007731))) (node (node (lf 12550643867) (lf 8855446040869469945872) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 8043708256622689763380) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537184) (lf 846753699786227720) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952513) (lf 8117477213021594533930) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 136351656640566) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 8265123242996786741326) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 1062964968028782600) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 972892974139195448) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597722763) (lf 3441009) (lf 9002956972751445442630) (lf 9597722763)) (node (lf 1089973376620322962) (lf 7379535384781250838556) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 46734814781461) (lf 122610311200806) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 8707854071681992327180) (lf 7852433461) (lf 7852433461))) (node (node (lf 5570207763) (lf 6862891436130552741904) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026781) (lf 963880277192015916) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407855819) (lf 1098986074036666436) (lf 138003407855819) (lf 138003407855819)) (node (lf 7852630077) (lf 103358120001574) (lf 7852630077) (lf 7852630077))) (node (node (lf 85837127663780156267462668) (lf 136349911810076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 864793388674187322) (lf 1630279) (lf 1630279)) (node (lf 942115) (lf 1098959680723648520) (lf 942115) (lf 942115)) (node (lf 3293449) (lf 7231970451485188653106) (lf 3293449) (lf 3293449))) (node (node (lf 1482885) (lf 131954281152576) (lf 1482885) (lf 1482885)) (node (lf 51132458639373) (lf 105013292728328) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722466349) (lf 8707529812508821061644) (lf 62129722466349) (lf 62129722466349)) (node (lf 3547567) (lf 7969876248729490063420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 134154512400466) (lf 42333143965709)) (node (lf 12148170901) (lf 8043699236229295472668) (lf 12148170901) (lf 12148170901)) (node (lf 48934106587207) (lf 1062954526829281322) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 9932570644) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 1116971880478507024) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094009373) (lf 1080987063388209196) (lf 4094009373) (lf 4094009373)) (node (lf 53332555767885) (lf 14497079384) (lf 53332555767885) (lf 53332555767885)) (node (lf 909407) (lf 1062957271447273510) (lf 909407) (lf 909407))) (node (node (lf 121508719730837) (lf 100067235512366) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486430125394151096454) (lf 927847081992372288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 458760) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 134152364916786) (lf 3326229) (lf 3326229))) (node (node (lf 129205167055019) (lf 136353133035596) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306960629901) (lf 12818645000) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 6936777489418304241676) (lf 7584210991) (lf 7584210991)) (node (lf 3293515) (lf 129754989428796) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p35373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73c38887030a32153a8b4c5690ad61b4a8b3c4b10a7d108629880b708411e6e18c874103aa0cc23b7c7410a9d19ee0e387310a5217fc18b80a9056e20cc41c889310c61e1c3d488910ede21848b2822301960334311862503da164401d8057004216cc2ba81f90f3a1e6c41888710e9e21143c7800d0ac207ac08e867b033e1c0409686bd05a945962ff8317015208828b1c7250d82176c27d86eb0c464586442888710b90ca6393831103920bd4194515f8bfe1774311515d8a521cc42a0515b867a14dc29a83828aa31d042a8515988da04123d8c87f0f61154629881d50aa1455e05b80d4a2ab4554818857f212545562bd857d2065454e079844c85370c5414d51518eb21f8a8a7c025004238d2891c31122454536012834aa2970cf402080c10705452681583e11c9d451e2208bb8a28b14d42fa801d027606ea8a1c8930f5145060d381b901a90566294854102b244fe41a913d910e1e02050d119100d027604e8011014144ee03283c8a26744ec8189133204544ee89d83d507a6395289dd07107c2392289ccd99226f36ec1e98db0a26b065c065513387b60f4c71a43578a6e03041ab513180ca0f2a897cd991b760f846a2512da25a40c41ef8e54a25b0f741f18e34a257394484583e1205944a62df85eea24f14a40e491230a8244963ed883b907a20ea891c1c906554486016878d0039447e18d86cf0c0a1c7a0c6c64901e6096a0c5c18b0342063288ec26d08ea037408351178b2a00fc1b3475991021d6235dc02d02f6043a35bc6bb0e0a1ada889c7ed0fc1443e2d982110bc9443604c816302de06ea87ec7e510af21c442b4797a1fa1e5a884c69102520a8a3fbc7f721fb21fc3f050fb8afe00ac23a834ea1eb0fec1ae50f18d2204a424d50eb8386067c29f8787112620ca3bdc8590ef504660188358803717042b8801b0411044e08c80130225439e0318098a1c314c42a84751867e172c03783c88e9715dc3ac875f0e961d44435884f0cc2155c2d450d59cf60a1c7444eab8d9e0b423cac10f00321e3406980988f1b039407181ba8007012405480030f1a008c00f87950b1644741fe8eb503ca423c7dd826104fe0a247be90931d563c423cac0250046007c3ca8e97206216147cd81e504c20a2413f90331ed63aac77c4efd8f6221fc4344eab8d3643823ccc5a90f1743d43c54795804a43ac0128023003e3a7c77e87948f1b439c86a858b0042008c00f81e51bb20a2472b8ded0aee443a001c0a9009202ac062800322190d5e30a8420801314dc30a8424800f0cec1ab40038046001c87d80090f1a0f3c1f88eab0006445c734478d803e026c03180651cd23aac2d887991ce500262c5801f220e07941e783f1050a0a240048f130e8f1b7c77640098aea1644884878b0f1a1d1c3a5884b0ff216a400190730d363eb2001c009000643c287dc025004643ec74b47998aea0024001859122121e2c3c687470e96212c3cc87f90b4e43f42ef83aca1f7009400f90fb03ca0a2481991131df143ee2c480252066009487d91138aea1644884878b0e8e212c2d4869b1f3543ce29b84208f2b1e540f2828920991e562c4904c800f008c75991130b1644741e783f1003e079413f8009000e000c0008f0f20de3ee48798f7a8eab1d543ca511d803e441a88ac7930fe720c43f94efd83ca09fc77e8fa2a1e70a3c2d883ad222a079a77ec01f03ca0984003800500023db48798efca2270094817510d81520124889910ca2371c0431288912233224c42d51138b160084011801f21aa07948898e570512376288bd109222b1e3444087f8a22700842ba910f1bd9444643f87f6a21f1644884878b0e8e212c2d4869b1c25443602490e7804a008487390d4a2170cec1ae47ed8e8e1fb2884c007000216440f451078676162c1ae51058fda43d643f884aa1cf439c6f450d5a1aa43d2874c33b21d1440e43f8796a203006408b50ff8fde1fe287ec007000616cc0fb50fb804a3be23e3c7550f8d204e3e082b28e9b1d3440950f987f20d7287bc5a9109b1d2c42650f5804237c23f7c74b0fdd43c62d883aca1cf0004003859103d21e2c3a3884b004a0084011801f1baa383487a81e504c243c414490e721c143d62b985890b52439e34d8e4086b70cec1ad50d580420094011801f000e001400090e721aa09846ee82891c32398c879c28f0c66079c120878d11021eca878cdd504fe3802877c7250c4943b6440878ca1d7162c2c2904aa1d3161c1ae50e7a1aa381c13f8ddca1cb039c08b47ff8ea21ffa871c78d11021e62870c00700020a3c15990db03cd437e43f878aa1bb008472950db8f1621fc3e047b58f6a4366438879aa1af16442d450d583ca162c71e50d3819e434641c90cf90c61dba2fac123024e00722f8c5f50aca17c2866c12502420072865c533076610820cdc19b032e1b0c15e86eb21931f2444988828ce30c44194466b8ce2159c33550c7a18e432415489aca1932784863c2ad054e26fa5afc4b10946286a171c2e316bd43161ee8db6a187039c860c63f04b542fe0d181ab031142f609e8141079542ee85d8fb107c23e6285dc3db07aa3e9285cc1a5035a062285bc46f08ae3f1a6d3c389072e0e4c6d350b58e161c0c09f82d28adf039c00e856f04b942be01890aea16700b408b50b188a2118c75d50af87e20d72856c1c9064d) (ReplayFast.packedGroup 6 0x1fa43c3515980ce01bc879514d8e9e1e1a869d0d3238144b60cf8846a257032c31187738ee6219a893c6090c5944761b4849ca21b02ac06650eb81e6192412e50ad8dd215ec375467b863619ea3cac02d0f29411e016910c9c9b14a4875429983b20a6244cc391230905660e18158912f3bec8ce489580464562449c72d22cd2246392915e910f0c448934885a25a44aa440c52b234d21fe18f91a490ef0f6c823487187c245da431c0251c990d7619f835c8b270c5c2c9476f8a621dba41ec33322e520c6199914c905300ac88e432b86220caa110c317044107e60ed81f883f7076c0fd41f783b607da1d8c33707611506294854086c30cd41b04367866a0d9a0f5c1d903d507a60ec81e883cf07640f34223862e088a1d6c3370759090e0ee82428fbf0c44856432786220c9a192c31106490c8e188832286970ccc1a5434786660d1a1a7c333069d10e619c843886c70cd41b14365866a0d9221ac339086910f619c843c886f0ce421b44d58a561352209c52f08251f763ef87dc8f9f1f7c3e747af8fbe1eba3b9c7df0ee5067e41e819e8f0720f43c14805907a2012405c83d10151f4641e88288ee320f43b8400d8fa200323b4c7d10ed11d863e887608f731f443dc474f90621d3a430c86310c1202643188088f4b218c3d2481990ee206240ec877103921b64438884904b221c4124817910e205a401c88710051f2e44387ca8f43221c3d04845912621123a9c8930ea5201e44988068f93224c3e447bd91261ef242cc85910d920be42c882e9047216441147c390b21f0a416c87110591fee43887fa8ecb21c43b2482191022082420c87f10811d1643f8744901b21fc406470191321c02424c8950e01211e44b8700908b22443804561908a1582421c8430ac1210642085608f1321242b04787908e15820cfc789033d1d4e3c3819e801b1d4c006474f8e9e00323a4c74900191d163a2800c8f03070c2948541106a221c3c0813102b6221436186e91066224c3e4826d0575471620583caa38700d488542bb86260aea15ec3130579134e29584d2890714b424144858a5a1212208c52f08211056297841487570cdc1d543af866e0eba1d4c337075110ee19c843a8a7f14a429f453b8a5214ea29ec5290a7942c623590b0a1f30cec87c51ad839246b287ac33b21e9464e19d9192a3230d048c851c1838e4572891c735224545d62dc9174a2a719248a95131867e44c287dc33321f544ee19f913aa22f0cd488b411986760462755c31b1d5508a618f8228884b14dc21250af867e42ba1acc33b06b1139629984e486ab0cec1aa43cd867e0f321e3c33f078d0f1619f83c4883f14dc20f441d8a6e1072211c53708450a8618e82a0854b0c7415244458682111216bc31b05ad0b4618d82d0859f0c6c167444d86821132223c341088d0e0619e8380893f14d424f449d8a6a127224dc53509350a7e18e829e85470c741514383867a0e0a1bfc33d06fd0dee19e837a86fb0cf41be43c9867e0f221e5c33f0795112e1a0844a892f14d424b44998a6a1262198c31906611536298854c89db14cc27644e98a6613a2273c53309cd13ae29984eaa17b0cfc85e454b8a62152a2a4c5310a91153e298854ea3170d048c550f18a6a43c2884c31d221146fe01a90e8a37b05fc08951bb9bca3b9c1088ecea37300ac1a647bf90ee1efa737c7e910dd39ae7358e6ea36f3bd476882111bcd46d611291b380ce081a8d8c77d10dd43e62c190f8a35f02f405c801c869b0ccc1a651ad8a521cd429f4efb9df6114c23684691d313bee77d846108ba3a6a77dceb908ea40d2224c341089139ae8d68e6b08ea3bea8d6c46108ba399a8d5c461206d40e623a8461207146a60e1883f02b61e163ef878496cb07245b251a782721b1c21484d2a34b07fc16845438a52150a8d1c4b1094e285a8d0c6070c0a15c28cfc83710eb21dc43a519d9d46410c22a903aa3373b24824845f21314666199802b020a45b41a644498c921122532cac914de299416e8a3a9e0314d4346836f093939be7378f1708be3c028cbcc4d1a4e117c670444981e611228cac9e1139e0b744bd4dd39c4a374c22f8e1e96cb14a439a853f224a19c2564cb6515ae0b7c56450f5806243d2169c31b05a51e7e3e8879e86bb0fb41ae5193806e0d728c8c0e90895463e29a8531098d463612f801d03fa051c16a518b8a6614d4222424183ba09025b2c2e705e62d928c4c34101d211228c3c341089146162c7803d0b52446602787a9909e1d7e418875e8c6b44643d445938152088a14cc5930c6a0a642b081eb0eaa212216ac31b05a9460e09f8188a303172c0378208a0c31c8c32c86e8a07f162414081e4a03715e42d44e5f8c26183c2b8434986660d22538c1db00ae07e2493c92714e201f456c4e4b9c9640fc1c8901a8f2f08443cb4e4b872e0e2c8304e3b92be235c03e897a9c6738cc7258e3b07a6397a725ce331c960f4471f4e4d872e15e41a64e4b87ae38ce7268e4b07ba38ca4cad0c7135226541558996a2ff00cc087517d8e1a1c0c35c517b8e4a1ba28bcc31b0c7618fc16b504787b20f548235177805245ca8bac1db00ba07e28b9c57d069d1e5e1f0857d0b660ccc0ed8057005207e43cb834e8fd320c43f446698b1219a23bec8310ef945c601781e4a2df1604334516d8fd61dfe3e8877ea2d7)) (q (ReplayFast.packedGroup 6 0xc7c91f5361820a46c4330535f8b1645c29aec63f04b14d6e2c29170a6b3015c044535782fa42ca9aac63d0cdd292e52682e114954d4e18d831906114d46031820286ab160c1fc835486cf0e442c7803d06cd4d3e1c4858f20354d36316934b863e0c6411c5349890e46229a3c0e902294d163198660a687434498a53418bfe188a99fc2f106454cf618986c310894cee3999217838a485a930c443093d191e3239260a6731b0c37553378e0a127299ac677095a1a82999c5ff0c494cc63a2877502094cbe0589262a65b01a402f8404a597071c05592cb0a854cae04a81cb03110d2601d8025009e45441a4532986be0e72993c14b0da213a28bbc72722ed4c9605980b500394c8e39c931ca3c7478c195532182621b0c15d476f83aa1dba98fc72709e6150298ec1cf0a994c6e0e990e0a6331cd498a5317838e49da98ac1c70a85483e175920ea627433400e8247054544862fe862296a3018c8904b4f969e16845a85311a6223f5434e90aaa6231a6434f8fd6a61328944f684ad142d4c069808a13095e27c2983d307261128d6279850914694c3e2ee86eea61b04a424f530b8d824822984c9e9095627c2983c4b50952286a83ac6770d4940967198877204a0f8483a530581e203b40dd53038bb625e2980c4b50962279a97fc13f060a060a8bdc6c109ee45ea97ec7290d8213ec91c52fb863604fc0dd52f98a2a153a97bc13f05a94bd60e58095016a0352979c141077213aa948c2070c1a4a42978c6150182108a906c1ef24194bbe13f9258a5db05c43c652eb806a04528eec2bd25d619c2363c1c903de0b74363813923ba0af4975c7cb0fa94ba603192e4a5cf4a6c1a552e58b82081a971c1c923b94b863e482bca5bf18fc33652bd8d8e4af2934c84524d144d60df87710f0644d296ec0ab037e4b6e92492d9a1a2032a93ac731038e49d296bc03b03d54b562b39170a5a7172410452d18d821baa967c70d0d161a448c484e8a59b048414f52cb882620264048838a59316142f652c781ce095a962c12909394b0e43687aaa58314048f451778a7e45dc37452bf815602a458a419b83de066a904c72724114af60f79165255a0af295dc1ef22c94ae61dd814909d54ace1d992b2a56f1c940df85dd256b01f489552b38e061c1c958c4eb035a43ca957c78502b94ab63e587aaa41f04c4361920f02b947a62ee91e8a55700ec2c8914ca55300b404c47818a121e02953c3130f921d4c15d811b04760a8a952c13309a54a8e0d684eaa5432134421529f826a0aea94ec7690fd5214e0fc803b0e9e1e7207cc0f910a54a6e2d49299909a1f8a94bc1cf24814a568068e8f08ea3f7a949d1770a7d4a462e590f2a51f16641c0528d86da107a945c1410a2a0622944c5650ada19b2908c2070406172c908528787aa3fc2942c2370be14a0e2c281e4a5030684198527f904a20d293ec1cf0a32490293dc67102ba49e63c187daa4ef02ac06552758bfa02ac89552738bb64932938c83b0a81490e0989242a4df18d4311526d827604f400e524385d6490a935c141031149a642d8622a4b717fc05488331072450c867886122ca496c0655267900e104a932c6890e3d498e3018412a4c3190c38f525f8c06088292ec1cd2305496e1088622a4b300cc0f252578fb620ec2a152558ffe1e1a929c0290111494636782d4a49f0bfc716524d815217fc895520385ee480a8e4d1c9019518061758600a49702a406552498a12491e3938540a27f0bdc89f524583da4592921c6c30579490639e854ea47f1704102523d8b0e0d6a91dc729247319c4375923790da1f5291ac1c50102485a919c1ef057948c64058846a3eb05048fa522f8392476a8e9d1d30c4548b62ff91ea90ab213442a522b874a104a8f5c73323d548a60cb9216a44f43442a15225a19a0a92911c0b1082948860df807d015217fc392921f8bba44aa90ec5090cf944fe0e0850923b542b636884ec90a704bc0ad467d838601f48e0913f1072065c86780ca8c031b0c09883130a121c9c0e18529106620d43e4913d10da0af415d815b02ba1bac37490ad00ae16cc31980dd00fe179442991030f6221040fb82410cfa180442251d98bfa476290dc0ab082a0e4431252198ace096a90bc67123c6032a12ac6cb0286095416b5215831a0b5a8f5d1eb2427219c3115211829613aa907c6eb0f0b1e14447520d82721b1c15e520b84a20a7a904d1850a8144d689a815ca40f182c31652058b060d52901c7290ce148060e785190a9d47fe0a084eaa3fb17f420951fb835a035226ac6c109a947e61978742a3ef1f4444651f5876613aa8f9c1d30a9d44fe0e1913ea3e30ecc1ab51e98e4a47a48e051d18d8622442ff81ef10b6450c3e491d10441066e36186eb0336220c8a18220a3df0ecc8f6c14b0da213aa313c369083d188631386f50c4147ae0e091e6a3d320d441c886d10c247928f3c7330ce1479637586fb0c45478e3b887daa3c319c410d91df8f4a1f628eec7350ce144fe8e0913f02b91eb641d87aca3b71cd433891250a8147660558412a3af218431251d580ca027a433c7dd10cd474e8e58542a3a3065c15e51cf82661b0421484d2a39b15048e5c83b10c91dce3b980cca393201c3b551c78e9a1f9a8d3c6c109a546968b086eaa33b14fc8c2c6eb22ef21b441a5173a382459e86880cca2bf) (q (ReplayFast.packedGroup 6 0x326463783d519d531be0578c4328921fac3b4944b0e2214c40d8853327f20b4c6379455829e147a653cd270d36329a637c08926b2015402c8c6f28a317041044c9999a63224070863727f6098464c8241051e314aa24c5310a6651241e7851aa89350d46878cd128770d2c67ac39717f133bea1d8cef19da117467a4cef9a1e1c2429885350e2e0f54677834b0d620e14262543ba86233aa677c3d528760d2ca268ceea8770f541c9834aa7fb50ec044529d83921cd41959125235933be66a8cef1a5a347c22e9430986f4a741a544338e8a10cc42040af815e310a5e2c591186d02bea028cfb2892342405784591a3902bea248d0919d6134405787090e2e14cc3598bcc815f3424a248ceb280a4ff429885350a6602bc6968d27089e2f12057cd0f0d32347c22c80ae9a07340ca288d2ca8a7501467d50f78b22314a435d0f710d5340e34c8d02a8a31a7c6594bc589a22f242558bc4a89f039c12e544d8a6214d41c284caa89716149774c5f8b22317aa24d4151885511e2e085eca88b472c31140af89a214cc29a8bc5015e340aa21c84d0b4551062c4943f850e0792a1ec3f327e914861ff852086cb00fc2ca8364a6e700c42c19372a31714d429984472316005c2b5915aa877053c08954398a6214cc1fd851aa86f16c41eb84d107514e4e2b19392a86b0fe4a19c583238550c61ea834ea85f00dc0f2542d8ada11329e0d3c10fd550ae0bf851ca85314cc29b942780de172c1e654258c7e0972a11c015013102be2988533143a128c50640ad815a02bc3a254218b1245c2a0fc2bf0611507629a853322a5506e29a85330a6e0dec1be8569002a0f32a0cc3df069d505e073811492b3256427e85091439497e31f866e816302c492f541580664e52a09d40b0a81504625c882190421f8aa07c7650eb5503639891c12817472c31254098e660c92a03d2370dd1501629a8533280145fe073917ea80718f48c5540181d2111a8a9c34122a54ffe0bf851ea7fb1a548c753fb8b0a49629fcc58527ef0a1492c53f58a6614dc2df83c4a7e717c49f8c5ed0b7e100a93dc7270ddd48a6287807f037e1c9417b922924f54fbe2798a8aa7db1b440a582d4a7d70bdc17589c0a4731ca43609238a33f14a428086571126467c352495992b213cc4ad53e98e6e1ae29f3d2990b4d4f961c9857927454f8e9829186a3f706848fd53e1807e07a29d3c05907b24e9a2aec2430f6a4f2a21dc55d08751d9e3bd8766a7bf1c5431653dd8b8217ca9edc5bf07910f6e2e583ca810f01641ed8086a7b3146c0a08524a7af146c29293d5828213b29e9c4cd0d0a13129e8c591007607a29e7c2bf04b94f0e02c85b127854f362c78391007a0d929e5c5b3042229c29e4c59125ad4f1e2c783910b514f168768748a7870f6c1d653c18efe04129dfc3e106954ef6036806f05a94c36348930ca7770e8c1bd53b98e5e0c9c43e86a4a76f02542f853b5838249ea656c28f19594dbe2c0866ea5ab1604963c3f7236316fc2f95195872e013a69ac2e1155121f63ee887c9a471cbc352887d0fba0caa66fc3dd1079336e0168cbf81d2044265ac565192f15b43334c87857226aa624c7550fd530ee2ab824083eb0c6c18e81f51833095c12c886f8026174e2b381e483eb327c60c827903ea3294643936f0ba61b7c65a45d38ba61b7c61d45d38ba61b7c66145d384c231540ec85910d36174c31886df197d174e23a83330cc221a4437886b10821fa442690fb0ba6169260ccac91a3107d656481f51a312b2618d831d19bd07d66528c8726de0c6c38587190632193460c81f5189230bc691802b08ea037c3188cad04e6325c13c8cc50d662b2469a4c9786360c7496a825883eb329464381f5192e3042652c31b063a09fc9634c9786360c6464b82790611325e0d381af182a060c326831b0e161c6418c8c2d0d66299634d8a6483eb4d8c2c2936f26b64bbc13c8c71192e30e4652802b08ea18c406f833318aa07646558beb0b22218c01d87e121be1d1442081f503d1325e9ad8261192e30ec65f847501be330c5f78cd9872e4662564c69b159219848d88106992f193438587190d66342c18d831923293066326831b0e161c6418c8c1919b64d6c13c8cb5192e336435991958d364652643cc870aee15fc66c4c8786360c7464385791a6e337e31f828104b1321e11d8c870502337a9d9c0130032026a9d8c01501354ebe0098019013d4eb601d804aa7570aac4bf53918ace4e429d4c69b0cc14e9e26883aea74b01343d485a6a7471a7c2d4534d8e3a1c2c9a653a18b1e169a87fd0ff07594e7e31e9186a73b00941a6915100994e6e06e8c38a7331fcc3c35397804a1fac3b0804ea72b162414481e4a72715a42f953918ada17ca9c7c5810ccd4e3626b8444a717265464f53898d3626a29c3c00f002e04529c2c6950cd54d7601e804e990f0c6c18e8cdf26ba321a9c1c057010d082e2e5806f04154e0695085a8a6ff16e41d6537581ba09b444ad375236222529bac57704da4dd29bec7ef0e914dee46082ab11894dd63199374a6f349e40ad53778d2a13321b0c58f06c14dd634c846d0cc143d62c390f4a6e70ff488553718c7a199a9b7c31b063a4db6079864904bd4dae018910a86b30ff41ac536986360c7c18c89c1130607bc4b4536786360c7c9a853658e161c6435953638636) (ReplayFast.packedGroup 6 0x40402785ad026613d401c87311c9922de45b82610b22314458d8c630b0e50ba58dc8b704e611fa3bbc7590eed006e2c88b1b18c6500c00d8c5b08a243da58dc59108a611b458d8c5a80371644a018c5b08aa113c00d8c5f21ea302a58dd405188522de45b859118ba314438b87090d721a7c2988a250a6a286c2518a12916f16442c785530a6214d458d941d17c211fc62d84c5116e037c22f8cd89637098c5e28b1b0b1e339258dc5910aa6163429a85330a6e0dec8ad8c4f070a0e6c00b80dd21ee466422f844718b5098e07b8262916f43dc1cd8ce4916b1c2429885350e2e1acc26348b3a1be1d5a38dc02d0229168e01d85278b521e2c0f4452180c6081a1acc58300620d6228ec03106b511fe621826384c6149c298853302fa1484293826302fa14c4299851d1a1e149c131847f280a1c2438b83cf07f62c6c67a94150d66168c4598caf1a4a34e434d845d0daa0d1a2d1cd0f04c6149c23f8b1b0e361c2431683fb07ea0f3ca0287170d6622cc2d18cfb0c623472459cd0f0a6a14dc2c6858f231e4eec67245a399ea347419994050b46328c67d8ceb0d3611742d883470fc221042ee88b28b470ccca0288b508ba329c67688b70b4616c495048b586660d1c3f087e3109a168c34d8c9b116a300a58dc3fb19a111fe2ba857928723372131c5270036302468781b70e121c5c60982a51816098c3598c3508fe1a6c60e8263186a5014612803316362d5c1478c0f01ce09fc08b89a902fe09c460b4b1b88ba114c60d8c270b16215e1cd835a84c7501461285350a660a2462990c3182e303c131828f163e2c742148b1a88ff304c6879405184a1c2438b86b3186a1a6c5e3847f10ad300e2d88840978f50146128535178e114c42bd18f184d1da60e390d28a4f1da4293801b10ae30ac61886dd282a30d242bc1b70e2e0a94019870903524e546118567180600cc1428856984700cc38481a9272a49641428c038662300c69c8d330dc63322601cc230dba1b846188c03198d308e6158d310dbe3304601c285179305ec1874a3581ce09fc90c92ee90af1c440d8817b061e0c3411992a921ce006412d82d68ed3311c2938c4b0ed21b7462647698a4e312c00d8c09188e508414386e318791b6611690e68a4f006c62186d90512149a36ccd0927f232f43708d1c8a4f4d6c611401b803650a429393f507de310ca248c750a6614dc2df83cd00aa4fd41f783cf287a343c6848cd127f234ac65e87eb0ed21b623cbc0190022044236cc20d02ae0222293c5271885158627e85091791149e6878d15003631842938cd1285215841f080290aea50ec108805707c200a460145618ac2505464046d5a532406a2b0c5310a661b7c28f817f18d1149e63094290a4e158463d8c6b0666501463b845710e21f8c42686dd2852343c42b901b269e0e14a0d8c6c8ac3318468794050daa512c6878c61280a1b5442b85750db2158431794151a4e115c31b879719260adc073827f04b9215e6878591282a318a2b0c3e100520ccc2d9821103b6158442087650fc24d6428688708db3505469946d58b66076c2ba86d506661b7462f8d2108ba18c48af88708dab1b7466b452798c2343c51a94150a4e335c36e8ce08a4f1a54a1483a5289a149c640869b18cd149e1f08029042231e464885b30422015c1f080290aea14c429385330a6e31bc1a586d90daa19d43f087eb0fca440c3b48857279607dc9ac93830bca0c4c27e85090152186c5df923124c5324634a8d33289a0a246484c7984220f8401494050d2a1b74690944d0c6231ba51acd0f146a1a6436e8d28946b50a46878a3518f23354696821100520f841448c91070a0e24a0d8ce699231a54637862f0cd128d6687869f1952343ca149415146931be2d981db0aea0ccc1a587e10fca210442b859d0bc928d61f1857519c232040148393069608443f5876926b2053c51a4c61a82a5014a148c6f04c20a1413f8c610dbe32f2630cc811a4e3324649863701c2157251ac5310a6613f451a8afc980714c42998c608f6f510c3f140af872e20c200dc0af1886006c3db8c028abb0ae42ae4c618fd61da46484c0398c2300a648d4550111318601985310a66147c0bf8cbd0dbe4e5468e4c0398c200846014c61980633cc6698d0f00b20cdc63045d38ba6096a630ccef006632bc63081d9022a035c073874f19221e4c5f24d2b8af250ea677c03b18c1334e1448caf1a1e1c2438b8d390d661a6c69c94051a4a463c695845315f11ede00d87b71a29332e1cb93968f6f084c62187b7197a32ce1428c6f8b1649623dbcc43015e006c10980730f6d2fc6548807d12751ede2988533197a1014a15401b988602bca1a8c6f2892343ca1a9457280a1c440d887170f6e00cc9fc858527f64e54977826119de192c16987e10fce1f8c86f8859109a006c6598c9318c6301c5f2c28f2791006e38487170d66343ca1a9457280a006c8c78d028037343c00d8be5072e406c2ab85910cc2117462d4be597e208345f2401b9a1e1c6c29a87170a6e170400d82090b1a166c00a85a9070a0df264cc5910b4d314e298853327fd1edea1a940519960cdc02c8cd30b0a4bbc6448c9918a62fcc0ee80e10f6e00ec3a74c6f815e310ca1a8d0f289231bca2bc5790aee512ea0a8ce0a89300a40108bf298df02bc621944b286a5014a2487e10f62)))) (q (q (ReplayFast.packedGroup 6 0xe2c82246698c7e19a2a56c06100be06eaa55c04106fd17162e28206a95301ac0dd54a788be218aa52c27905ad282e2558a0aa94706ac15154a1872e3522a4fc02d013e00640885215949a196c5355211a64e484490a46a79b2e1a9aa4ec5c50409510e0419442a14b19ac852549b805e439aa4cc305049a430aa4bc4af12d5525640587daa6af039c9ab549388c23ecaa48c87d28fd523e0548aa08c2f15ac2b68616a91b068c24d4cf385a233cc1695487a90e0a8aa45c7cd05751e1628687848d571aac4bd548989824c6aa43c1ab05ad52162dd85eca90704fc182824505a54cf699e86c305d6220c3744caf8a5a32bc3608825109130763088c1ca9030934169547f8e46195c352547d92e212944b9547b85fa28b2a3ccfcb1f3e0f8470a5477805a0442a3ac249054151ce38387150cc61acaa38c49b092e049c1bf434186820cf424b546f868219242b8546d897e1ae2355c6ab12e151ae4b1897101fa2512379c5f509391aae25889768d4f1aac37986a6a8d3050422554618e4e5182a33c2e10d86519632b86e8a8c7030c0dd54618a0a14ea9ffc49d27fe125aa2fd18709d9517632b8659133d1e16374878502b52c165828b1728b7197c4d44b058cb2195c5825293a5264ce2a15c87510da1964a1554599f723ea41c48f9aa8af25a41568962a89b0bdc51b50bb8e46195c85d544b868a0faaa24c2bf0409510e17c87230cb250f62f1850f02be1e14377543b8e5a150aa1cc07f145d50c600c8017018550be7a383971e7149ee949927a823f047c24151a9a3521502a15c6e70df21a92a11ce530d36395aa0ec809181d506e6a28e53072e38d2a0cc7070e2a1aca3f9c7f3269d501639385010a7d466628482f723314ffe091844aa7eb0e9c1f353ef8eb21d229f3c4eb09ca05148c353e38e62150a725c7310a7536767258d9ca74300f48c993a0a7c31e3409550bb8a161bba575c50515d514de05b806100ca14dc918841e9c2342ec70d8e0d07a638429e7c6e30dbe3f4a9d4c14b0286112a9d3c44b09354e5e09482a4a72b12f435c4f4188ba3d029c1cdcb20960e2c832534f8b2a4f82990c1a309393cee79c8f3b071635b21c7c38f20ad4876077921ca61f22cc9e8530b904a1f5297cc133255e4b420b0c0fd02bf057c0c781608f031c9c3c052f389da147a962c8d7117e0aa446052a1934e4a6651382a913794a2e13e93ce895b12b42598a0aa4ff3f546c283971f49474603091d0a4c706042004da79b4e289a930c14b05ad45468a880529b8700ec87b478b8f16169a193c32710fa1aa26d3ca2309622842631c67918c536766e18da71b3936be6d78dcd0712368a924c14b02820c32918c043091e0e0290ec2c104b9486e74f8c3d1d9948663c581eaa407003ca1151f592ee12ac4b951db8ebe1e728e8c16901311fce3c987f3222d473e1558964a38b1c1c38a86650d6546b625a896a955b176c556519f8302027280fc391072e407a8ccd1ad224a1f7a8c9c7a90099463e34d90a4a2df2abc32c8af8821f043c8afc0190131456e982844ca1ef009402690d3a2a220c2861c13f05a53b161fa913a9b2f21d442f4d3990721876430861c9a671fa40574d3185e20b9455e4d2b80c6026a694c2d525ee051c04f4d27804a0e5c692c03b27a23486459804c9a3b072c0c14d15a7ce0d2a624cc4927a133d606e8b1e90e721cc3524cf380d6081a677d40327c533b62e191c499d715dc9d44bc789e22f1a631c72318c53396279930a99bb1c949874cd985d247423c0c2e50f012d7e8d18b5e982f071c60b4cd78b0217b2669c029286133462c893e4999300a4a0c4cc785fe4872660c1c723b532be27c91ce912714a444941f7842207da654c1250549329e344926099370bac9904c91839e4be2640c51725e531ee0e0920298f3073c9454c778386492263ac51723e921fe367887e90e30ccc43848638666218a3efc7350fbd31be2c785911e0531b61848c6b861e04fc16b40af8af202ba0fbc0570b6607da634c4d70795045e019817f050a045a633c6912589318e258919e853719e414d4c618a2a4a5a62fc5411012105262ec14109d1316e0e7854a989f1b246274c5380860df2628c1ab03460612627c141087e145c2744c4d8b860f32625c5170895311e02081ba882302ac2084c3d88de11d47624c35988e30d461e8391205d30d661a8d98988f311c61a8d96988f406461ec3970716415a61acdb907123692618c64704b914de29b80b7037530ae0e081c51171309e4a789d7184b03f44cb4b5f96be2892611c5fd01561f6c3ec87711016218490d80cc983b18342b84c1b8a260ecc959854f03420694275870f21e5305e05492d92381221e39a8886982717743928622981f02ac2fe8414981707543a0854c981301b426e83ca9807018c1044be1839602548ab4bdb839a0cc25e3c4a3110249fc29e4bc5855628925abc58b23252c7e3198240963b4fbc5464b1b8ad2081245bc581288d215e2c0916f0ada17b221dc4d108764e9a2adc02326b915662c5803710ad04061c2835a815b037c22a8104803716445f080ad003612842c887090e2e314435c869f142502b623f859118a2164458d8c6318ba22dc87b8397004a2f6c2a985590ab614c429985372806463c62d869508be037c1a68a0f140228343f087eb0fc602b43bf8761109a) (ReplayFast.packedGroup 6 0x10daacac3fd0139564e39e8548ab2300f41b14135806a160c1f7910a80b7440c02d81f9026a1d12ac7c63704810ebe2d883aeab1b00840264ccb8076332aac5c0370b1607928acc60922b24b92ac4c31d0d0e1c7a1edc06f07b5561e34286b2a8730204a1c55859556560e32c8ae6a5a70b1c9695581a8b62cc432c8baaa8b7195ca2d4bb58c8a190438f46898d121c7c322849e966f2cdc32c8bb4a19306fc46442bda1920af2abfc63b0c721c7a43ec1c50e5e21f4195557d837e0bfc03e815caaf7162433755798d8213dc3725577838a55d617a8670a56b06fc95a5573821604348d751238e6a072489155718d061a042b8556f8df61b9a9e9d3d30d6555b62e08c029f9b1cecab34fbf9f7e3f3422e8f9eaad70da488e81b3084555a611c954f81821854aa75567860e2f6aab2c731262918961b492f080a71bf431240518d0a1272000c05300020142ab1c2872841558618292f6aabf1ce42608548aab715a42b6955aaabb043404b818aaab7112c00b837eaab316fc1e6555786f652d4aaac5990e3d2c362fe85ff1619554e2c1835aaaa3162c1ad554f86ae460411446a78b421a9c6cb554d88a63f02aa5c04106f955262ff8d96aa2b071433848798b4217fc43c9334a3c707143998c230ce118d62ff82230c6a365e3959514992f478c0654ac38b42365a171c581192e17b216ec63d08890b6e17182dd155e0b6c56142dd85da0b7459142e395a20b8c5954ecd9d9a4132aa3c51918b55516aa28aab05e22b2aaa2c2fb05ea2ca2aa1c5fd2a4d4cee055933aaa831b0c3d555178ac615a42f64d979b2e189269ac37b070201048794aa79a6a2a9a97cc1bf05fe01f497c4007806a001a8f3c5c7078947762de85ec8f971caca8b47ab85ba07bc39985ff0f5608840c8819723b91eae3d591430f961f4c15e818f23cd484e39c90e082131ccc90983248207042400281028827065c209553f835606cc0384d979b2e1a82a9ecf9b07263ee29d6c0232759336e0be8cdaaa770a04334517f84fe45faa3ac68b28e94e5e3439396a447180c91154898e725222a4cc6cb293154e63489396994f048c6534c818d9a3202219c339086547d68fa897aaa6f3eec70983e11f3554d61088f24aa670f7c7094b5f82fa527a505cb5f1416284aa98c4a312e547561fa91d4a0af170c1e24387870e40641c6902e870f0e4c1c39056aa57225c77d846b08a23afa5e7d52b179d54be8c084028fcb20b43f24e4987a23922712ce2508ba38ba84ec4611c6d3b3684e845f1d9954b60e99156a88b1cc4a228e4aaa572844a94c4a31431473639891cd0c4553eea7d950c9a731cc469c85409b1f52ec6c75527a9f6479a6a1cd430712352a833c3970716419aa7dc86729f54dfe02e937eaa4b115423390989d7711b423284531d753a0601d8d209b3739f4744845d1d0135d66ba847508be3f1a6bacfa708c23e726afc6310c6635d26accd9b1aa6356422e8d5e9b37366c23a845f1b81366e6d184611b35504e3989412aa473e6c6bf83971f7150bea178d6caa3f362c7fe83971fb526ce15589b2a2a320c40129150a9af1924a6b44ad807a00ec78142df85be299c56582e716b1129625284aca9f3121c262532fa9f2547a404c809265d13d627a8bb285bf548c17982df157d548e51782dd14bd54860ef801ca39f473c4bd494b9296257a8e9c73123a55416a8289e0aa3f52fc4ee4f499caa3ffc1068f48aa3b10a483e51d7a60a111a563cac714720b745314879a3ae21e2a8dc2ab1379474e2ef91d2aa3307bc0585517a7c61684a0555158b421892a89c1d301a92f165e289baaa2307044a8550f9d76117474e5301a60227b450784b314495436399832aaa0b54144ee550b855626c2a84ce4b2397472c3105123a4ae448aa83c38b1c89541625889d6aa071cc48e9550183921cd42a1912525c52b1e17982df158d468e8d18a0b9416283aa7fc08d01264332a7ec1a3036603528d6d1ad12ed53ee3998622a9f352fc0e0895aa9ef1b0409984fd09a553d60e0895ea9e7200c41a54f18b024b7aa77c3d51f59409e2828540a04b13bc8c142bb8536065415d4e338cae12c4280917690ef38cc812887707c60f7c81354ed894a3672a75c03f03d553a62ed9338a9cf0da424f533f8a2a47fa7c4cf851f2a0f4c7c4477f8efe214283ac6590e460714156933f10fb21f483a54e59f721a647de54e39f6a5386843869b2105537e41c8542a9bb07242a154db90da1b92a6cc17503ad535e079844aa9ab22fc46282ad11ad528e12294a305a54c8699090e0864f19e41558326a6f74dec46b4c5f8e4e317aa69c1a10a9d53460e790e0a99f40ac84283d320d553361b68044a9973ef473f82751f15252e4a782ab129526ae4e082ab13554a4e28492929fe713347da4e279c4e3fcc1ea8fde8957289c51184ab14315326243839ca98f165c1c154c586d2131a193c72f064d02d605a8044a98726f415589dea98336d48298391210552fe0e481c3129d4c4e6549312a97b2cd42798b32a97752ec1c983991b0d52ee7f083951b25363e8048fdf072e363a256c9e713d2129c4f844a5895a284c2528a1aa97336d48158397210552de00c825ca96b165c1bd5309802a003c8668044a60f29b41758b628de74c1c984434186821bcaa59c2ad133152c62be90f6a95f170c1e45063a0c6)) (q (ReplayFast.packedGroup 6 0x14b4295843c801b003440083b0ac0f0914150829f0e1a581a057cccb015d43f634393e88bcb15f410885e521fa20c2869d0d3009d53ae2ca94ea9d873b0c22f9096ad3f0a1ca0a818aad3b0cf419d839caa571284a95569b81525a660e380caad2f1cdc3595695838e4b6696c854083370ba40cd5693838e4732b48c3d320d95a3e03e92dcad1b17f4a81568b84264c5a3c2c0fd0cbe1e123e5c4b50f955a261759338ad0f06ac0d18186ad0b425481e845d213d40761c8901cad07182420e40098182002209dc13b0216061a7c0c1cd060e061a763cec71f0209b485456818bb64732b3fd199147559f63578742acf71c7c26f96249f8707244ef4e859d0a3e8c22f8fc2acf3199435b5677a056421c23a8eaeaceb3adc22f907eace70b8499c4cf187c20f5467856718a12070c904566f80da0f32b36c1d3242516ee2dd85bd0e3d518ea569462acd7257407e89a6acd31c0c325530789ae147a563cac7260d599e0be8c5aaccb03cc878566387a63eb2b30c73929a15966b2c89bcacbf1c5438386b8878702ec1e1518fa31e4282b2ec73b2bfd596e17289c0acb3269c15389dea52b4a54b2c8e8b08d23a4ab2cc46b08da3f92b2bcf9d08a63e9ab2acea308ca3a72b29c63d2ca30a1cabd564f8b120a24337564d840e080cb25c5c905a55926143866aabe757cc72956478ad20f32b22c6850935590e015834a88870cf41b78123088559062f985bf29dd58fe02f90f2ac7b18cc12144438936110c2b8563b805258e62bc85911a2941ae83583d51c9d275e81289d687870f0c8795637a1d64422b1ac609298d50ee0e3943a8c3f458430f56338c66099c12046d5872e1b5405752c39fae4b0c70e56318d9e0b5ab17c28122114e8e2c893a2ac5b00ec0274431807a0ce43f6874508620d9aa1cd43911ed58ae3d485a8ac53171c26d83caac4f01bc2e58206ac4b2ed422551e789b6479ab11c5870cdd588631e961f89ae112ab0ec5650ada19ba525ca4b05e20b9452e561b87f6470ab0cc46f1991585e1309420ac2b1f6c40585fd015648ac05587db0fb21dc443080cb224201cc2e78406a4cb14d493256138a0a4822b08c64704bd17ae2b385eaa6c318c406f9360a87f12541c146a98f1a045229bc2d30d9619ba210c1d300ca1084383871d0c2214dc98d41918396061a067c581287d03260648191019d014e39587d70fb221d443080530d51581e0d582d2902f14fc23d881710695206394813309fa4ed2812d607204a25c2910c4c10aa14096115898b04662334812922112a9317e36594808c07180c62f560f89de1dbaa74c72529d158362bc8397273940968129606ac17158c2b5866eac130bec8f45025a04a284c39d81cd06620c0c4b889c70456580e66c898aa04b409418389710e460734ab3879b0e7e283c508822b2c06262a8e5d1cb23814b0e1088f2aa04b25c44cf82fb28ba1c8c0e68233046a08ac4668a1113164b0c4e383030f36409450752c38bba1b0c0f786e72586459279bd01704223cda13bc2e504ed581e11a8a10ac07580c812c5ff0bba02a40e38cd92256496c2a089c700e64092b02c73b17b5580e11988ccac031cc493854a98406019ca5455ff8d0e1ae2a05c5ff0e62502cab255fd8e62496cab255fb89b21112afcce8708be3e926cdcd751b3557d6afa8e56966f516c59b55f793fe0ab44cd558f81c2563a3dcc7b910a157d681983e1212557ce81783e1211d57c6730869b1cc94f869f081baa9df384ca778f9aaab3100caac840a95830bd41708ac0abdf473c4b4556f93ea27fc25389f6848f091c14f53c5a4da060a0f4d3c503d14cc60ec803b266155460138151011139be0e288d28a4f00fc2934ceb868e39bc67542418b220a3c2d4884b21be1ec40f5800b048150ae0ed80570e8949ee01b95508ecf1d9c08251298e521774ab781088f7b1ca415683230fae50ac3ea47bb8e4e49ea15dc583225109de154823d0d86196415d87bb04ed0aee3de87c9057557b628481c322ed57ae37386fb0c3d4496ab291252a1957a60a081cf0a2a061a952c4f7110113e627c92a4abcf1a1424b481b904a206aaf2c31f0c261c7a0a2c1490289578e44786e68fcb1f9428855e185020b4aaefc6cd067e13aa957d2af0dd157760e9854a9373276c15589b8abb31074aec90f2ab8b052c85684492b89576e0a595c58da20b4a447c88f0fba19c219fc33f0b025712ab5c7070e0a55aa0a2c145003949168a19244abb306b420c84eca91b484c342948cabaf0dac3088422abab107420f87150366127a951c41d083e1c3c95150ad829642b2366c6c90d9a15c2ae9c0b70845574601a835aab9f09e40f255cd805e0262ae5c82f0a21572639c8548ab8f16f42df84e4ab8b16fc2b855c38fde0d82ae0c02907561fdc1a555bf8c521c7aadec27f282d16e6297852b00ba16e41d855bb8a5e14ac296852917aa0da45df55b984e633aaadbc7370c5956d634286b0ab67005c08855b1883252aaad7c52b0a52145c28c8bacab5b0fdcad5c065013556a62438444ab4f12ec2a843ab8a5e14ac1d555a5829e32faad1c52b0a5a18c421a55a1802e461aacfc52b0a5a1174318883d238e10d2acec52d0a52115425c9597101a207aacdc05f00ca43ca1d4c52f0a5616c41d443618a5e14b41b043ab80b20eaaaccc1530a21565e295852d01be) (q (ReplayFast.packedGroup 6 0x33844318c06836f11fc1328261036d218e6658862836f343c0d48d090a6214cc3358695036e146c1e7801b2b16322436a8be8836f162438b81b7054a18fca14c25b101b004c0f2443ba222203421d456181ba15829e0c28f2b1d3356a1683cc97e733541cc8bf2a43f0df476151d98af200ac1a74561a1f600ac9e041a98352158427b85330a6214342808a948ac306a42988533163a14c42998560997b17f439891d90142188a45ac56503c91c4601c93ee836302ac2fe921e835313bc0d881a904c606143889563116a098c38485310a6a1c5c29986b5141634b462284731a1e340c65bcbd109e62f3257dc01100320452388c5330e222bec28084f315e92bee38885010e2232f42798afa95fb20e4867969895f71c2429982fb05ea2d14ab38b848e23514c57d871119792bee29885350a662bec57e842915ed1c46a2987110a620bec17a82e92e42134427b8cb7168e2db4a149560ae431c2429885331692559c5c7545389de06a40d89453030d32de2988af70e1232dc17482f516da5af45c355f78a0224da5bdd5f713a529fe2798b7a89eb13cc4fc44f189e2140c27a44f194fe13c453e45eb8ada17aab8fc03b18b14ec600793b09b933724316571d8a324c8ab71c505110d4fae9f5894d05c2253aa51c88d0fa2222440e96b4a5034a04a5182a30e065b8aadfc62b2b7d5c6e2f385e90ae1578614395e0ae3319943318570ae2f262c2588992a20b44141b3571584e64d8221cc0df08be10e2b89c3f5233d49c60a586d127da0b4cb13818d215948ce11086fb24651f3693887ccac27178c0e39612a5b701f496d5711870230d2b87c505245d4d0639285db26815c363b193589d3b3b048588e9ca2e702a48b9570b8bb653eab53c73921e610740d290e1098212f41c045078a0e5a9ab84d13d2af95c1e3a09200aa6325c4a988976988f010c62352f989fa4be2b82c07f2269499e3928659055a1b9c91b9408a46b052c368932708920b4a1d3c0ab038a020491a83a701961bd4933876aae07177ca7d57018bfa177ca9356ff817e0072b7ec1c71c6545ce0e39172adf70fc489d8565215d3b169938ec521595be639285db25a15a0636084f3108a20cc29e55df811a0352066cc13019a032c01e802100b2013ca078088aaab1414b4047738ee6365a2d6c035268d16ae2d685530b55206e011804e8b2f165caaa411f9036047a19dc33b2bbd1b3619d86cc828b0cec0a253c586764f12936c33b24d955c619d9570aae70cecab9522586764892a7fc33b29fd548619d9520a6130cec984531386764c4a60ec33b18394c9619d932496a30cec5a84e5f8676397a8d0c33b2341463619d918ca28b0cec8a250cd867643322fac33b0be9007619d801c8ae30cec2b853358b424cd2b7bd2370dd9104e27d85fd0bb61c943608413111a1b92b7ac51518155bce34284bf27d15a8e0d796a2ab83131c1d0529383864a4aa1ec2ff287949ce3929272a06f119481b54dd87aa5702892c1c922491cd639a94dca87f1664a1f55fb8c8a57eab0cc57f2c3139be0e48e6e848f0484123548d897a523215dc3ef057518361ff919e878718341e151af867646ba8d4c1c323514a4e3939292a87b020ca1e56f18642252ab77c26128b9519e394946699df18f4677552588da5492a66c0bf29994af609c92bcaddb02dc87956738102177c89548a78e62229a937c5ff0e6249bc8b242bd8d861ca4b3982bd24755bae0e785192dd31ce42a743c9ad120f22b73c5dd202d5b96150829f0e0a5b8e0d18330a4d7073493542998a261dba0f9c1f305315b8688484c6adbf12c4a0255778e5255da611c1c50e66308ab6ec1c52a195a2628983ccaa8706cc1144881838a550a40dc81b110112060988313037e14bc36187252d122234441880b033e21142408c0eadb70a3c70456d98e4a177437346ef8c1e08a2376c6ef0de21bb2940c70d0e0a0c0494082d2adaf0c0c9f656d58716009414794eb0f261d7c9ae56d385a60b3cb68c5c90a415b3e2ee89a6aa571ab4357871ea80f11c422f8fc09df706940d6835d215e0612761c6830b35225e77d88972a563b0a6bdc729280e0c921c3c3871b39357e6af8d7b0c6e370281bc46908a640dab66c46508c6113c81d56cb9c463fec0a98e8cad935b246c383911fc15b261c583891b255b1e8fd81829847308ca86569d8afe0d32453c1c72499047e33f811e86770cecb4e88a6867b561c26286b686770cf419d8c34ad8b1cec39b8238ad8719348bb56c18e72130435c56bf8d0e0a92b5ec30317b55aee34386b2ad73074419856b7804a434ab5ac429090606548d356b38cf20aac35256b18bb6424ab57c2f51ffd5ab616c879a857b063c15e53efa7de013a08fc429023d441688293c6abfb3a5c22e8eb69b93173c91d4da99b3e36a41c48dc890f31cac43c5257838e57f23efc2f1055a1f7a8b3c1c722cd0ca60e4872724ae0ca239fc73f2acd104e40587d1074e104c26a4137826e469ab55c2cf05a206843818330a9b7536c41a56a988aa40dab2bc44f1d315806b008864a9030bdca404fc7acae11a42288fc68f6b18dc3da4d398bfa34e29bcd3792a295a9e03f8c1682b70704099815a8dd31b0439486e8ad4b02a495b56a383621c7ab50c68705411ece147958f0f6643b4a7547b581c20ae412187b522e9200609f82ce887b) (ReplayFast.packedGroup 6 0x5cbabbac27905ae5dce0a381432a415dc62cd8570988f1cec623572d802a5cb2bb7c01b07055db61638204aed72ed48c343b7876e43ca45ac203040a004445a566bacd62842b1bd63721e1397672d869b1cb95da603e8a5aaecf1cecb5d576580360e02bb1c1cb0309541e9f384449c635cdc38f4d439c62350c1cb9506aec35c7c0dd5041aec20e726e2cdc520820e5c8505761874612fca634e319c6238f41c88d40aebf11c474c575d9d3211d48cd575b81ea0072bacc5bd2eaf1b2c2b85265a4ca1a342b84a518a122942baac72325f14f4e9e984ccaea70dbc2cd575189ee2e3aba7c8b3009d5d360178d2aabef13ccafb574b8a024822ba4c5770d36441212ac25505ae1b3e3678570ae8f0c7c2cb914aae8b424c34d908ea31f4c448c74ea19d963a841cb8d5cae87101428b94269cb3117c23a8e589bc32ed46edcbed230d37566ea8de108ba376aba0ce150d323862b9fc1790a8e075ab9ec18121cd4c1e29293070809435686a973bae7611c42398fa6ae773e8423a8fd2a1ab435473e973988de3a0a753cbd10a122a4274ac5011531356e235846d08ce41226aac59706fd354e6a98e9f1ab60e2c7534d539aa60e5c1c48d549aa7354c1c88e94ae6f1a3c3458570ae6b1b34b99c14509d55cc633c89b6ae5f4ecc04d812b1889171e2e3871eae5b006409542c5858a06eab95c48d0d255ca63078e5f2932082224ac043092940262dd85ec9f1f3e3cb9490150d3a4022b94c69b0d3e40329c1cccd17de0e5c6615007a162401c2388e8ea03f17d46294dada706407c6d083891b595c9e6c597271ff95b2639b97191fb355c435948e1810602044704a6780fa299a6c4d6c91b123f62b93c3911fd1508ea118e12a943396ca508e38ae4b042c9924f8f9f2e3e4c34c8f8e92270ba44895723811e5482b19c69b0aee58cab90c5bb0be55c7e1ce848f07455bc616a86cf19c11d463a89132ad3b018cb698202acf7018404c562b891e04aab12c335066e3f9ab08c585288d54ae12f828aa01754ac7ed47c78f8e402aaf6c1ff19c3078467055e5835a06940c355bf8e1a1c0c35955b985ea0bfc53355b582ee05ac0dd558f8882147aac4c2f505fe29aa762c0630b96460476283cca7430e449d0557f83ae06eaaabc5810be53fb62c88eea9b133fb41cb8d88aa573fec1e88ff0aa1f123c1be4d158af234529d2c03b0b224e92a61cc45013552b69f486b70b0255c2a54c0e70039529e06980d103754abe09986c1255d4d562c39354a8e3233445f80fd117151b60d681b301e929a6b788a68a8cb01c400e54638d9a1392a2ad4c3144d514e37186e12125512638984eaa85b098412d54038b8251229f0c7190e161ad299bc68528e14c16323825aa5f7171c1e644e389c65a8a976c2cd04111d9e7888eed0dc63c3221dc6cd09d5041e06f8153004e10ec3ba8106810f009c3b38086a537051c947c1430039125624a928ea517152c2a481a3266d4a060f085f29013202463b51f7a64a0352635cc6b05a1475e9f694d6a37309141809280a32f4b448fb91a6a31714343bf516d8cae1434376515b9cbe18c68d78228887318c421c5153874249ea86bc03d0722206a80bc2612b153a462bb90d68f8f3a443e390129d23404c1cc8d948f8f562c8a982610b16405c42788510ebe1f1c7ca8d9505663bd401d828f10363d9c9778e90a02f562c7ca915322b6405c2bb85a90b223bd28add15304c250541408e911ece456c3e2875f1b2a008cb168ef4a2b70acc1478ef4a2a71a7c7ca511faa72112287cc57f237120a623a882922da5a7275fc16303753a8e24d812302293a6687c8ea31d7e11bc74c4ea388ae116475150f9aa1e3b22278c4f12539411e03581ba9dfb1b0c17595ec9a5b16049b7961d0c7218ec68f85ec988f1a14a36401b8036311a2cbc01b0b2d347e00d95be9a1f006ca954d098036518a2ddc01b0b75340e00d967a99f7006cb124cf580364f82354c01b0d51339e00d94a899a3006cb084c898036579262cc01b23ad1a2600d86889863006c6184c45803652b25dac01b1769310e00d957e97fb006caab4bfb80365622323c01b0c8d2fe600d92ec97e7006c97d4b5180362d425f6c01b260927a600d904690d7006c88f478d80361e323cac01b0f291c7e00d871e8377006c0dd477f8e4651923a7c01b176a456a38bc35725211c2600d8c4706fd14d62bb886b0cc113c628284f08a671ce425e95b48a63589c8f6447f8c7e4a2a131c595108106de06e874e835327b425189e8815b18cc1478cf51dfa56e200dc01b0a6214d40568263098e282c6228d2d17fa008c68785771a0622645098ce708c2462c68f40ad80361c5c38486b28037343c131847f003606a45fc940319f602b423f41a98a6214d41c2927b098a2fca056c0df2e3e008c0db81a91a1214c4299804f0eba1deca2a80fe8037316400d94030a6214d401585790efe2fec056845f098a131c1c28c888eff15e4015801b0a6214d4b8f839718861dfc26386952232406a3bfcd1f1996529a056c02b036e2fb45fd8bfd19a21dfc0564ce198be15c2651c5210aca45c2649c03721f1322634a929b0699310e68783992e3e006c29885351886206c8d1962a980f006410441b7836e328a5f4c8c1054e23120dbcc5908fe099413982631a1e098429a8533036e324c8a9958b232e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3ea948bce878b170c1e255fd98d215b4b0f546189c6518290dc0ef01d65f0c12c5045abfa3ab261ed21b187a41122e3c66f0c2e310a2e1c5c30b8d2cae5a3929d1655614671a83d920456126817984920dd613e18e86870b7530f690d8c3d08e2429ac26c6fb24756036c068aca9c630c747185465a4da5192c25cffb1ca20544758584987aa394a783cef91bda0f547835847a30e225ab14d4af2c521c7a2b0c4750ac1611613c829e8d6b5c6435a5529aa52288ac21d1ed06151ac638687030d6160f638a983cad135a24205584188ae425ac1fc51322d133ae2378ceab07b1c3c325583b834e060ac1cc5670bd960de9b6828ab06b0cfc2015833983a108ac18c70d0e1e166ac17c4df09b2100a657c677195d41168268473208960b6b9b9224ae2b068c0c140ad84e602b22b0c26d0ac15be62309714a94713dca5145e587c21792556c5dd155915be13f856ea8f70beca3d56b3846e5212414c02b1051598e27d96f8abbf1cbcb5954b78166577a99ac72b26690f262e583c89a5f1b2c697520b8242482aa1fc043287d0f2e26b83ed0aca0f2c00c856708954de613c82bf0ace1594a5b8208890302ac240400d866e00329b0c1bf26f14cc6011933083d307640f44ceb8afe33aa3c2c2fd0f0917962d985e48abf11849b04537827e14da218c55f086144a617a912880b7076c02d42bd85c20af2b2ac1ad034a0614bdd532d94762b5a8a4d32d01851d461e78750a07b05dc2004ec9a292421274dd6631f75118e2318ec89ab73a6c6ad96549d3740f482184731d355a26b4484049d9311a476443c980de0f22c15d0011fb611d474658299f3639fc23a8fbcaf575eac20254f3a19a0a8a1f2c3e529e61502836d06d1ca20f54816456f806615ba81dc45b2ebe40eac13d18909d909de4d28a2504ee272a5e2cbc513b960964ee9823934a0a9c4dd49af93320a9c4d74faf87a63ebac10c0ef037534be12682d0985f1b7c7de4c2998520f741ef8c2e985334bc1f08c28a4f349e40af4b6d96da0b845c3581f976a518abc7c5f5093546ae8d0978ea30b14148c2519ba3365d748d58e98b03b17d42438044a8c32fb467d51858e4e4614a30581b8e4e536c2a058179b6e40b41cb9088b00f515c4bd5265a4ca1c7ab3fd47b300d34c6b3f8ad69553605c5544aa79a622a9ac09d81312d151ee178947aa5270bac94947bd85e21ef2c03d80715616066a268ad2878f01b41e3580f8dbe36f28ccc08b01220072566d80f12d128c6566919914615dde0a09776b017602c4bb549792e2525c4bb4a3b85ee28eac0bc2f7145560568918b00b0270b844b358118216043400e580f85ee2512bbbc1af2d4604fcbbb40d58396025406a532ba65602548fd580d85ee28bac05c96b095225cac04c72f0649601e5549199145560162dd955686a30d441ce57afa4da5eba8d6d1ad12f5600e30286072e325062c00d32708924982bffc5690ada1a4c43557fd82d2529abfdc5972ec95fe65658a2f29022b82bfbc62d224e31328d8c3ef23612bae2808aeaafeb1c0c387862cafe715e49d257f186de0dc4b9a5449835e5122083c45b020d5fbe165923eafdb49f426357eb835601c48664a4d85f60bd452657e9a4da33d2bf3d59b07055f962248896afc70bd4a8f57e18da2517abefc20d1f155f762c097d0afb7142453a519d8e4e4672becc0952ec747ecbb157d79a5a3f62bb7c25b18d9455e8fd914122ae5dbabeac78d022153fea7f94fca2b3456497297d3802a0e0abe8cc430ccd5f3eb8f84c6af9b0dbc26357cb898e0e8a3dbc5790f6e0d1abe4c68d0b355f1e2b897538d1a5d4aa99d5331f6d5f1628f9558af870c6c0dd57c1aa3e083ca1757bf8e161c7431657bd8b221e2c9e457b7af6e3b829efc70527bd5eee185830f048a0b5a89dc3f122755ee617a91e0af6f00949d257b58f1a51dabd9d5b9027e2d62bd8c2610cd55ebe94d830a9bef37dc1078e0aaf5b158c2b58666af570f3426e840aae2b008cb8a57a980ca0fd426e83c6af4f034ca53801b287d5e96a9c84c89e5f17241024a5d85fe0bd41748a5c9bf33cbc109820f1bf135ae6b582111a7d3cbe71182111e5d5e8e7d28e0d04223c8abd0cf251c2608447dd579f8b921c7a594cb3516ca2ca2a87c01b2a1e06eabced5bf2b0e2ff279dcfe31b2a0e5c8094f299e76084c1068f289e773e541088f209a87350c79d82111b595e6e13c9260af333e5470583e11f092d6e6a18dad04263622525c2ff14952b0656082e916b52e76022926c96b30bd41748b5896cf27c44d782ab13a12c2e2de85f28d8f2e6c5858b9d16ea1b1c5b3425184a20c2213bc2771375542e4ff950b13a55e5ebcb826704e639dabcbceb72f2b09947bf57938b7e43caaa9c0352aa5529618594a5061d367e2398d9e92ff25f44bf8992af23124438f578f8b9a15c2bc6c06b04115e2e4de8a2704ee2732bc4c2d70d961b3abc3c89720493b266ad8ec8af0b177467246b58e2a1c1c35a57838d224c4ab32d66522115d5e18d871f10d65d5abbcc70d2ef10b161628ce6af033e6c34d9032aeff55c4358577d8b7e01c28e3ce7f1f66384c7d681071f6d10e673f8fb31f7a3e6c87d91c708712e4e4dc8b92aef71604804497f855225fabb6c5c92ed95de62e69736896b289c4f784b5144549863689260aeef16ec369572f82ea) (ReplayFast.packedGroup 6 0x174c5768b7d110a44cc60496291a633c84034976096fb2deca8581e1054209248d04b1ba7da0b541e281ab22660a94a854aed8c5a18142028a7f00da5eaa53fc39d2f7e08dc790801b2e3e45240dd4601880a4ef4bd582d48ba718b499783850c3254dc6fb85e5046e1864c0c967f28f628c469881e108161c8c8d084ef1a5e1802278c22f046a0e749ef8abd2c4e44cc20284f10ba629fc53ed50b16f632a415082a503be09fc53e4a7fac4e101489983850c3262c4c5b90b52a7629fc540c0332b7929fe30c98b1185e58e22e9c22f2fea5efc31685970c0a61cca4e8011002a0064035985f19c20b4ca9c85d289e30e741d194c5157a08bcb138405226608d41ce93df070a06a4278950b16f654e4654960716360e0a278c22f2c4e1864c5898b70a4a47b453f8a8109e22bb253fcb7d14fe3eda7eed74308153a2ebe781ba957b08dc0178abd23a208d4a6c822f2f7e5fd41ce8e8b1f62006c62281bb1a12026c20c84009f635f3c1d14fafa6a20c146514ecf805e4744a4d94a49d1708dca6c802f23a20e7400d81812e7a5734c0580192e3e5eec0954e0d978a14145894b15ad324c5ca474b13a6f62f140e38b0921a214f2584c1c724964c5c58493ab16292af655e823507462c4c263802f046e026c03297f5013a5d3497b839d2f7e01cc0d495392e3e0da4af7950b26f62f1462281c702ee402c5ae9317219e1c9ca6f4b1387462af458984c696bb0ba417a8b5c9b2b404c7f18d951f923bd26c3cfdd1d16361c774833901be4cc2589c39d06be5fd4bdf83a3005e08d41178073035208dca9c971f06e2121c1b4899526f62f14c4c980b24da071c0478d09003a05dc07a840118ba40fc1d297f71d321c842a188331072201c867841124962c4a418cffd1b163f6c4188eec957b61bcbe548f59f6238341ee8fae915f006c00e48ad9e4e3c8c6a88ece8c034a7429f8a2d11ea22b455e88af0c0158e67ea8fa51dce35466a89638b0df08d4117986e9f633e947e883d11f6161be1c282370c320e8cbdf97f5073a5c7c1b8848706d2602cc37974d31664bdcc5898b7958225b2c58cf931afa3e1476f98af804a58e2c37c237005e5efcc05926d08fa0f3c8a4808f003a27a407a903f0871602e0eb98ae9e4318b41ce801b2c6917966be8f851f2a382c2f28f20ad1f5cec73d55f9aeae1c3497b54bb837e234a96ec1c7038622e2254ce3b12be235c2548a24a30b254c46489fb2d1e27ca88cc5e30d86461287ecfbb1f16084c70949b7abf23f12254d2dd141106a625082353162446498086b727d243f4342980b095226dc14381a905ea52ea254c9d113ba12a44ec49b7935e608cc3784a9054e26dac5ace1f1c56379c4318d3eb16754dc74d802f2b5562c688c953d094262c49f48685035162c688c9300b15f3114ae6511989420e8a7e3c2f505d227027c4cf89005e5e627c4cf892b565e627ccd1190b4d38367d083d71f310f8e7d28fa107c638327dfcfc71f7d62b65da8444835306a44f358abaab64cdac54c9a90962269274dce9b1f3529f60d193c4926324c4041808111c924c653e807d1261629e2e486d2a40f1cf490358a582fa0272c51c3ff013962861b88044b11b191c3694201840208a2a30d461037551e6c468e7d08da3e9a72dd7370549314ea9c837b18a616641524d499a92396c71c8def1f9315e44184d33a7a2349c3c980811a6520c666588309f3f1854c4e4ee38d0a0e0270ac2a1092a0a7a6c0cd811f923e7c1cb94791dc63f2470a963b1f3d627e1088f42b13b0304114589baa7206cc8a5868f0549626601692a90216023c00e586783fe619ac4bc49b1415625638f85970d2556ce00795b2b1270e7c3795891929a33644a3588fae6e0a826a8c02500563542c46c46908d63a2288fc5dd13f93ca688f936c9bef3ca46fb8e1aa55351dc3cb80e501c6529c954588b8bba27bac44c1ad0451621e075825eb10b053400d588380c6027ac40d7f1232161fe13c82a0aa9b1194aa641038eee040a050d1210142303ac3ec5dd0e4a4be2c3dc7d910c25b62ba0d7411c391e560688794b0f3164436a51c9981e02ac8e45877ae3656dac3ad83926dd61ce11385c4ac0358043105871983a5bb2c37c4a913415aa617d96a918255b662ee8620ad531becb6c565785f61774b6c91610c4154ce2ff950281df03bc16a528f81d609720e8c1d12c0a02720e8c1d10e760cc2858d5331f35401e60e841c9fbf0b4416981fd251d2c961708b249e7b016479e4e9da1623a7423396569d3b42c4b548e9c9ab7401c7ef446388c6356ac36cec32e31136e205840509b64beac1cc56d30716166c2c838085cb0b945b0586ba7da147ac28c2e9233952be3169127295d2a0627882f3150141b68368e499c926142c34ce5f0451619e8d786eeb0cb14642634b8b96a62e3c5c5811f16c1618e568888715ed290e2ff85fd1485618607e8952b0bf58d4316585daeee060ac2dd58915a20bdc5195859a2d2165aa63c615298d0f6e1ed83569c930f7c724585781060862c2ac62b0bd25f42c29c36b076a15c2c10c5e70da6347ab8ac1ab2e295f0e0bc816d037509560a284ec8287050c12a57798b9a5c62b0fc17502d206ea618c7152ef1185e12e8617186103ae0759820abff5c6c8cdc6070b3540ee38c870b0d713a668cd8e9908e640eaa94c7392bfd)) (q (ReplayFast.packedGroup 6 0x104411a85850352179c6a495392e6e60b426582a129720a046aa4d4996ce1334a5c46f58776133437a4b0980fa252a37ac6f5161210441dd81a9046a2d9ca9c84cb1a923b244f14d4987761044584823516ce54e4265896b045e06a41e78d49080a589cc4f9084970757bca9c84cb29712c261dd84cd1ad21bd60d494b8882b0d7c629937b178a2c243b590cf100e20e498c931528761bd495f8415170535a620883bb035208d45b39539099600bc9ef82a1244a40fc0328d55299e278a6aac08f22fe2c4ebf289e6957b2af47c2820f1e452af655e820f162635f2675c17718892c4e1cb8f92957b3c9c1cb8d6894fb5fd461a91271aa928c6a91891288230eec0d48ff2877706a420883a3073a29f41dd8235157a16141e7862b0c5208dc9c885f30b7a16fc83684ef045e29a4af7937b146202041b48c1f31292bb66a892871fb52af61e78629046e01cc017822f01360054acd83cf27260e0ca9c8e0c87770eec53e83a3046a29a44ca43bb882229f42c283bb04f22af411a81df045e0a1414382d9073a0e8c315862903522bb4182923f16262e4e150829f2e6e06cc2df97ea9627173c11b950b26f62f142f381c7172606bc0d3818509de145c5894b93846e0e8c2638bc526f6071c1ce83a306de121c93286bd0d9a46742778e992a0213cc5c24aed8b0a09e40ef828517264a04a8593dd15da2c2c2df829f2caa5faa5c9c30b063618ac31485e71b292c4e5b2919d0d822e4a54ec1b32fd50eee11a8a7d07462a741dd81df046a08bc2088585157a098453e839d074618ac3148385035208dc6c984c72a720dc41b4836f24da5c6c3178b13282a60ecbe84b13abde20c4589820d1ada3d1c79c8fc91da92c4e5898e531cae33ac71a48319ffa3f6c2bc88309aa362d47128e1e877708d453e8411073a08dc1dd92812a16091c684918512d934261b683c32a410eee0ef8235045e10442c28abd14fa0e741d1862b0c52179c6c98d092bde0c74b039737054a38c4c1682a103665fac1dd988c9a13342418d8a5d197134262c283a3098e0e741b78d511a125c6a6c9c58526c63a2a55ec3a3098e08dc2088abd14fa0e741d1862b0c5254e4b8f837106de121c2468585005e09e41429757046a474407a830b2e46542a55eca7d08220e8c3158629046a2af42634d3181360054bf34d159f922fba3dbcd150f6e00ac34d8e928693364c77983491fc12af611b8585073a0e8c1c286192a725c7c1b7848d2a1657bcbab8d313016297462a8ccd198662bc5f74a7d88220e741d18abd0b0a3cd40f2801114fa0f3ca7794c527b53cd62088abd14fa0f3ca7785bf250129f655e8a7c9e5b18acbb6859722b13b969409391272662dc2dd96072e5535463cb8d509d17179c3158629046e081410391b52c0e360c035972d2fda55fa6cac4c71b070dbcbac92649aa3179c1ce836906de4994be286c92e3534263238c4305152af6208839d0c5208dc55e8d09079e0274017809b2726005402f959b07065c7c64f961e9a1308dc11a8abd29b210441ce862b0c520e1430c822f25d216149ad802f050a360c1858d511a122c2c04d8d1f2b3650fc6224d5198aa33346a88caa9a13023c11b802f23a24d6c1428279073a006c7d895211a1203d41b58bb52e35360e01791d104f20c6c18282d730165734386971f05425cb255ec4110c5618a455e83cf046e00bc04d959b002a4d6c1ce83a327264a041c1848d193e16ea55ec235082218ac31483850c322af411798b125d2161469898b7272657e2698d35b073a0e8c04783ff1a62042c26383712a4134c669881af034e061a698c585073a0e8c69897d1051534c632397cd2e352af61ce8385046e186404e85e731624d6c27893ea8ba73e847e78d83315e3b92278c1df2cf6573400c920306363384b03980b06de04aa208cabd082222146988235082213c40d483a327be0e7411785d32bde61fcc0345d3846e53142e94d3188222af4a9b43e387c634c41ef83e11fa134c670d83dd1c2d0f161e793df110a44cc89383c52c5213746984d6b850a46f2576c30b0a462b3ebcd830e882308d42788abd07465fd49ef839d1b2a2b3c6b5840b045e10441b6836930ca3b42208c405074a0e8c11b840b2e7e13bc1ce835f27be5fd4bdf81a915da1c84745841129493b461859775061d3a2ebf6971f06e24524be14d95a7be08d42788abd159e35ac202822f2c4d35ae5bd987f2a152b3e55e8a7d870a1864489cfb91f363b84b1d8e128ba713bc2e9483d9b2a62d46b5821100423cd47688f2d199620f22f2c2f5122517862cd97568ba729a451844f1957a06a411b83a327be0e7411a822f09e2174c2f094c50bca29f444284ef14d257bc518d37b01022c4a2f2d5371bee25b22f0c5d3073a0e8c1c281a9046e0f3c20584c709de54e41b485e52bde178458982131e9117866ca85e110611796bfa92f70c3237dcc0985e48ba70e741d194c50ba5202614580eb2a41174e1d18385035218642e98721101228c454e852511092a76a858a69aa72131a518d5371bee17945189818901308dc0eb839d06be4f7cbdf83a3070a06a4205840509de0e944048411003645247454411a65e04b40d582a52bde4dec5e2853f106620d4403913d082255f453448098c3237dc2f29819253a28b456788091539174e11b81d727be5efc0d4862d0c0a) (q (ReplayFast.packedGroup 6 0x3ad2491c4b313fd0c9e0e283268c13073c1ddc4c921c106a62448d0281db03b40d4892307761cdcb5096bf0d0e54e409281210d721acc3049424924706a407683bb0e6e08d411789230c524d4c2c281e50022004c972930518da34b4adf486baa02608a1f1c017018603aa0d4c3bb03521a1c39b96a10d6603b443541a981da248c2c281e50026003c11a93fb26b618a41f183bb0e6e06a467595870d664d94adf8fd90d06179c2df8abd2e2223d255ec39d2ed60e0c55e95d90a3641b2675c3bb0d2a18648608c851a59248e1f180ed077608d44914c85835e069c18d85ab0306292e5258aa6935f1a0c77149238e6e18b489397bf283216240f2800f208229f447ac9af13a10f8e07683bb11ea0f8a304c2c317f6182482084c491eb1a1cb5087370d6621ae31f957a87c703b41dd873707c621ac31493530b0a07941178235061e0c240088013027e4b9498296312fad21ae11b886b079e62ca435c3e301da08bc11a81a90c3208dc1dd87370d2a248c47a8c851b0221ac9ef86b2990b558c017958714cd23d61dd81a90c3232146c088f510d70c3c184813f0e6e1624356944110d6004410391790cdd32168b895630ac6159ca0c987698531cdc356980491eb5064adb43e398520f3c07683e30b0a4d6cb2043e398520f3c07683bb0e6e08dc7c48235045e23d470883e32c4e37dc55392710a3523d61e7809d276600bca10809b2b0e4d9400a8065025633ac47a4c298c3203b4614935b146130a630c80ed077630a4a0c9421146130a6adb83ba9247248c66640ed87761cdc07696a10d0e0a0435940ed81da34541dd93650e321a546668dc91c1a198c332903b0e260c6c0d381af0632600c30c81df050e0a0414485ab18524a042df98130e6e08dc52e985d030e4ecc28d945f27aa5bcc2438c3516b130a611b8c85013a14946144c858e26069c0d78237030e060c28d936701364ecc032945f23564f542438ec28b5731545f793831986321401d85ab0b220a3c90c4e0d86360c64c5b828716b937261998c5503b208dc30c8beb1956248c01d80250b2215e41cb901b274a212c1408289190630e406e874500aa01e4608802f013534561dd869501da33341e793650cc65efcb8d8d0b17ea163436a4b5d999a315466193831a29248e62a8beb30f232aa076c1a901da0b6411a892316a725dca808968924708dc07683bb0e6e2d7411a82872b0e077c35986830d023834b8d8a6703c23f642df85cf04f20b64c0181a9157a41b47838e490a4a0c1471c8dc91246389c5a94e39aa0244644e04e2781020a3c7024dc99cde1ca46e491e10d86020448c4e259cc22e0e7328df32c6638225bcc36b06ea13125aec0ed077608dc39b86191c1a0a1cac386b30d021a0cb8d81df2502299c5ae4b61b00618b2533c09d01360054b97491f94ce247a076c3bb046e600c39b81a9046a03b4ac386b32b7e1a043418e0d2e3613c40f092810b8216fc5b04b6da1e6401c05f838096c31cdc35986830d0256fcac39803157a41b4292851b27b257e4c13983727a92d762df94ef14612af64fd89d32a020bd44b64a338b1e3fb2363d3cf1fae1b847e844f1813a4eccba692f719a200bc145809b02de2e0a076ce0d0776198c11a8737035203b4278980527261ab419f94b9074625ac4f18abd1c4d13c607681a907761cdcc0182350cc6383433283cf0bce5c6cab88ec30b2e1af451984f116ba1b1ca8f4b5d92d62de417a883089e313c4562d51f106128ce1c283bb0cc6600c39b81a9106213c4363ce2513b913c614485cf0c9a2d8471c84ef0a021424b4f958914650de639495e281db38341dd8665046a08dc39b81a925aa03b4c0285f3013a4ecc38686850d5a17049cf94b907464bdc9ea822f12d6146c3638b59201503b61dd8737300608d43318e0d0cca179cb8d94ad2ae23b0c07684c5091e121c1ff92d5046e08bc974828130160de4bbb84e7304103b673e83bb2de608dcc018e0d0cc65c6c76187370b2e1af42c686650bce55c41ff83cf035208d434a80ed045e4ba414084f116da2b14844902d0daa36da076d71b06e60dac1ff85e725aa01cc2e7864d046e1c9c11781df25d20a042789821028a139c9cf801901da030c0dd81bd3036150c2808839119a433cb4c931701522d745504e7d870a0f3c4184b61837a6174a5f44f1900213c2562c50109ee2d8417a82e1289a20045624b6195a62e3c17493ed16c138e639394db0a79389617a89769c1b0eec6cad8032b6d2af617a89d086f35d5c16783792ee522b655e8d932c72083c4564d939f263e146be8397316135a639b8f2f0b925d5c1668207236a3b0c00a80192c5606ea517ca2f05d62afa55ecabd24fd35567ed8ff107a63ffa6a4d53909892e0eb968c4496272744a5989f08f1725944bd82a912c51bd61478964882b5cec73e97391d1110469b3979f18050eee0d483bb082208d420a8b8312d5105611a86f50b0a18ac20883bb035208dc20a878b16260c74a9c84cb2972278c46380811c7241acb9085bf2e6d2c4e9bd8b672a160204a0d478b8776104437a82350b0a06a42f38d492a725cdc26582a129724bbca9d8b12882b0eec20886f5046a08bc31481a9046e1864039802f1aaa026cacd841516ce0a34a9c8c530996414c841902b1e16163ca7585790f15105620a8c349aab00bc37a935b0776) (ReplayFast.packedGroup 6 0x18a4076823505c21cf4a9c95ef16ce16eca8f95f91f8d0eee1a482df0c52161411780ed046a173c170873d046e49f42f383bb132a4decaf78b67129616ec1438279186a01f417f93f90616086c18d87a70f06170c79692610c0e13bc26485488b8757bc4a582ff26f601f410d87a70f060c6c93286d10c0e13bc2a484870f6d0eeea9c9737054a068c1dd45bbabde2d9c4a582ff2a3d0d2616f86290b0a03b411a82e1046e0e8c25d839d069216ec0e78c61252e4e4c9c885f3271e11142df88ad063a24c42e193f902da006c1c190f303660a7c13c980716f6535404085e51baa356472c8e3d1c6e3904418c69b0aee5be22f2ca1313ae0ab44cf45c3846e0b7c31480ed074612ec1ce83490b764e4c49885850be616fc6309391088a08bc8ac938f046a1cf4afc85c310622bb4c0980810bc920c611b80ed0e7a08d416f8629074612ec1ce83490b764e4c2c285f3115a0c7449885bf039e28848798383001e07941c28ee51061170e4dc85c2944306b40d9818325de0a7a4dccfc7302524c60178d30915b0b7c2c2834901da17cc2df85bd27220e8c9c79393073a12ec1c28629046a0b8439e82372a1662541e481b918aa07d487988ad185a30ccb198c0c8b770d2416f839d01da0e8c25d8585045e08d42dd8b0b12620c74796830f1da209e4021829e9263161439e85f32ffe0c2a2ddc0ed0e7a0b8416f8235074612ec1ce83490b7618a42c2822f046e4e4c2f991590b7a18049f682d5107b148ca6946018b0a0c74be8809d0c0224c441e8b7b0102535241ec1df048e044441e4931917625b403f8944907b2974c1589308c03161418e97d1107a4fecc0381e50c02004cbb5483d863a091cbb593eb1aa116ee11b809d2a16252c1e485ba8b8730542e145bbabde26549c9939125020bfc3498c150b750d2616f839d01da0e8c25d86290b0a08bc11a85cf05c21cf411b927d0bce0d2416c830f06164fe413c828706363cb493098ad311e1ede9bd95ef129601f410d87a70f4a1e0c3ec860709de3a64abb8ad88c0f06fc0ae8133137228821a4c2df0bce03b493e83cf074612ec1c286290b0a08bc11a82e10e7a08dc1a4831d1c625cdcc2a82a1054a32a4224917f2fde06ac0d181b30a9e0ffc1f980711012601ca6a860100fa293441846019aa22934ac482f3184a37521a4d27d079e0e741d184bb070a18a439e8237218e4decaf7894b00fa0bfc5ae98550c020d2470f8de71c563f2469f434996ba08dc30c95cd2552480c02a80192b365dac1c18e991b0e16343db83488c030f3c5ae83ff0a26170ec568d5085bf03b439e82df0b86181c25e86008c0f1cf4b2f862c8c0b2fa445f4601870a5fd489397bf17fa30d22e1c2df05c203b411a873d0c5a4f7cc0194192d8223d4abd863f2d410c8eaa196be85bf0c8c16f43c9a6f60204af743c5a9420f146a583931a810f161ca83991c790c8e07683230b860e1411a82e10e7a18b49ef97bf14fa2df400a94af22650b7e1e480ed046a0c8c170873d046e5fd4316912727be5efc5be8751110a44cca5790570022005400c8c9109ae04447688b1b078a2d9c5898b9b05be23841508281112e62d21e2c8852f7e1cf41d1854707890f2611780ed046a0c8c170873d079e49f420297f50c5a449c9ef840b07921814b44801500da1e5c76886010c0e2d9c4b58b1317360b7c150883d05024a52303c73d224e0e8c2a38a7e8b870e1439e8405224e4f7cbdf8a7d0b860054b44432386460e14076873d046e5efc53e800f002a573493e809a86470b84076873d046e18b489393df0c0e0c8c1e788ad046a0274a688b9b300650843594b9b899254e45b348ad81da08dc1d184bb073a4ec41c1432381da1cf4316860727be449c19189e301da1cf4316912727be181c19182352fea01cc11b927d2b9a019420085132ff23b3cadc883086470b8407682370746130425d839d0706003c00a9225046a542c93e95cc85c3548c19183cf115a0b84a7785bf16eb16142f942e1915a0c8c1e780ed0e7a08dc04e929729a24e4c306816b0f363e2c5ba935b2e9a5bc45ac8acb05c22afa5bad39309760e742c2802f0be6026c518c3c32fa50c8e191861914610c8e45680ed0e7a08dc30c95230646027494b93930c1a62c43cd98b70b0a5d3431495f88647548c45680ed0e7a186493e85e90bce0ffc2a4876f06463f64260896b2b72364c2e9c287061d0c8e076873d115a0ffc2a4854f034e06840de86192a46174c3b7823724fa573400c8b7506452e66adc980c864718a49ad83ff00e6173c954985512d656e486a832316ed2dd631483f707fe49f403985cf0e7a12ec95498552ed6366c2738ad912e20c8eac4821b23be0c8a56cca6b09fa2e12489c8e509fa24da456d523122654dc45680ed0e7a18b4a0c98032841244e45680ed0e7a186431694193006508448948adaa4622b456c8b7491c32384a1c4b75846e1864c598a3095b303b411a88ad046e027401781cf013601840328d031d361cf45ba8ad9173e324494b8b99173613bc32b86c105ea35ea681c73d074612ecbdf8f20915b340c1e78619046a28c4076873d0c5a1814a9197bf2fea481c93e83cf046e186403985212b9a0194200851325525fe476788ac9a0703b439e862d0c0a449c93e823707460e7425d9635002a480cb444ceb8892366a55ed07d08be)))) (q (q (ReplayFast.packedGroup 6 0xbb473d82f905de25a2176c8d9184e0bb4b478a8e984f309c53792151d112cae27784c7094254e44ca94cb30522caa7f0c5851f9f5844a4282289cf739ec7c881531c153f26071849e9f4f42dc7d34a2d8a32062a46cca2d146e28e489288d89f6325a489189769f330b2c38f43db87b63e7a7c9c31f04713e261ce8f779d3a08e27a0c5ff25ba540a79ac02d27660452796d8a9133d3c9ea498fbc973b42e485f8b9d03113c8e34d8e909e432a7415248ad915a3ef2783c0df01ba3dda576c70515d93bce4d48ee5a9c65394771c69d0d3e4242767c12529993b36b9b8571183a0dac2cd4ec98b060e8a760d75905a93af6bc0902e9a8335046a3845d1a9d3a9e54e829e9d3f1304b3049378df60422268cffb20023fc47fb845909a224da74ed14b04512c76bc7953f093523860d288e082af42047278ff91c6e055c58e4b8b8ad65124c0f461197162e1a20fd0f3083e18441c046498c9203cc7494e599cb211cc22c8eac971f2e3c5474e95a11a1a648444e93817630748794e8ba43a061222ac45508da40126c0cd812d9539f672c907908c23ac272cceb720fe116c8464e499d82427c23090949c7350040a08274902f140440b493dabee24f271bd081210e116483b4e2b89161224a304e2780b207a2708c0bb08452e7e5cf89a884af0c6c12b4e0d828a24c21dbc01d01760eda6eac1cf030535a66d38d692a09374e0d290e09b930e246b84daf9d2e3acc1cb8d569b27129c4674d878082030a6c0c15502ae37626b4ce6f29f5356e08685f515993546ab98b848207040c0274d318df64732691c1cd278934561348e8d200209b47b1493d927a24e25ecc50109ee2f62681c1c30a8524f627b893c99a33a9c2868e9495fb2bf429d4c85821a5fa2352c72d0d4913665da84d897971ce4bbf4bb9959a56ca13ad189280215ac21d426b890e1122134c2691cee09d47bf426984d209ac75b4b85835a06940c14937977224dc5c2888117950a8e57d8115219a039c1514c61a97231841c983991b31318681783951b712f5e178965a971f142427e8bd7171e2efc440893c989f105c1ce4c339486540a05dc0bb2dfd30b68489033072e36f2614c1c72d193096383859a982b3a746ad4c0d8cf2348a603d4010c952b360b98167037513668c884d92f222b325fec0710be92fa6817907b08ba424219cc333067240a25cfc4a713412a3e5478a6b11ca22045414b9b890e62b25a2c4c1097a0df2566cbb5231111465668450964b13cc5a24acdad9a2c942378acc964b5b34c20904285cb2c9417882e490cf219ca864b2d89e62e9258dc70516352c965928b2c8c8b4fb4a6b864488a35a1481b904908a24262322c2d1059e19149d44b7d8282139a5b6cd2f059e397cc444b5d8496456a58dc70d0e2a4992433c8670c412c2e88a94ea95db1c3438a871924c92b6690d825a910f14044434acd88b240d253fd1d726d929f61398a20949b3b3481c8ebd08ba3a7a510cdaf20ce40841c8904c80d701ac97642cb8b920b2c6038cd092631b342764927804a00ec86948af811e22ba48fcdd51cb2427472048e1835a06e4bfd48b3807616447cc48ad9f3611747d9483da94655e23dbd859002a005cc42460991664f22301c2ff1499180634e869f1cc517ce0e392da8ba702ac30145ab850a0c3a278cc81189e15c21e4cf391e823d2a1d3c067208d0d2685982e18026457a16fd1b3058905b61088df481db03b439e83490b760f241dd82df05c208dc9c9939109e20b6431485ab039e324494b816d046a174c9b286b32eca1a1c61a88f512d64a040f085bf16da278c4f289d1118e0e9c4f545d3a7220a1c9b745ab85be0f2407684f10e7a08d4185830f250209e42e0963124c220f2278c2df0b0a03b439e83490b7608dc17082df07760f243cd93910c52174c648844529a24e4c2f985bd0b8216fcc2792f716da0dec61a88f512d62d642d5936509e22bb44f145ab8d2a186414085ab1851174e2c2809d27224e4c2f985bf16da0dec61a896b2b72388c47089268b771a149ca43c981da0d2416f873d24fa17a42f395711fb20f242e9834905be17a4076873d0bce3f642dd831d2d425afc31f81a32e3646849b7854f1d86165cb03983e8b7703b416f83490bd2179cab8873d1fb20f24a5684bd24fa0eec34a82e10c32505431485bb0c0219bc696863f1909180616f834901da0eec93e85e90bce08dca5684bd2ae21cf47ec83c90c5216eca0a822f0c9a173cb6482810c0218242a78403037a06840d396271a3e0b3c35e93eb2a3e25ac48f87290dce48dcaba4609877649f411785e90bce55c41e784ef0a8e182456686292b722974106831b285e35a468f46098b9e08dca8f8b5d12d6347c48f86bd185648ea300d27d045e1cf4304854f080606840d396271a3e0b3c8b4982f27d61802304c51305ba1804303cacd05fe0bd44a746019ba662d22ddc23726b6573490196c92b36487a1e4c3190f361dbc68f8d2d0a2618ec1809820877713041d1434985be0b84076873d046e08d42c28349077617cc2dd85bd0b821804a68929709921834a9c83c88c030274768830f0792170e09298448793542c5b383c9283516ee1dd834905be18a42c280ed046a0b8439e823727264e442f985bf0b762db41bd8c3516262d9cb0386090c0116ee16f8585077617cc2e093930692) (q (ReplayFast.packedGroup 6 0x3fec6d3d08d0dbe422a1a3c579068d35a61b490069a4706f40c2932e9913071c4624c3385ea48ea414ceb11ef240b4414908c952f007454b809884af095c9824c2b8a364f649eb848728bd309e1709476984b1b0cc284bfd8d1e32225e9cc2b129d26ce4d989d4977b116c7ce4b8f8e0a3092473c4f711cd2e2639186e496ff49b4bad4a598a0a143c52c43e5838e0f925b8c71f0b361b325b7c115268e3f225a4d00d200611847474b2b845251b43184b25831642e40859464828f051c28084f716912a8602b80591e7d2a5e93680f483631c940d844d19dc65382254c4d109de12a2543c0bf25192986181925c8b771ce42dd4a458e5255d2100c0b90401118e23196769487003cc0e493f8a565a02240c5fd090124f69b2979c8b8b5ca42e2491d89fa4aba48cd5ed2de11ed617892668677160419d46498e325e9a312c14b2fc113461a1975c89530d0cbaf42f39ffa055e7b18eed2c6640020a3cb25168d03cec398f9881cb24fcac585f107de0d4c1fe893d0b0a13440a380f30aa208aca2382f304fe044465f96ab01ca139c0ab8a0b0d561894521891d2a9a3b944f4415789a20bcc49e85f1127e0d4c08880e507de32fc27380f3028e15441fe815685e713440798585288e051c2f8893f0aa20e84ac5826107de0d4c1fe893d05160bcc50586ab2fe21894a6b8a43123a55348e342f3927e562c26880f30b0a051c2f8855107de0d4c1fe893d290a47741798ee509510bce14592b10c92055a079c4d1028e03cc2a581a51fd903ce2f8893f07de08e41ab8353127a13440a385cf01e6044465f80e509ce1ed4521891881e717c449f83ef04720d5c1fe893d09a2173c0798a0b0d56541448c953912960bccb6540f3927e562c145893d0be20fbc11c814707421614268948506a60ff4a8b96111eee18c4bf880f302ad290e254869f0d3a25648534a29841a4d6249ec58509a2051c2f885cf2a8e24f40ef8a292ace0734382813b307217b42df8c81089624fc1fe8e93217e126c50587b59dca38dc3da4a29828e17c451483fd074528a62689034927f051c1d1493d89a24d6c9fd818a9233369c6b485fd140228242588a04920b1854475c3c9076d23a671c8567231123665bf8b892d1a2e1a2e9d7371e4113460a385f107f20e8a176c2ff129509261249737054a397caa14147828e12ec2f882ed0b9e1e6c2c2961103be52142f682392a2e60e47f686311f123e7c2df81ad034a02f41fc97352de204ec22293eb09a10f261b68e10828f16142f685bf3072545cb0888e90ba6298446c83c905da12842f885cf0456077c254872311d60ff41cd84c728462d740a3890505de01f465f9463127a3fec1068f44920b291496e8aa11066450c6198a87148e5464531414786325bc4b5581a1035a051c8bf8045101123ae0ef839d0806480c170967b07065bc4a9c94772a5523a62e784a114c20f2446c822b1451238e2848af68ba717c41ff83f914c223641e485cf2c221284115839d145212a4a1185d300fa61ac47189051232336449f48e3a526230a2e9c35f09de1284471986b148a4b744748a870ba6291a474ca432889238e47488eb1656238a514cb71145129862f883c914c216141fb95cd290a58fa530c5850be22984a428b6f08060e6c20e4a6191b217c41f98625098d291654b8a4519b22982550d2dd0a8528e6a99968d154128a651b8a391e8228a25b8c8bb12de25e4613897696bb06ac0d98bfc91b30f240eb88d916ba5734263848f1f2631125aec5f111b20ff41ce48d987920bb42f88385098e077c5ae83f907360fbc46c8cbf098e0a2ca6b91ed2a724db246cd5d5261a11f40ef85850b9e08e410e8b7104fe044407291dd09ce0b4c46c902096e30bbc4a5902096bb16142f88b5d27e12dbe2df85ec96bb17c417683c907e6077c2c284c7073a0dc41b78487162f383428f424d849a2d7252eca7f0b8251ba46cd5ef12962f1446c8a5d0a062e3a4bec3b707052366af7894b26f62f14a2a82ff0cf90f2617685f1098e25f40e683c907fe0ff4047813b11b254823dacbd112762f4c6148bbc879316144be81cd05da17c40ef85ed0b7e0f2485c90bf08063fcc1cd8044879316144be82ed0bda16fc26385f103be4774b0895610456098425083f9073a0dc42438d2304fe0f243da491d9c3a3e5c1068f2a87932474a1183c92fbe3c921e4d02517d20f2434d820d200124764f483c9132607bc5b98b7124ae24724f4cb1716de33645e947b592f627a47928fad1f163ecc3da8f5893d340945f483c90d3641fc7bf90730f6a40024bec2ed0be2404c263900b2aba023c2fa83fd047227a44be81a51fc127a618f957313d140d685c8feca0433ea43f98ee0a02717c41ff900b85da402c11c95731fd9402e5c28fed9fc208e2176c2ed0f36562c7f64ff3a4da06227f6c2ed09761614a4296112a2e3e22176d3fb05d93a26aa182a4945728ac2848ab09cf700448804d81b0e61c7a613c1bf2d192cae96e968c85db562c17640ef84b603bc12c497d8316025c0c3926d11b30dc41ce42f98b0a50a2177cd8130950bb617c82ed094208ac17746258c4e0da40d2841d0e0e0cc2177c2ef12c50be62c281e50026131ca9c983904b63452177c9a7117e269492b897c85db12842638b2b047254e4312899505da10544cf42ed932a173c2c291710316) (ReplayFast.packedGroup 6 0x38c13f8285282a00b41a4809b02de06d4ab981bb0bea182c169810b003a006c0be826110c6506411481e1230255b413a871b0d8e1d9ca2990791ef21ecc82a4b6f96de3e9c7e94b6f96de3f0422e8fa096df42dc22c8f9c8e375c9c7c5871b1efe2c868028ef70f663fba431c0e3036a058c0b7802d069208bc13f8285282a026cab981bb0bea182c16990cd02fa1324263838501ca1e6c36395ef1f8e0bca38dcf631ffa58cc776460b8e0656fc24cd201098d0d26071957300c60d2438782288693018c07195730452018c00a816f036a058c0719573037609fca0a87150e0e182cab382a1190a0784245864b223d038e92c856501c6526c0b781b50e3646d43c640e381c60d240bd8499045605bc3cd960517b61c140da802d15f61aa49c384c7099a030c1b48b6e89335054ac5935b069203b411c817d02f605bc0b181b5005a126400b801b017a18c49849419132a1b1a24cc02d268e5054ac5935b24b20d2407682390932026c7cf817d02f6159400e94a9259a1b1c4ca95bf10c52996ac095451f2d12660b781b5005a017c35440e3a82a0d240be80e32b1600b435b8fb5268e11442f2410f8d6e42147728b2081c700b408784a1282a05f479a86b718b6023cac5802d0932128486685f501c6402cc494499811e4d6c0be84a124b21594ac5802d268e282c98084991d460da4386886398ba1e661e6840089eb141427a41b58f32505468c88631a0a06d4666845d19b633da431cd0510c606d4666817d24a6505418d831926ca4d2c062925d17fe2fbc5328bea90c706d4666941518aa34dc4318c048f330a143cc4d05836a33349299415269603146828d1908de2fd492ecc55007658346854ca582fa0feca4f41b5a4a61c2c65293670b164d2cb0d91f3282a1c4c38e8719005a4dcc93d91c3215e173404a8cbf036a192c1cd9770a4a75efc5e4d37301d91e6618c8bc88d8f1b1c7cb8f910dba3e52362c799279108fe362823f253d2c865d885dd15cd2a9e5eb8aa705d20bd4590523781da08e290fcea508c2416a90dd27b01d948669318404858b06ac0d782c49afb35f476f51939f163ff434d900084f709ec8c952159f7630bc7c5520789fe51120cdc5ff0bba066a902c27b0541478628594e8a3bf46140fe82450e2a1c3ca4351d78ae2397c10051b3912e2eaa1d3d72d074d46860be92a896370fbc90244979636125a8c9c0e723ee05c48725185803200440fe8630a2f3161c28e50f988ea43e28afc3e12961456e0a88944a21f0fec5ab50a382fa1dba3cac795069141365ab80ec8c1b1834821c3ff250937361fc85f09b8f29bc4a2485587e20462044c05721b21d949e582eb0111169e2ba85a710aa443a6d1d0431b9a368c1c98dc6a087410c1ca83972145410e826839920851eb63d69164986f455461b46278176189a8acce8f0195452650584c71f693a2e74593b304b93a2e745818aa24f1234bfd511fb0d208e27e4cfc903752b9656d8acb11ee22045725119952261f45e650a78602053254cd2b7153133fe8c38450836b1c640da8cff27c2625a7afc1ad027e3d7a211d0a70845445626096c12cf255c2880c60b290943560be97b480a7014cb6e50d389821ada861c6b30c5a1a04341971a9ba71a1cb60442389760da4ab58dd3084542ce2fe970aa14f0da4383871509764c8284fc2a10c7e15c26c0d2d31b0107e62d981f8986f00a461b9252a13b27ec0e489d2a13308dc511478b84c21e2a84ac7290dd50f5e818902307ae40b21eec3dd2d2141fe497807d14f541b6247900a9d270dd424e41038046040a5d0c1ad1d252dde5d48b77174222044954d339dea34cc7f140f381e65932835c04d0f524f1a833c7052cd1415e04a92a8a0a7081c10185c92185413e2ff86a6a0931e5cb265047a01e0e727bbc1cb0312042c0868f76a08335cc7bd83971ed52a2e27d850f151540ee2ff9526a0735a7409f9350a06f018c9484e959d2a420281ac09514dd4086a8b94471d813f961b88fe4a0273964c2d4a6f83965b1a51dca3b05fe29ba807c37f09760e0a806d5170b06511cbc44e7d9b7a42441c8905a9cb3396473e500b808604aa803c48f099114c62989260a007605456b4ff38bc608dc88f4fedaa2e10ea7f2c5f501693f8626394c909993f262458dda859f509c1674d219a424f227c9c59103d53e268c985a898ff08341098c7e9eef4c945664c2b8ad630aa227c44f08ca41fa7b7c6f90d453d7ebc682289e9346ccb258ce69e8b165c1c04d7d807635f27a0ce7f1f36117c7d94a378a0228da166d6a3059a104279fcf911eca3bc48089633201d28de2868a369e5751cc8e28c1c9dff161cae84e839f42501c7414ee99ede413c8258eff2c663e92700cd3b1a7a58cc6a74de99bd258cc7004eab9dd23f947af96331f0934be2c285ee95ff2b745878b6919b22ea2570c27d2f112b7e57f85a11601047e55f8add15722b7c08f8ae096732bb424f4aa99d5634ba52cd47b1551294652c8a5116712aa63018aa8945f28bc17f82e914bd13761399388878f13741e34f2184523e7ca5a4cd5808a5eba036c0f100d9138638687032ef501b603684e119a928ee17a8a3a80a716840294d2f9a5e15c2771c5e330ad39be9878000991339bc6444e93836603d405d45998b320e0a747ce6f1912277271cc6772e6137e66fc8f489c23))) (q (ReplayFast.packedGroup 6 0xf4484545eb87e256aa26ac46f1d6d134e3308f55041a39921b2c2f71291021e27e86c1026607043ed87d50f061f44436815b02ba1354269909520c2037c2ee8086805b00d4016840a86671bc4373431d8b221b1218cc397211d06e61478364836b284c4da82ab13ad069e34d8eb6815b069c93d80ac835f01642d892aa834f069c0dc831d06320ccc9b38c9f2bde2f140d781b4879726cc50441b5834e06d462a8bf51a22342c61f8c71004615d41079369115e5402199c333015a069c38e870b0e321ae49b293730736161c2cd90af26ca1c4c38e93672ef10cce0d3935f015906be0d393730159069e60f9141269645049a6936318e202b42c181a7035e0c7418c8c9f006e0794199937b2bde0204106807d2a1632e44a583f927f20612199c0ad0b061c649f493650736442c33195fe837302b438581a70372324c2a741b98e161c7431681a70e16153c05681b92696443ca89431b9a0a2f4a15cc3ed0795082e33c86a4815b02b468541f58af24b9a056c1f5041633345f582b917be4d4c62a828704f230145f38475015907d607681f5269601cc8a042b9863a0c64142941526ca26520fac20b01da4d2c66681f51a16031462a803b004a0c7418c8397063e013434a87570ec2437c3f593c92716315414382850572218c65842b9a1f21a6c61c420b97ea333410580ed2696031415c9363066631540ec802500760c6c6558c65192a0e5c693820d03e201340fa8c110eae320c0da939b0e890c6e666820b26c603b49a580c518aa0ae418d80af079e17c218dccc318fa08340fa831a863f00ec01285790b220e5c7c4431b98aa0c6c18e8cc30bd631f215cd3630b0a315418d831d06320ae418f8cc318fa32acaf79365159217ae646828f190d0c7e62a803b004a0ccc0ec831d063215e42c883972c1a43dc02683cf0eae1d842f785eb10a216bc2d488410d2a1944af7938f19610ae662a831b063a0c645f78beb17c657bc9b28ac917ce0a3c15c8ab48417342c076934b018a082c5fa80c518aa16446668579063a0c64012803b072e01343b088510b521a54af78c9e8417333462a820b03ea0c7c6008c8f004a00ec1cb8d20863f15e462a831b063e40145ee8bef26a2083c5f1420b8af231541058213200a2fba105c31b063e33146568c7f041633c2656cc55015e3002647cc55195a323a6fdc0dd01fd2166243939e909b099c9a247a980761f8c34c87a88fc70e6440d47a98f523a42330c20f042637ea2abc34d0fc621343f388590cc2155c80d50978736338a44ac0dd11292bfe57f952508e6116c84b50b79c6a05447ed50a7808a5482835c391007a41aa833c02f23a9098e19a8262a00b00ec0128397274a177c87b4ff3805e027a7e9c02327413f3e60985dd0e4a46927e0c20d12893dbe0458163219a529a111c5ff04451bc63788f6e9f4f00dc87443cb8796442c00880132bf93e8613e94249f3b0f3c7f982372605290e00a8a42858b06b41624ee3836a4682749c2ff1dc50b2e38182ca8d1b1a347494c898a723222790c1c32975080630782009d7f08dcb084ea382de06d475f4795836a1e526c1c31b1b0506a60d4976a957b0f8455e493f8e4e24fa1e4c00f07913846280975085971c3c1654b0b836a4aa21b2cb0b06c9319e6298c669b3b1a1c9894d378f52206a599c90b149e2aacbaa8b32971f2e3c5554d1985c25562682c1bf0382231267bd753098d3216ab6952e85bf17049b182de83371c940cd4c4d860e429a51bd67906b5238e4a28a3711c5309e2c191b09817071c913915897ff066c4e24bd9a6865a625c7c90b00fa293a5a8d5e507fe2e1257fd5251c912bf68be965f0b9923a601d857d072e5ada457c39927461ea4b164863851e3dfa400c4bd00a11d9e01e937d06cd182e022929a8b8b0bbc4a2454d835a06940c244f19c26054c73f43499f3e552c79042f38e1e31746264275872e36ca071c0e3184d043e0558afc81c7038c13f8285282a06d4016817d02c605bc085827505e607841a4969d0d6e13c4076823918162f6cb7287050e061c1c2a68065188a5cb42e685c50926419c2b89753021d171635b860a821f4c04630810e8a9b1adc00e801b06820e7ca768a0b021d13c693d8b57115e0e821a4c0e303c208bc071941504ea1adc0b781b502c655cc0dd817d05e6042c13f802d04560d2427887150e0e1c3c72f82a10a9a192c2e2801d190a023c2498b570c170e7c61a9301021d1716a0a82750d6e05f4179816f02c606d49d8801b024e23a450583f11b3a0e7c08744f181c6505413a86b702de06d40b19573037605f4016822900c6300c86685f50ad215b42e486930e3e316c3a1434982de058c13f8285036a200448c81fd05a617145a8870d0036166a179c0e30b0a0bccab9822f1f9d0bce01695ad01c64dcc13a816302fa09fc14294152da61adc07682f301ca2f6c381983918c213ac8c8845115fd09d6071810b02de058c0be827f050a50540da802d0692026c00e801b04ea3f343cd8bdb0c1613342638b8f26e6162c1c284f10ece3cfc8c98bd920491d9ea298e1085e74dcc91b427581c609fc0b1828504ea5b4c0be941504722f24076927b070a1b1c4dc82f28e37049414f460b80363f343cd839d09990d26071816f050a06d40478c4516ae0d247e6879b2f9e13321a4c2750472023c826427582c6) (q (ReplayFast.packedGroup 6 0x1ff43fc874d0fde568c2298d0124f634341c2839b06c2338a1ecc02907c2567a1aac7171999064e68d819306aa0f646678c21070a15fca6e83df19d10f661aa838503260f641cd8c211a1a338c1b087f10ff62d5c1e783ef075633a21ecc3550326346c29585291842340423783cf07de0fe41a98ce91a0e0eac23287fd0e9a20bcad183d90a2233e4ad28c4088df34042c183551a36309c674846f0b721a6634e8ca08b730e142968529096e207c88885b927ba31ca237c46d286631021aac355199e24d468d857f10421fdc2378d071782310449a88211a3615fc3fb845d29ba1a6467c8cd3178660e49a44cf187123432669c62b0c5213645e1cd0d0712338a410c19318411a6649a835503262f0c68d43478a5a14a434c8393096e20841a34bc39842333c680857f08d21fda49ac93519d12f061aa893503262c6c68d43d98a5614a41ec959896eb1f9c0a995ca963730846748ccf0afe11d43fb4355926a064c68d8583184233a458d83551a0d2c6e295852907b20eac3fe882f2ba231042399598926b064c68d8c2107be2c6c66743df8b7e0f7c68383f316e90f7e29585292c320f7c23787e70dc220bc65d851102a64fe462047f787aa0eac3fb8cd28aaf15fc2ab49339842341c1ef8cce8e2f444c1b046f786c62fda0c9cd1b03262f2437b46ff99b6310237bc5f1079e0fdc1ff83fd18e633a46678d070b7244443f090fb0dc231049fc8cba833b0e241b04193a5d208bc2e780731d7e24cc0c980630b8246d438b802f2b59064e37f852f0326067437b8529126a44ac5e14933a5d23afc03985cf0dfe14bc2958193033a1bdc67a85f107ee0d5c678893322562f0267ac22f25d133c6ab686d11d7e47b499f98a299df1b4499f4ce7805233362be93be86c714bc296803d07160d8a5a4c3d307512ace02b8f3c955b2ab455985e3167511567468455169133166e08dbf0dbe3632661c13f0606061a65cd2f1047132c6b6e9495181d325e0e28c96923b06fc48e4cadb0f655da655c207073d327e2e48a74842b07b410a49b5936a0a9c4cf4c958bba473263fd53903692bfe63f8aff1d763ada44acfd71d0e3d746c28fd5112a3f2a647d5ef16132c249bd4c8d8472321e309822899073a2411c4c7f95fe392475b84591d71302697d8406878f06b41e38c090ada60ca20dc41b037502b60568f6e98fb02b4c434c71815a5f521d3c0ad074d319605690d498b302b48934497815a125a62ac0ad20ad31160568d80988702b47bb40f3815a03ca61fc0ad1e8930e605697b4983f02b47a44c11815a5f72533c0ad14cd2dc60568b70980b02b47cc4c03815a38aa600c0ad1ab52ee60568bb8973702b45cd44d9815a1362566c0ad159906a605681a897f302b4c5647b7815a1eda5fac0ad2b692fbe05694c2859702b41654809815a20225f6c0ad31292fae056976a97cf02b494740eb815a03aa5f1c0ad2f852f7e056900889c302b42704bdd815a376a5e9c0ad2c3d2ed60569264975302b4be84b81815a5fea587c0ad2a1d2b8605697fc959302b4a534abf815a34b23a7c0ad0e9d1c260568708803702b400d4597815a165a55ac0ad1a3d29d60568d0e94bf02b467d49b3815a33d2354c0ad0d5124ae0568ce6924b02b462c4689815a1a22474c0ad188923660568bb490c702b4621478d815a33ba323c0ad0c8d1c7e0568bf88e3b02b45f64719815a451236cc0ad0f19182e056871e837702b40dd4411815a37821c7c399071d0b364958add00fa29d20b7c0ad1f91058e0568163302205bc00d420787421472087c6d9021e0e8ca108281005e558c166820700c608b406882032c9a06ac3054207821e1b64630820722fa5084ab1949b2e9a3f34389836b879e25ac5ac8ac4859b081c087917d0db203b4a1082810cc6558c03182cd29363f3438982092ad215a41bd974d190262aa166c063045a034429082032c9a4a442b493a9266e0dea087c0ad0b121b64076944700c661cca1082812ac6081c68786af0d5a1724b688411059a5c648da822d2bb6166ca4d974d1736043c056920116f23b1481e950e821f02b40319873040e343cb68822d2e9a0f3c35794210502558c35684112bb616242e497190b362e6c11584a10db203b4a2394150d2a01cc1c284c106d63a3c762840109de2b1438c810f12e11c667a087190e3a40bc8188f6b1b323be42ba828f06391c7622f8eb51aae3acc4748e688e333c24814907b015e36ca087c2f5021e40c475a907d08be2362087c2f50db617744928b81021e2e5236cc0ad0b12018cc399421040e147436c8d0f07361724c3646d98b1200bc857851d21ea081ca10866322fa0e8436c97f127cd1b6610390f50b121474017955f00c6508414095630db2414c87389590466181c7fd46d9840e45f49b994152842558c115822d29361b644dc8713827e578236cce8d1ff23bb47fe8f8b1ffe362c2ba8023115d081e031866b2f5a32d4601820703be558c670813f0db11c2e142833089ab11c426a461792f616844bc43e3815a185c00c83e28de32afc03e8a5e8d8b24ac5d48b69174a4af458746b58c1e1ad2352c0ad270e030c35441c18382274a330c14f0226198459b866b1d6d19860a789f530c2266a2e3c0ad0b8d03d607a84eb05b91946234846b1d6d18b6146818c8bdf2b8418543dd870a5c421e8c3dd20e2) (ReplayFast.packedGroup 6 0x17aa42cc08d00c6017c64648499ffe211e36e8ffa908b3ad47dd8dbb1e223df4082c023051e0374082482f85c2439c3184105820a1dd64158774905b1d5c415d0df0f6230ec96b482380764fba410c5050a16283a40fce39137e19fc50d4811932633644e7480f861a492436892b924211ebe3d784348ffb43fc9e647fb850e215a3fcc2e30c5218ac60847f7839a330a3f8c1131d6d1fbe287927918f518de31b89508fdb16245d447e7838a25a2153c2a712c91f9683b908708c23aba3a9d58b01d91d360b5809101164334564471793264eac4c147018a0227d237fc13103de48ca0e0c96d0bba254c0e089d305fe1bdc91d86fb23d51bde28689f4817f43cc05f96a68d471beca93461d8bba30ca199c7250d3221d419986a311161bf430e46998e4a217c44495ea8cdb17744a24669889254e40c6463781fa2662313c6b71425138e31f82832c450e4e27183950726372a271d04b07323682244c9e3124627d211ed58116aa2cc45b4823d1efd0f5e5fa91d4835306a45f58a5f0876122427143d187a20f5a304c48728c516e613e86688aab18fc13e866c8a5f257c4a782ad129113c62788fb68a5b2ff48eb452b844a080a294d0d12ac914460548c0a8973574c65c4005800a44b225bc00524d1125e002911a88e3001499e4457800a4a9a0cfc005033d10de0028752886b001438043e1800a21221efc005108d0f660028844875352a4a794389888e21bc22243638cb6400a1b0c0e509990d5625086b726010d3e1088f66868f0d1c53c850d174d0d1e28097da833b18ec55a419397a60c2a08bc39b2479001608b8193000a333a08bc11706aa00bc5fb8025207e34346508c5719160e5c01d828f0c12013a002c11706aa00bc00290972479064e6808d0d0712064c235802b0a5a14a41c99411069d064e667838906aa045c296852921ea161c0188d0708ce0d1c1c284b9103e442c9b990af22220f3c68983a919d100166868193000a163c0ce87ed10964f946504005800a34020c9c193199d001608b858917ee34340c98ccf06c61fb4425838b06c2045c0028cf90c7a0d542c7901b0d2a19b426484cd2ac658bc3cd8b6719410d86994819383260d1e08b85870a3a0d520c9c38506aa00c408b858717ee064c9b990e9215e1fc468983cf068e33a2002c355000a00c408b923d06c22fdc1c287f90fde064a002c005199d0d8608b835521ea341c2c3852f26e642bc689943719d10016002845708be0f7c1ec836087bf31041aa81171916341c1419356800b00143f087ed0ded0016295852d07b210dc21a80050aaa33c41a643d9901e1fbc37b43d58c7a593a1d5c2890cd50d561aa838987be31021aacc2107b200a4295852907aa344c1f083551a0e11c45ba8cde86ab0f641ea8d130afa045c1d58cf90c7a3084297852b1a1a0d5467183891a0211ac1c987f719d258849c684d7228e0da45d2438987aa344c686835519c6045c1d58cf918420f641f0857d0c7a0d0c296852910b2121c078938d2bf633a420294dd176e0e142a2854717010d5661083d900520e241aa43d59a1a0eac67c83d90686308429585290af20f544998d0708e2054c3f28cc887ab0f642bc811718420f5467494dd072e2fda1eac3f30b7e31a400c9620875730841ec811708be565c408874d0ff620b43f388711a260eac24b83d519d216fcaab4497a3b234321d5c52b0a520f3c1d58ce907e6566468343d987b20e1493d8cce88df521453a82e288d3123430544658a2a05040e78184887b125caf38cb487df0a1cac543d987be30846678c4107b20fbc6108d0702a610f47d38116887b045c2c3852f0a5614b4294843d06a611945428a9515260eccbf892a288cb341c08b85870a5e14b4aaf937119f2116c5418423151110f6297852b0a5229cc53c8c1b14ed0fbe5ab927b022e3104297852907de10f45428bbb01fa05445a08287197510f61f681170b0e10f41b4841d2baa18f460e443d8a5a14a450b43ef8a5614b428983ef084628521f7c52f0a56280a1ecc3d916ae045c2c3852f0a5614b429495af07da145c28c8353177e2f54add8627194e35a21ecc3d9022e0a1c0c543d9829e31041f78d01087a341c5ab8bf7079e0f6441587ed0326156467143d9822e14ac294851108b60f6221ec11716ae56bc1f6851707364d5428c852f0a5614b42948bbf2baa2f521f7cc41022e56741ec43dfa82a045a1ecd35519f10d8631b80e108790d3e1c9857906990d1e3fd83a8832714bc2969590822f045c68d8c21068e064c1a78cf906c2333c23a86fe86c3045c610910f068d0d3e22e8461199e32946204193868e045c6108193221e333a0c9c347022e30840c98d131a362fdc012857b07b20d841a787e122222d248338ce886c300bc1e9836087b306041ec4361a3aa33a21a3cd070326344c36e8d1a857305ec58541178326346c68981170dba341a08bcd1b0326344c1b08cf9068e3404297811707be333c15c927b0ab233a41c28ce327863434ae187f887bf0d8467c80730a560d0c23a8b1b09ae283208bcd1b0326344c1b08cf91882045c1ecc6df19750d1e1ec8ccf07c211a41a38d0c87b30d8467c852f0a5a14a415c8ce927861ff4411927b070a1b7c65d8117188211b434c84b6822f03a408b436187b2333c1b08ce90dba341c1f68b5686c30f64667852f2786)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc93e80e3045e3ebc2c5827902ea474403986190942147400e801b233646ac32584471486028c2888e7f1f7627fc5328a250e463ef46bf8fb91f52325c38e4a65970e38447db49ff9cfe08dc30c87271f7a35fc7dc8fa918161c762bd8fd28a231c5c5e2937b0e4e144228ec7532ac603b41fe845b045e3ebc11b85eb0b1609e40ba85592fea4f7c11b9683233650c48d5871d0c95116e11a802f046e59ec873845b294a03b4aca97f488b700bc11b809900ca0b8404e967b21ce1d4c07180ed0b1656541fd822f27be5fd495c82d527d63a344ff851d073636547fd919b12b246ac39e854f097615b40d184471cb63e2c0da87172bde21bc22d81ef1e6114762c5851c93ff564c4fec9591ff527ee16c92f717ad27e6228955315fd0b3eb3782ce93ef39046f48e3c8017099c0054127824e62824fac6830d71098e0ec826292a71c344a9452b802230ca033c0670a550b160d082c48793005c1e449f3850a0a1c75b49d38cd629923b3c3350ecd02261078088938b003c7f249b1983e06ea4c3c2450541254e3828c58925f310c68e48c99806104240fc56717151f4e122829e8f7f29ec497470194ea199a0cec63903391bde185931318fa0a2a351c3010f351a662ed850b0c3f6134a9345f38be631dc0cb9709106913d639390268913142c545429b9766254a048c09113f61c0424484f501220a6c84e89fb209a27f48e685ff045a261a27ad04d0c3e27f2244d04d0536274c04889fb13fa23244b682f509110a6e04889fb209a27f44b6823311920a6c4e282e909134b044fa429b812227ec380896d012227ec82689fd046623246638953060613d4aed823b0912261c0e681c70bba4704b0491cb192a20dc4cd86fb0bfa1efc7e691b9303627cc4ff89b101821a6c14d811b17e513d64b6809113f641344fe82331192331c4a981c70bba27e427a86c12c12606c4cd8fcd178627fa244c96d012227ec82689fd0466232466389530bba17fc9378cd92d2607b44e296d709e908c617f81c1838614242ee8c950df659c2048c2310f3602444a981c12192413424489e311921a8c4fe872512da177403e920f138a0c0491086608463413404886988383024482689fd038202444a9848913c6522433086a3209a27f4392879b046225b41808bff130d1a8e04886f712a5157e03d855e8d3307044fe461f8bba25b2048c48913c602444e9874113ea3a7c3b785512b4e32444ff84ef094227dc4fc86770d82528cb56877e812312244f1904d13fa1c944b685dd05ea024446481c52aee1f544368e9f13fe27d432b86a30dcd02464b682f5209a0c840e7848913c627f4a44822d13fe261c4fa86572a82271409f80912a5a53f44f9861f28122dec1828c4325fd187e4fa904d13fa177424489e30e4a1f4c3ea914310da02c466e957903da13bc4fc854b09766002048c9f513fe0c8482689fd0122022c56490cd0bea207ca85956f29225022244c96d209a27f42448233045623243cd89870bfe02a466c92b7138a0c0c4a94489a09a27f44b685dd13ea0e1439289d303820bd464589ff0912195c2d0869910ea1a8437c86fd0c3e1b9a645c1cf12da0bd482689fd0bba27d439287390a9e438464884ef097a27e44fb842918e748e40c7919698d3513c74546e98cae1ba262dd30b18f5315e26086b081e731140794c4183da498261dc4bb0d612cc60c58b3098670064031863098433ed42358e7e980f545ca238aa897fb1704679820497ef14049174bd58cf64702156c9df134e0ab45134bcb838a277a5e1c65713e92f062ff8cae9767143427e8bb2977f1ce4b5d4bbd8ac615a4c474bbb897a58da5dbc4bd26452ec63a081d5237a153a5d7c7d129ed2e96a3c8fb49703147c2014b758226072c3544b698e6e430a37fd1430f921bfa26fc4df0c152d562c292c696931ab43578bde968307143744b3185de254a55ac37f097e0e0a559c687244919063208ab48ceb19d44204085818a2acc0424ad58b0a13843fd948514e9223e1cb80250afa1e4c86f87e910960d2c2ef8c98835f0cdc0d747f1a8d61fc2397c72f0e562b52374c729111e1ba20c3c1cf0a32061a58fc6c322c21b9a58dd45b22dd2b86357937080171ec486f828f163e002c7c94a7b975e29ec6638bb08f530e643d44a9580421d143b193fc835f00842ba81ae8b6f16dc25b45578d36155a549c79b099901fe03f808112892a267cf94aa950b4bbc60349bfa8aa26fc2fe83ca94ef044c73f89e78c6e279a51dc4a51f69286e335945b1d6d21ce17a89628d7f09c41378eb68ceb19d435f864f0e460f644394a159d06501c5de417182ca05c40dd4a03897a5c7224bc3170bfe125a4e7d811030903c60789468937f542c5e295ef23a651524d5ceb11f6e41e46db90891062423249acae102ea2fba499ca3b2659248e2f89517307260d2358c3a11d920e8c358959307f24132489c027004634fa358c551122608e488089130576154411c89230d6237342a4854b18b64dcc3828703034206942f894472a2e0c2c21d807106a63a7416b94d72f1d248e48985510472511ca8b82e30b763a72358c91301ca1ce45e585330d62165c2e08e9c92270e8caee83f92509239e38693e691b32fe446c97c690e3244c28688e690df26ac4e74453997e1124145444f889e41e4229908c90bf30c415045eb8062) (ReplayFast.packedGroup 6 0x611a05ace1d04263e5a049c2131be90176119823730724a1402e82e3016a4dcc1d1839d0c4a0fdc07591ed2b520234049809500e6545c75f85cf0b0a4a0c8ee814d034206b494d8c39138a3a64263897130b647cc10d87210e0a1e9498987d9036a0c944eb414da94a5bc2075d285046e017417180b526e60e741d1809307ee60e4a8b858525064774c38833f012a0c2c046809301a2034c62a828b0dee03ac0a68648816b189411b9285016a100c0edc5bf259102d6942823323f6189411b8ebf0b06477405a825f25ea529205ad285046e189419d85832b162ffc1a982332a2e4cac9f580b503b627f205ac625250a4cac11b91dd00ba02d47fd81d323e652dc38292251f16252c28681b486774a1411991fb0c4a08dc75f86090b060d4c80691dd204209e419d4609846608dc02e951707460e740ed86088c4b08dc02e9517250a0fe41ff83a3073a076c1198609898e1d0c24689fe867f0e7419f860927cd0cfe94283ff0a2647ec7f0893083b730ec0e9915680bb161494281db073a0d4c02e928286770c3c63694172fb1017694281db073a0174adf8bff0466315c05ad285073a0ff48fd94fd07f23afc05a825f125e2f244ac93eb1ff5097e76893f72fb1076e11b98390bda16fcc38805d0d6e300c1198c572a2e4a1475f8ab50e3a003c00b92f52b662acc941918704be0c2c31281da84bf0a2c12f93ed03b7147c4ac89aa80bb08cc62b82373072545c94283851d7e1604270833f30ea521453a83a307f20ff41a991fb06760a1ca0a969f207e5bc44ac93eb1e6636447fa8f651de23a340ed8023066e017406e8822980712fc35b4bff846e160c9b982bb07f247ec7f64bc985aa60c47604bc394162ece2f28fb494ff113c0da437d94fe32fc145437b86f60df42b595a0971708cc4ca44b5846e12d2073c0e725d52e0e182960696d3145c8f74b618a1e5c12545c3cf0be22212521ca43073929ee20e8a658e2a1c1c4ff4a438b060aeca42841c946328642ee897293ff16145ef4853944e17744bd4849aae21ae2416c8d51176230c0cd88bc8f73164c42982208ea719ac7bf474796ae0e7239fc67729451c762b48a308b4f2124800444f889e38da288ce5b2a72068c92084c688b750645b4434f83da3e7a121c27104ce3c7c1a78dfe832758cc6bc415390da0f82081d58b07450406988918f1f69030e0618619046a03b43a981df032604040818153050a0a1c13c845b070a38042d3857504861c7434d96331b9e008c9ba88991bde15646f54153820607840ef835b04c207840ef80c30c320e146ca81531a9a34ec69f85751932212c3d885110dbe353a288d03f26e234f49e08d4682a70e140f081df0a22169c2ba81530e7e15d445980231d6e1b7c746473f9bea1b7c6f34153870a07840ef903f0e3a054c6f387470c0d1c766f18dd1004622ca2d3cddf1be6008c01d804f11661d5c2bb90df1cca3e4c81f96da8a230a249778b830aea090c36f8de72c6637fa121cdf51efe054e14797bc8207030c729410183261d4c07682350a22423c0ef8101288240fc6ca93df04863ff2080cdb9004209840f081df0b4e1c7413c81011d6609e40f081df06b63dec1c2826103ba0374826873f1e1e422401d847302a6040a39fc38500420fb4787906f00760cdc02c93ee82033c6c7bf8eb700760a3c06e882b0eae0404027471d85161cfc38e90148e7f1b7c7fe45a783c24fdc2d2cffd0dbe4242288c1930ea6077c11a85110b4a510481f93df1b2a36ec1218d8a8b4b36f46b185910c321a6c2bb85a51096002c6dd8d7304f21b7c6c5451183261d4c11a85110b4e1cfc1438f128e7f1cfc6ca81e10f7239a41448f128f7303dc1458eed0e8e0d04788474793725264333473f85023c7477b871d842626e44b48d95048a473a2d3c5110042064c3a980ed0d3615dc38e88990e7e09e42d3473f9db63c0c9ba85591e151c7628887530b4e0a1473445a78e8e3c42288c75303c2077c07686190a2215dc010810111651446076875303be07840c980210a220d6c01d8385009e1d5c86f93c9051e1476849903f1ef914460768753004218642ba845b070a22ca22dc1e103be0d6a1a0c21322b5090e150824284c70374147882c8487084caf741938ea607840c9828927ee48520c9c0ed046a08bc3a9819324f62d5c9ef83cf1b2a0e1413081e103be186473f83411f76116c7c582791f7a15ec6bf8ee11f723d6412187a90b22326431982b71f6a169c42585591e4a3ea410285af04c5090e7de8ee11f723d642bd8c9901ba18cc3dc824288b739fc06182d902a2084c145894516ae062cb8a927d0a2e535c22d98971f69116e5ab855908b50d065ab97f527be030ca20903f196a4dc467982051bee0d0408b8f8b27d65c5422dc49f2fd90d067da86ab0e7a48049f58f8a8327384c061d04d0ea6030c39b8bc916c1030e11780c308b6023c93e87530e7e00bc11b80e300e603b40f085eb07fa0fec9ef97f52bca5a1c8ff83410942282cbc7937103250d0698981e10a223ed42ac90a7099a57046538667093e064ea6b828a8187116c047927d0ea61cfc017823700e6558c0ba830501da162c1fe822f27be5a5c989851d0186282c2888fb4818747442fa83410326006c061911d06b5147622d8181046e03b42f583fd2fea47fc047802f0ea64f7c98995632d2e)) (q (ReplayFast.packedGroup 6 0xce401e9415067e0ebc05b8575026e05f436f8e5700423ef44578f1282fb15d471180211f1622bc77640b7806a0fecb0d817d0aca149429198a5263602dc66d95b30e0644ec12a43afa86a07dc01a858706ba138c19f85751ae636c42d88db1066e07741c2964f051218bc3358695270216446b1433fa86a423c2d28db9286a423c01a8587237e43d4271835d079e3ff47298f7b20de084c0ee833700b20a241ea907b01c22a5401d8f0e826f3fe436f9086807b505400582b30672122419f86df07361284a1a84ef070a00d407b81f71a2e424482d857509ba470cb0d835d079e395c8398fbd007a1a5c882867f063a3c4a01ec5b100b21ff4207802104261b6c36b86df07b20f8440a882508f604dc45885b10b1e0cd42ba803d108104de010875726b900f601e833522221d142188137075d13762c5800a867f12241cd83851ffa3fa419a858f09ba162c01a835d1fe216c42dc833f1ec516e68008ffd0aea07743199193270113762c783350aea00d42c384e306ba3d8c7f881dd0b620a242c3866b0cde1a543179380891350d41c2908f286a162ca0a92ef1f76424c78896331ef90cfe13f80e6867349ec00542b5a8a6369a14dc48905350ace659800a855f42e4022981084f732fcad98b1683ef36ecc078d8a836f45a4380418db0121f5c43a95de80970174072400b81da3e6c0db86e1001606347b5804b1d2e505414293f929fa08cc8199031053e3be41339659051e1774552404b831a3dac3708e351f3603b48178d991df21644025828f0f264b5a0c6c1b704f240bc370800b03ee3a5c26e8d99229e53f40628e351df200ec9d687572d7e063460c833920520afc06f942b1e7107de019827a80171b8471a81b71f3607dc74b941527ee0a149fc902f1b3240cc75e856720623be40058f6b146a4de4a27828d1e720adc9e490e32795002e14782670016204a0fbc6e11c6a3e6c076902f1b323be40fb821d04720c841598f6b04ca0a3c02587c5055d0ace190902f036e3e6c13c86f509ba0acca20863f0026096c14693c921b60ad2159d02f20665d9c418833e83ef366477c803b1f3640bc3708e35036e03b460587930f221e3c3af87c321b21f8c815804b1ed609e437a81f7206609cc41882b30c5a40a20fbc6e11c6a06dc076864915aa3ce40fb903089bb06dc13c8f9b09ba16e481946f5836e1a542dc8ebc809700ec013875f0096013c3be826501ba18946fd85a100fa25e2370c1b72ac640cc0178f9b01da0ae474b82730dc24a0c4b196cf20611b866cc8f9b036e558c81982b91d2e3af413982791ed603743128ef8836f3f6c37a8e35036e3a5ca0a90330dc23b8c816426b81c600bc51a80ad22fd06de6cc86f51c6a00bc7cd8fdb19fe008c1359031036e3be43b18d00836f1bd471a814f005e3f6c0aa902d23aa408c19b826b2062008c77c81d900761dd487395cd1e72015410786df05d640cc8ba903f0f3a06dc7b54775829e3f6c119860684d71bd471a8fdb04d6053c0aa902d2086628a135c6f51c6a3be49ad8f9b004600bc7ed8cff04d61d8e81f8f6b01ba0a3c3ba8dfa84d73e6c817802301ee40cc75e828b0aee20c43d48899205240ac13590188deb01cc37a90311b32453c2c28f9b1fb633fc076902f0ef240cc75e8d051d2e4bbc7b58ef900160a3c3b187c105620bdc5144d058ef23af437a90310b0a01cc7cd8fdb19fe03b407b90b71a0a3ce41068dc7128a2e144b1897b30723f3488f4d058b0a03b4a23477980e61bd48188d99229e16147cd8fdb19fe03b4a0a8e97216e1de46fd80ff1ed6037c140866920511de6039914f0ef21d94514d4470be23ce41e78a288deb01cc7cd8fdb19fe084c77c8d051d2e0d04b8a896303be1b7c819903f1ed60a7c37a4d05a82a340636f903299ff09c41379033282a3a5a67dc51f15fd33e67ce809099eb218cabd446f89c216042374cf1846e4eda674c3371c4d1d2e34d874a99c7424483d84611d65337e90f90508ca359dc328903308da3a5a66acd8b1aae36ec1a08d44980b089c60246ef8b961bba669ceed1e221b7c7894ccf9b26235a666c1ab035a335231cd3710cce18e424d4cc9a9ea2782650d2df25123282661c9690462253a65dc4af142132e628089d6995f384c0a88f8a994f07140e488fc994b0194ae64a15942a39fa650d88f13293266256804e992f43146dd445199fe11440748462991b0f3c85e913299170c742c94c7d874a32f207cc0f90f713196393850525b102de05b81d318ca54b262cc1132cd639fa621c02d268d30f617a922e9867471472f4c1f87ee027231bc6372b023ada53dc36914f50dee243837a8ca31944b3b4c0ba05e3be49e88d98820f3a347118ff11ff6041c7fb4bff987a28846a9847508e640745108d9f1aa52f262c881f496531ac426080e48b8b062c2e24b038a024672567d00d061527f61158b02938b12f4ae44849ad0e2fca406cd8b1ffa0e647fc46f7a97a2ca2269c6f709a638ba3f8cacf06151fb658d87f08e431cec42446f789a63cda1c5c38b1b9235da1c5c38b072e3dca324c2810b12203423f4625851e20ac40941eb84ca0a3c0f590db056518262c4828124bd17ce28485f28b9317f439892ca867f0634814433b899a118a035c5c900d50c96289854884bf1c3c38187ec800b04c43618004829b1cecac340eb822a) (q (ReplayFast.packedGroup 6 0x1c1461883d70a9d1b3625a83430dae0e141178d7f1f7603147708fb90aea4e94011803d1cfd12d63668ee0845f01742b982370db6515422d96b3045e0d645aa8c352dda314a117c2370db60ab40ef9455048e4c9402e857329fa08bc8fb95130fa608ec0de81cb213212d415746db80ba1b5e770927b0d9b3ee46bf80c50016548c01297f28d9354d47dd45738ae608dc062858b0016078415695231afe5edc7dc46a58a022cb234ec45916251a262c595d086b301741ac4649925e4122320cad315ae318c5684637a6f2573a0b6c16d1dad18b620a939f14290b26164892a8c5759d422e84751d5900e601c80d90e89169e15a85a68c535ccc8ff9202826f04dca60462784fa507a2f7c399116517a65f1830a8bcf223c9e8437986f22c4a0f5ce131ca607ac1a18d45283637b40128591007646543ab876121be214496b8f2320360a3c72b86952a7638122f0c8850b73102c04841eb83d6395c2dc8e4f1c261a7401e8dd908da189a0f5c5b91c9e394c709869f007a376471a8d45006e37b42c8803b03d640fc70245b9807a38d46ec85b90ab2390c01b8d451ca6384c86b875721be40fc6f68be51c0916e671a85b91a8a49ec1cd8e431cae394c2bb94231131174e01a85f08b8700d42c293f28b73008c6a245a5806a17b22c3c03519ad150e0e388c68a2319ac31b445992d611644e8845b0bba0de44c28cd916ce0bd491689c32906254222cc37916ce1c344c3845888b7030c4f74459930a25ac35e80c313a227bc3d589c2883f548413f871a871f078413f988e86f32d9c20f9607045a030c4b5838f13e2274446389ef1386622c0e28cad0d861a6c1bc441f96ce091c20f844288a7274446389ef13ca622c44044438b86548220fcb67162651d420f81e11cbd107e5b391df0022091c3189181040202e400a94752a72110c0f091d70b36107c629444383c25cda1c7c2d92c0e2d62061c03501850e3603d85d711310d562c08035116e545c2f742518032346211acafb0d4908be5c985c1311d05166d49063072e407209bc38f1b4a0e346dc410784f2507a076c1df262503a61238251259900d690d80352099039626683551f6900d607680350bce52b41cd845b0bd255c439b862910c657fa01ac13701d20d4c1fe83f9184e08bc0a28235252e30ecac5826108a6039401a901281cb0394083422f8d620512074c353019e116cb2480e9028a08d41fc9297061e0984613830b23da30ec39e834305660ff42f385e90a2218a45fc8e59036a471a0a2c22f046a0512117c3f9184e18a4315881f2e3603a41cd97c911ce166a0a2c145045e18ac31480e907360d4c1fe83f9184e179c2f495c1176a110cbb68b5d11b22ce2221c18b217e2ce43449190828b256407483fd07f2179c2f482370a2239446478fb681d305142f385e90c5218ac46c80e91c6252b409b8542828b03a41d0835307f2309c2f484e52fe21904a8340e98742179ca5686b106a60ff41fc8c270bd2173c35e87030e1e08bc5d48235250611648f697f10d9a1b2479783730ba616940a280e908920a2c69182d908863ed40da8b03178911661a985e9184e0ff42f3870f046a52b43818ba9045e1ac41fc88d90b0e110c22c8fb48b634fac79f45878bd20d4c2f3870f0e062364941822f0b4a5db4b0385868b4b309c1a985e907fa179c2e985878e1e17a42f394ad0e062ea42a1c6b107f2110c53f8fb488b33cbc2e981b52bde1c5c43781ef1ea23d3422c8f4e888708bc31586290bce17a425083a30742309c9b983f906a6282cbf88aed0886360c5da8a5f1e5e2c7229bc9112ed225e2291c02b179108f6335823c89c75a84b7044dd872e002a244cc2d08ea36ba23dd53908924b348c3444f995e39fa218c57d0af2423a207c65722f50f8618c8dba87ab34c4c0d43af8de6132c7da43ab94b204fc553433f8f6a0bc449b42e5804a0d3216dc5df2c010abe56387270a8654044198a6d16c61f2464d425584aa25da078c48b037603c42b68f5e85070e9c62242558bba42620ceccd9139505f62ba802320d5055e399872f15ad04d611b89d113de25aca888b0d2e05039eb0586b2816f0a0c335403d86720acc005803d016e03940be8ffe81cb3ff41c285831f1650549778156816f002c19c80b7073600f415980e5097e13040738583286601749b98135282a116cadf983923124f9cac592ef04c20674b02895920aa3edc7bc90790f663c320ced2ef180e511cc1c8239223e35449f540e7807a02dc07283390982002c25082b301ee0ad43268587237e067407381130a6e581499582db05ca3a3c3938816833b0a2415a40e5807a03941d582b481cb002c05b82b3067200f401ac58b25de4fec5ab9415026a4dcc02e839b006a03942f3862b0c5208d4117819d0e1a17849f58f2f217242fc0228b24833b33cc5fe93eb164a42fc00a82ae826f160c333819d05c502de01e800b05660ce409b80b702fb505415a8847200104de2c192ef282a1adca0a817d26e6309c02e86b10b0600d477283a101d2113c57c8bd1127617cc5488b7d217e32dc14f813681d303a4c40918682fb309c35885830ada60e4772862b0c52623c40f817d11b2113a0beccb7026f06d47db40b79ffe505415a403d8566002ca1a803d067e02dc842858b2c363954a0a90930aee36ec0108fbb115e3c4205bc00b0566) (ReplayFast.packedGroup 6 0x2347c58fbb045a47eca7e8261125e09fc65f8f591f6618cc07087972c9a1574792408d809a3ee411991fb29fa35fc02e808d06724fec9fc8397125e2e647c5408d811a017493d8d7f1dc200ec7dc80c5001660a4b06408d9d7e3c941198237282a138404687fb019e0a1c66b80ed002615b4bb7408d809a07ac8fd8f8b089e34747e0404d809a02347dd85751f7102360268359001615e47dc404d81a23ee46bf80c5046608b4770803b011a013400595231b860c7c9ce869502320e8c0c8813482330f3c0908038809b072c25083591f76058c1f88fad066e025401c861b1dc216446bf803b03b23274062927b0ab22c2c1c28fa91cfe01340118757023241aa0e5c16307f63edc04a958b1dc235fc7da8b0b1cfe1ea423389551f7a05541438f8a82c7162c9b5408d845a00bc11b90371e4a058c0468065078634bc8838ee11afe031400595231d36370a0b1cd7f00723b8401d80c502c6002ca918dc3063e4e741e786951fe60644090c4a10242177c9428fba83233ed41d18c212cce4c020b1c02f0b16442c1ac8fbb0b66162c2068ee10b2207641e783f11f5a61c419b937f0c5e4952026c06d018a0134ac68025004607ac0058e7f18aa2d5a090cee103b2327411b89790b3e1684036859d018a0004737889d12d61d5c2ff805d1f7604662e8867481176044a4f406d80da0d0c045805d0671022e6bf806d1b72022c6de958b1ac658cc0b18d72811701b40458dbb21ea02b6ac582871b6e1b8c6c5408b80da53f48fd808b2b160a1ca0a892f19a9022e6dc8d7f00da36f4ac58d632c6635cc13f8279015901b6119806d001600e408c81211afe25acaf7805d0d2a36ec6dc857d1ac6164480d884f0fd2339c0f5808b1aae176cb2141218232002c6bf896b28ae01746dd8db91ac6164480d884f0fd2339c0f580d1005e50845ba8dbd21f2355a08cc06d001600e408c8d7f11ea2e2c02e86951b7636e42ef8d631792007c014802b024207ac15c8d56823300e411b811900da35fc00580db1b16077c090950b024a0bb2090cd631b7216446c5822d00161a540fa8029005607ac6ab80d101a650541358c3918aa56fc81c8d29158101b6036800b046e048406d83cf0be201b4005812101b60f3c89c8c97225e01940c093af0885048603681210466362c0c89607316d06460ef81252c0e4faa092d0352e4a0352090c06d03be0f3c00582370be244e464b912f0e9a475208cc3cf0bbe17c46dd40db850e0a1413c8dbd1aae15846b9406d801600e4036811900ba36ec09085df046608b46bf812501b62dea092cdbb29fe0a9414f8643243a2b240f584050422589c6b641218016046402e8039046635fcc0380db0bb636ea08cc96b046604646bf80ed1625046611980391b76177c6bf8b1301b71a5408c8db91ac6148c6ab406d846601b2056ca6f19a901b6056806d024235fca0a942101b6355a090c0ad00da002c14680c5004a0484787803b009a1d5c86f92d703ce16342a9821d1b8650542c4942123f629bcc2495f32c4e3b045254121804a0a34062809f1dc25054a108e6901b707aca7e8a6f02a25afc29740ad80160a34062951f1b163ff40128eed013f3a049e4406d80da027c01780ad14b21d341d58190815b02b43ca409f954e296490581cb14de00cc8fb406d851a002c800857f1ffa362ca8f8eed23260c7201cc23700da08b41198039024a036cac596590d0e5afc654812129fa53fc8cc802f2842328c04f8a592b7e3b4403281d282c709e40fb40db82c607c4250823712f208cc03689df01b627bca4483291445036e11b89790466277c0b1800b01b608342448a10841b0a1cbf141f1846e0e8c63089ee82c708dc4bc823300da49eca448a1113be288c17a8bf6824b036c01c80c51f7635fc7dc8e7f1dc212d401185750bde3ed49d085591f51036e11b823300da046406d958b2cb212d206dc23712f201b408c8a35007208b414280db011653f48fd86491bf1022e5858c550116058c3a34119ad7e5a8413594fc81b708dca0a8689067200e414289ef185a547c0fb86df063100e611b8979046601b402e8ebf0b0a00e4adf80ed01b628d49fb868905a227bca17951f041a2b1c67881ea81b7017493d80da81db08dc2f894ff2d7d036e005803900ba08dc508848913dd00e675f805d046e01b4a0a80ed00721abc35689fe807308dc4bc8233045a01b4062966d1b6a3abc7858f4319fa288c45588a913be264401193ad007607c410f8fc30e6a1d5c3ac8749007220cc06d843681db08dc03684a12cda27bc65d8a2280db08cc2b982370d9a0ab4a2a806d024a116c07681190062215404693132f061c5434784c91a6a04da092c2370d9a0ab4a2a806d045e08b42b980ed01a60494a7f8b56824b091c47487d3054a54841018ecf2df630c2076c2370d9a0ab4a2a824700da00dc992953929fa47dca89829f0fa606f40e5909909560492036c2370d9a5154156822f045a15cc0ef9539048e4c9407683a3094201b4a7e91f72a260a7c3e981bd03964264092c23b055d01b611b824703be002c036812529fe43348cc988300ca217cae78245158e074e6aa8ac480db034c1ce82472a7208b411b8ac911d20a7c72d82a5083e0a041648d0918625ea403684a9142103b611b82ad03be515422d8c3518c2314c26581d32a26108481b80ed219a)))) (q (q (ReplayFast.packedGroup 6 0x18123dfc0010f7d20360008ca48ffb00046c347fb80022ca23f5c00110591fa60008b8e859b000416645eb800217aa3f1c00117e11f16000882e8f87000458447ab8002323a3cec00119050d8600083608d8b000436243e380020f8a18dc00106351e5e0008b3281c70004071479580022b923c8c00118d11e3e000911e8efb00045bb477b800241fa3bcc0011d1d1dd60008c888ec7000479a475d80023c823acc001152d1d360008a668e93000454742e180020b823a2c00125b91cf600088708e6f00045f7472f80024ec238dc00124051c5e000973e8e030004ae646f58002526a370c0012e991b6e000967a8daf0004a3846cd800234aa364c0012e251a9600096c48d3f00049d94675800255a2324c00129a9190e000937a8c3700048e845f180024b122f7c001233d16660008e3a8137000404d40998002026204ec001013908e6000823883af00040eb458d800223322bec00111a915ce000890e8ad3000448445618002242a2aec001117d155600088f88aa70004478452f800223f2291c0011175138600088fe89a3000448d44b5800223ca255c001122912a600088c288d7000446d445f800223ba227c0011201108600088ca87c300044a043d78002231a1d5c00111ed0e2e000892886df00044814359800224b219cc00111c90ca6000893a863f0004490431d8002245a18cc00112190b96000891085a3000447d42c9800224e2157c00111790a8e00088dc84df0004469426b8002233a12ac001118108ee00088d6846f000446f4233800222e2117c00111d908b60008942843f0004483420d800223120fbc00111a107d634382a283e35bdca0441ef860642d4b5e41e78a3229da0e9d47d12d504561448114839754e4b5f84ca835f028c5ec41918ad215b41c0983282fb0a0400990c082c7177422d412d851e00fc7c9412587163db47b483911add048604781d711d103b66a582131b95035632b8677094e4ee2069c98503de270a068c2132d29033e0408c64818b1a945d684f7174d02ce19793d2813f091ca9040958aaa5afc8604085891a1662036c9b513ad013673682131b9d00e68368c3480030004042800b046e00e467c85f107c100e602683210002021400583cf018a01b45f08085001600040268321079e01b404a840b0a2e03540598c35070a00e4b2395b080db181ca8f85ab061e09e40364039810a002c00083e118c230d401c804d0e660c841c28401080a13bc03980d101a6027c5878607025a4ed433640c5879e30d41c282370b0a545cc1c85ed0b7e61c4a55837f01aa003c30392832a3e09e42d5806d850e01768208daf0ac230b2026c001010a002c01c8237045a08cc4c18969186a22442ee835f10ca202c91189d507c21614c1c85f10bda0ed4c38402584626242000c085001600e40008579086215f42bf862110ba21b402e896b046e17c48489415004a3ff481a82ff12a1009611b82d92ac61bb42778922800301b4042800b018a00043b087eb05ca1d743bd80ed079e009402682371f3a17c409080cf1d6a50548479745063e3c42067cfff010a002c026826f08d643e422f9085212641f42c4860915c23df4b5c80cf1bf504861e782370be2002c0908a8b21160ae4ab184d4824335ac75a90f908be424cb29907c81db03148a8806c819f053c303409f812a33e2042c0372b16021404f812516ad027e04f823302424faa04fd27b070a01b4067839b00ba021401b808d009a03147fe8e8d1dda03b4011809f23260a3c81f8f62824349ec02e8121010a08ccac5804d0072581caf7894b05fe04d62ee8ffe824349ec042808d16ae40d434a80cf04660e1402e839b00da181c076c0c51ffa3a347ff817d1fd1021606780370b16562c04680c516ae0f3c076814f060a025406a81eb00ce3bec93d8559070a01b425680212b1a503c04240eda4f60134046958b04c20fbc13c82330242064407682d9019e128401c948904aa540466140edab1609e41f78233045a0984046804d01da058c09a81919b763ad47888f7d2e8a03743124163846e0d646e6976281db0b6409080ec826b00e42ee804d007257bc2ed829f29fe25b2076c04d01da25ecaf79745053e53fc67c40ed809a00e407689e10bba5d12076c04d0072177401c974501d9048611b835923f62b3a076c993199240ea067c233045a562c0268039046e033c16c83ef09a21adc4f0897b132617fc42988112a4e0c1466440cf811a08cc02680cf23f634740908607101a03b402e869c8243023406791fb1a3a07ac11980372b16013451b860700ba3fe47ff8d8b1ffa3bb42ba8021115d033e11980370b16562c01c8359019e40fc87a95dd0242597c8be8a3716ae42bc655810f0b9a0b4404a971927d60dbc7fc8fff0bba54c2090c233011a0d6406790f501a6034402680ed0c0e21244dc40ed846e3fe47ff8ffd0d3e214a067c04d09a21adc4f0897b046e214cb57408d868600f2026c0cf01da0d0c159804d1f7235fc77081eb019e03b41f78fbd2b1609e47ac8633006e162c0468fbb045a39fc06e81191f5a589c1ae86c909e25d8c4a2411983b206ba076c08d1f7635fc0268ee1007607ac062800b2a46457a067c08d1f7601340f591fb1f16033c73f8d1d0681033e6bf8ee100763ee406294150066033cac59347001622b4b0640cf809a07aca0a8fbd0066) (q (ReplayFast.packedGroup 6 0x2a840ec8822899700d4c1c80db098611146198581288e0a2414081df1655130e01a87433072545cb0889ff0902091c3494481806a16140ef91af0f1d050e01a95172c2216140ef824d0bda050cc33447198c20b365d582cd07850ebe01a804b09850be601a983923ba0be42f6431d92f2298c03e84d081b7036c01a983905be16f417cc5bf27cd0b7e01a92c8853b16fc6409842829300d4b0885850fe232042f640db8ba6145c1fc83cf006a60e4a8b81490026035c00b82f908924624b08928324c20f7414e889905b20c2c19082df01b64092158ceb71cea58cc73340db84c2002c4169829104a036c147882b0f820ac214ec0353072174c1fc83cf2ca211bc1d18a2f158905260a485d3006a60e48c3951707e616144984149853a174c1fc81ab035a052407480352a2e1614853877b27750a7618e85d30a2e00d4c1c829d230e0fe41f983cf098e11bcadf84ed035a0524a2885850f1e0eb6812834b949a356473580af00150c762e985170066044217cc5d3006a545c1f980170026161470642df8ba6145c27780350b9e1a5439191a305be131c3a28fb50a7e20d4436919d0f764ce437d86570d362844a06831c85bf00d439185d30a2e13bc2e78a23141e09bc50b89cb12b6195c33b848108e228142ff91f1131d0a76368814b230e22bc274419181d202fe01a829d006a545c04282df0322076c05f4191806a03a416f80850b0a4a0cb0885ed001e3e7c11c86a5029a06440d280b306610b7e17c82df075a002c1a593fb0912267a1d6c5d3010a160c1fe83f92ba215343bd42df85f20b7c1a5c34b2b1630b21a5d3fb2b16548c1398dae85bf0be42e983cf006a03a4a8b8085081a26a41d7834b0f361dbc0ea83f907fe0fcc0058c3503d60d5c918853705be16847a3909120de4dfc88887e121f64fec0d3434b806a03a425085cf069625e451588b115610d2e01a834b169a0b942f98a5a86971c8c07484a10b9e168431088651076269498a8d0305450be62e98085006a173c4f7834b15560eb452782f90462306c59a43ad8696158455589a9006a27bc2e980e909420eb4b838b3524ae27f21d6c03501d2545c2e980850942551411c919325e203048f8830924621bdc0e78bf2869700d4042834b09960eb411c44cb8ba65c1c26680e8869702141a583ad818216143bd434b869600d411c876f075a0d1c84643adab0a19643df434b806a27bc39285d3079e021420683f907fe0fcc00581eb0d6a5604014c0290b9e3ef468b909120e6167c34b805906961f8488883ad0b6a16da17cc797135102fea0c80be853b16045a4866a84d3006c807425d882a46245b7408584d209740429283001e1614ac580e9006a5214a8b91dd05f2403ca9c8bfb073a1322042c2690b0a4a0c12e800f2b1603a401a948523ba27fc17c80852a722fec1ce84ca84bb4a0c0098585006a1c14383961130720be4744825d054a0a7411c44a5a8b229da136c0352c2109a6134927b27f609b407485432506003c5a28c3508de12922a1c66b27f6002c25288b900b912969ad81eb04da09a49418011094a11942e985192ab1129653b97970fd10ebe52c830f232509b655f85d3079e09a4ac593fb001601741d797971f7a3d641368e7e875f03a425080350b9e27bc2b08b3518522cba134cabf2b1603a401a839d2506003c04289ff2a2e2ad480791f9009503a60818abf0d6e3bcc2c283af157e03a401a958b25064fec008801304d24b9425291090542623c14f868b0d1e16fc0d58495230e611cbc4838712621b12252c3af006a08e455f85512b161adc9808c61006a27bc1d782390aa22afc35b85cf1f6a25fc4f685432a650ebe2c2958b2506003c1d780c10ef50ebe2e98103157e1adc11583af070e2c4c7da8abf0d6e039425281e725150ebe01a951706fd03a601a85852506004c074863f21820ebc11c8e5f19ae1704744868729e10ebe941801301d24304b2e866a81d34a0c00993fb2b1600d407482f9307254e48c3978681d322dc35b928300264fecac5803505f260e4a9c80e9308e17941d748b78ba61ac445b82f9806a60e417c48b9879e174a447c32f00950a7601a94472a2e06ac14e8ec1065e2f7a228c035307103a601a86b12a7208e42e986b700960c3cc1c888f01d211442c18353290a18c2228c45102fe282cc238bb288a311445e148b7aa5253c4aa39529117222eca9488b718ce5994b1b90f12566094c22548b7889227e445b48bbaa521524a6888b98a260fe408994d7112e43c445bc5e5147522ce39d8bde91631684a84436f96222a7c1b78cc7148122be2e983f325e522ae8b395649153284452a8b47198e15ca44cc44923120a2a300c54d0f1d0f0eba086011cb90dde87983c306ee60445c2488fa80608aca0f487189e647a242ac55515ee30a4577446f806a11ba0acc159032e5a523bdc0350bda5214bc946c58d8a2b7235ac77b15cd184e30986b485570aac0c6463b8c7656fa427c63b0cdd21261b8978f2b1e0072367c63b0d9d211e315800a905f416c23a8ea4905b3c4c23a8e68904b3dfc23a8e7687e32d5c79494d707e247b20d3ceb3034e39fa40fcbd30e350486899938d110900060008120902f000460f4251800209422a1c0010a8514de00085368c5300043144235800208d2229c00108a520560008ca69027000466746058002) (ReplayFast.packedGroup 6 0xe2c2f98a72826f29e403e83588247002c05e83470ba60f3c8448db7015e3c32062c5d3004a11f402880c5017a2514471846f006a12fc025812312f212842e7800b026e0fcc53d885503864fe431541c38ba6009423e8051018a02f44a288e308de00d425f804b02463f8209bd089211a3edc34d897a82470d0c1fe83f9073636dc844908d056613c4088d74920a903160288025018a11bc0a68977017a251489f8968818b02f44a280c501b7070c0df852e818b02f4471803512f2173c0628add15c62b9c32b83d4818b014423780bd11c6128401a85cf018a2bdc56f8b010cae4242062c9790e4e4f8c8e695332a1220d437d85a110da2a8c375822b12650146062802500a2048c0d981a3035602f406d85d3006a60e4a8b8585288e17b42df81df02222d741ff843b0ef625642258709087a26aa062c5850ba603141fe80bd004a014458583ff102e00d4a8b81b30356511ca42843b045208e462382e308c6130a062c02500a2036c06281df0be903160288585036606ac01a94472efa17b2028c051017a174c0628137197e0d4c1d1413780a203140129645006a0b8c9fc804a818b014401a8025018a5914171813706e23c0405e80db1d9217b42df825103be28447068cfa84a3014401a8ec90bda16fc012964505c604dc1b88f01017a036c0ef8e0d0a3e2bfc12840c5826e00d40289839017a036c01284911d922f7c13d874318060cec0628354867700d40288025026e12447648bdf0e861a54a2380db290a1e7411c98391e0202f41308a5d0c8a4fac0ef84811b16475c06b8441109225647b28ef10c4a3e4213dc03504f6311c447427b806a60e42c088b30ccd04de1d08051804a09ec028849d0e0a1c5460880bd026d09ee012833b04f6160431c427b804a54e419d80bd01b6174c01a98392a2e58442c281df24f617b41b0849b0e0a0bbc13d93f7112e0ddc1ff847086ef00d450880bd2b8e094213dc0350bda16fc8ee80bd066209ec0d08897115e13ac26142ef85de08e213dc0350bda16fc8ee9517017a0cc40d0827b09d614a21b0c0bd01b6009401a849117be1d0c197837c86771adc012868501b6160433186b90e7600d4a2395170d4a0bbe544878e818b4ea418540bd81b600d405e8305027e161481040bd81b600d405e8239060e2f6c38187051f9a0734c1c80250ba64e3c06283f707fe025c0478629027617d422583610935031601a983901b602f411c8fcd271e0c1c5ed8705039a00941b080c5027642fc93593a6818b036c01a80bd04720c1cc1c8fcd271e0d840258bdb0e0e1c1491f80250ba60fcc28b93ff0b0a077c2f68b5d06ee556c24d40bd8456174c05e83ff006a60e406d80c51aa258442c2878e818b174c05e83f306ae145c1fc817f05b200d410e80db004a11f42e796110b0a077c13c8287290a17b459580c52ab630d4005877d105e1fcc41640c5873a121c1d140bd806a60e406d80250ba6031405e8585290a08ac3c7848103be0694ab9854d02760ff4ab182790746300c7f08b2a81cb00d418393f90c0102f62e980bd018b00d4a238583190902f601a8a65029e036c2e98229035a069405e80b92ae6273c5a883fd012e09e431880352a2e3e7c11494ab03660094a9c8b2b0882161400580250ba60f3c072805108de0174062882881cb00d4c1c8667067606d407241dba85e3c947a585571e8d036e0128071810a00d40c883691485009601a80250b0a52148ee807101d200d453a885680e300940c880353072174c04285851486614c1ab823901d20e6c9fd80db079e4a0c009844d075900962e9803503b61614a4285ed2a2e16fc0388025060e3f3417783fd07f234d4b4f804a85df076c01283071f9a00d42c294852a2e17b42df80710a8634d4237804a81330ba44e64025806a58442c294852a2e17b42df807103b608ac04c83af050e0a241408aa90a6e174c01a83fd07f20bbc2e2895b004a25721d7c099006a58442c294852a2e17b42df807103be60e48ee81db0ba61adc1d7856107fa34d4753804b065e2fb22b0c0990a8700d42c294852a2e17b42df80710a6f0e8c69a43af806a1614a4295170bda16fc03880990d6e077cae7804b1a6903d6180832f065a1eda04cc0350b0a5214a8b85ed0b7e01c40ef80db0ba634d438e839b01322e02038c3af050200d42c28287180e0a242f685bf30724774b0881db01b611bc65a84450e763f3481283310a3e06840d181a501ea429c0389373195630d45178c14875f00d40ed85d3079e14dc1838fcd039a077c1d78543173a012c37983f920563c2c6da80af2105150e0ed8537060e3f342e983af01b64dcc1ff83a1186a1bcc06290808a6f14dc1c280350b0a17b42df983923ba036c1ce8c9312b23c34a83908d1f6e4224b1989ab22fe3de229bc4c5026f00d477281370d6e1efc573452993f2130a268c41711d5132e294969889872844128c6b712b23a54548832915f2331c5e841db806a08e406d85d3006a076cb088585069260e4a8b94850bda4bc43c7848103be16fc06b814324f630d426891af2ae609ec12841db898600d426598391866545c1c280db2c2216140ef81db02861e3c24091d7017a035c26893f90ade55cc13d89590b61134601a95170b0a5844c1c878f2296475c06d84450ba62cacae78b510e02147c4ac93eb1b2238a477896250042))) (q (ReplayFast.packedGroup 6 0x16141d6845105ce452c2f24117822e11bc2e983cf022e09b41d682d90b9e49ec0aa81a525e2114c2f641a5804a0d2423e84870a661a749fc843882ab009461a95230692121c29981c318fd045e1d682d90b9e045c0aa8ee5034a0e5c56b8ae709c222046308af3184e0d5a0aac7f9022f00942e9954701d21adc90981a106a902b60c081ea806300c45ab81a722f2045c1c283fb00624dcc071958b07de40fc13080ad1d6a422c6dd90591ffe05547be40adab160984018903f07de038c1fd80ad07e21b8c7468ffd1fd23e2c7b182631dd90fc6758908920aa3edc7bc8f0d04c7098c86b415582aa037407f41a781c6069c7898eb716ae0fec9b9958b1f7a09846de83f1020a3dfc13c85a687e3069c75b8dbd00463ef4ac582611e262d5c1fd8e590ab20fc473e8c9904c63dfa0d3cb5707f600c49b980e32b16162c13086d12b9e49ec2ac83850a6a1bdc0d386f3211d069e31985770dfe11cc0d38e7f048239a237fcfb72c663c3237bcf7908e639da29ac8450de614d437b8e768a6b31bc31985350dba1a6c7db46f79eb23dc46b9874b21ad1bce36e90888de33ad483e908f1b7620c47dd46d196ae0fec9b985a68d8b049c26340ff804603fc3bb935c8d6b1ac403e86b4834b02f40d246b58bba11a2358c5dd0add1a962ee868c8d1708741d640898112088a2cfc63914350c762cf868a8187030c18e40998186026234bc0c311510bbe06182ee84a7030c129468f818659f2229c0c308a50cee061833a8d1b030c508468b8186316233dc0c3146119d606187ea8ca3030c429464581862f2a156c0c3055918e6061966a853b030c14e462981865e2a30cc0c310b112e606184b88c2f030c55646018186185a2e3c0c30b8d0f8e06183e28bdb030c3ca45e581861e3a2e2c0c313d1170e06187488b83030ca2a45bf818659622dec0c30ce916de0618bce8b6b030ca8d45b181864a622cfc0c3254116060618b4e8afb030c3a1456f818615f22b0c0c314b5155e0618b268a93030c53145438186273229bc0c316e514a60618b0689e3030c4c844eb81862d0a272c0c3140d13660618a268987030c51142e581860b92251c0c3134d12760618b968937030c5ca449181862d8a240c0c3143111c606189bc88d3030c4ae446381862e4222ec0c3163108b6061822c843f030c10f444d8186291a225c0c3143d110606189de887b030c5c6443b81862a6a201c0c316750ffe0618b4a87fb0e642c8803b1a6e16a21fcd0cd053d0fde0058fe10c550f4e1e99072867b3bfc19e4339802e2faa16fcf53042242aa166c30f14b2362a11cd87d174500d601a8f9f0471039619c85d308a200940728a2c834b49ec0d282e30ba60094aa38c61173106960d282cd0b7e0b7a1a0d4ab04510b3617181910ba6114401284032a8e144c63086b708b20b345d291911f7d069617185d3004a00d41fb83ff0a9615240d2870721e63184229423f88de02f2034c0690ff907e613090c080b307e47c58213006e3b8401d8c2f21d20f3c1f6927b1f5a0e1402c808d1cfe55443b2875b103507e60fc8f8b282a39fc0c5834083f3173c363412f8a2a48d202dc05b2e1a02a4097408980760222097c131025e1ee2044c5b300ae008402793ef0eae1d6c8818841011208fc0fc43af87f607aa129cecf0c2a030411483572bae19d4377806f241600740f1857104a6623a1d6c0c304710c7e89f85f3063d0df603f83cf06f90e5e061897886ff5404507437d813a07aa1bbc88516610dc64ad84a312ad0dbe33d8540822b00cc08a41578c32055a167d5db059d0d8601a89fe86b300d45214347926a0272025c03500950cee3fd8024867300d4a2342e7806a545a171c55100490b2662b8024857730ec012429d8ef226fa13dc5671509021e17b808684eb009498342498492623a128c0250ea106a617386fe82930bdc3f741378de212aa091d737213d0446af9800b072e44ba062cc9f2e3102f6358802480a3108c4e880c500a216844f087390d0a1ae2028c0bd018a551c4a78c1b13b61b044eb8725063604cc3c289970846044439c8051138a523490988270346218434688012666260c30a835709b20ed41f697190ca104464e889d713c212cc84140c5817a306c4ed842313a2275c25e89e10b4203142a284f72111031605e8c1b13b60834900894f30fa25a205ec42313a2275c048834516ae002a028ca03129e52344e284270a2653dc4ed4025818a014401280bd0ba60444091851f08de00d425f804b0b0a05241ce948523ba0cbc234412382220314028802508de00d425f9517017a048c4ac85850b863f8440b9462824700d425f804b073a121c9fc89aa82230314028802508de00d425f804b017a11f42e983f90736048c4ac90891b6e3edc088908c824700d42c185ed23ba52141fc82bb2a2e139414e8441065e06a2062d27b00a2031423784a1017a00942e980350b9e048c61a835f090e070c5088725026e2a3419c92570142262c54191f10a3e2564c0b4137806a0144062846f0246009461a84870386284409b82310591070e0058c2d17d2117413a4137801601440128123186a121c062846f006a545c05e85cf00fa06fc0f588170e362c2c1bf862b06ae2844392924d1315048e05e8347006a27bc06280510942174c2e7812307e60ffc0f58137288a17fc2fe836f06ae) (q (ReplayFast.packedGroup 6 0x2b34a7387fc8373196c2588501038e224c41b8875019a58244b285010cb612c40e38893106e056e40c8479084e098434a866b1d6e2bec0898539211a421c26684c70d2204a49868acd29ce08ac3fe41398cb6098434a814f01fa044cbd88eb6819b0aa410540bf8a1602fa058c0cd002e04e40ad89d7016203344cb80e50cae26a20adc0b1019a265cb8380e50cd6185c849413982b6005c05880cd132e039433589a90fda195c05880cd132e039409c866b033f1774849415b816203344cb80e5135215743468a550e5606fc1158aaf1316177403e924c819b128c0cf80b1037226a42608739019a15740e2894906ca31ec91487db01221e0c3e8955f064a13bc4cf89a30c3e44d43608b4102b613e42eb855e8373128c34a80b10cd603342ae894906ca267ca2e92290cc214345a0908d0a26268a090c677094e51fa066c19f070a157419080b1019a10342118e9f135251744cf89a1024221f44ca8253075903364ce872910e6053c0cf83850aba071405584a30bfa2204a8a85db0fb61f643b8880b10c247f40668c0e833f067c4d481b901625bac0e48999094615744ce836523c507260dc84a30e6615740588c1b133e25241b289a30a1a31ec0998b4126c21f6c2308bae8373267c2ae84a3038a02444398698833f128c399855d10e654543eb87d910ea21844cc85a11b2e32b437e8aaf0d2a516c25986a08163258c05884a2801b0cdc0cf83b1001a44443ff87e10f0e10bc1a6419f88661f841a6842d085645320a3c79f023f07ec10b40b18bba02c40128fff05ea265c2ae811f0162581401289a5016217747ff8731038e19aca2990932382496c1158b04823f269408f81470a021a5a0a3c731038e47048f4925b0392296208fccc7134902c64d280b1046202c408f89a48273044c2cf411f8be60b92058c13905ca26940cf856105b20c0c2ab86c32c26100c393811f01620cbc1158529028e0ffc27987cd2419051e1728c750e1a1a3428096fd135245f425096c30d6504e608f80b105b226942ee8ce5027247a4277814714ae0c348f78a50828f067c18189a505b204e496081472c062c8a0a3c22b033d04e608f89a505b217740cf82a3060615a4361974b0ae5047e0cf89a5038e0b941518303023e08ac22740b1833e0b644d280b105ca0c6415185fd060615a43618fcf0a0215ca058c9a5038e04e4058856114a617f40a384ef1929051e4d28561061a177463e91ec8163269416c80b1028e4b0459e4147934a02c439881c70bfa02acb39814700e6266c4d28141033e0cb40128517030a06e41d285dd197906e627385ad0811051e05889a5038e06c2058c19f0606269416c855709d602c4280868c81631c9c05586c3038e1504b4a9209106608448a180b1045614a209cc9a5038e067c16c81b9028e155c27583ff0d8604e40558727263e13cc67288332d2a08449704147934a051c4388b3e828f17f40f389a50e62071c41d81470a81079e4328c12839308ac51e41b985b20c0c2b0978514ad067e16c89a5132e4b8c3ed883b033e3cb439a89a4833f067c25182d9134a265c97187d510da1f6c41d81c927c612840dc419f85b226944cb8309033e181466085011369067e16c899725c61f6c41d81c9075a128c34396a127c60afc250965f1d11001636181310626001414a8293033e522a002c6c3062610d400287cf0522326a02dc5930076015c010805a83731adc3269128834f0c0caed4005837e00120aac6092d41050e360861c826f1a54a2d84a7214904865cf89990846267208fc56919b2154a072c0170aa204dc35686870d021dbc3cd8d6b204a130493d85bb094213bc07283cf0a2614642228d59149a137408f89e72089047e6ac8a4d060209e408f81631dd202bc73540e58aa204dc35686810ede1e6c6b59025098249ec2dd85ef0122048407241378ede1e6c2a88d6b098249ec0ea87410b760d8409b860b0d660a1c2c494210c125104b05961d0456048c2e3800f002610341ee83810256050c4f19133078e106a0a1c51903ce25ac4f381631cf23aa40dc8e6c826f1e6c3a0870f0d66045e1438cf481d34f4401d974e81cb247c55e800a817f19aca2d90a88147174c8454035887601f4116402984f207841238443077a623a00bc017005208fc19d4029804a005c3cd802901d249ec6308035075900a693d8025002e1e6c01483ad017e30d401ac0250f36174c0a1836a80530b9c01280170f361614136845105dd005e01285cf05b200d4171832f0ede13bc3068c930ba607ac1f997070a26005c0c88301005203d42468360805330d422d81370e4a4ce444588610c4617dc2fe841d071629cc11c8ada802f009401a82e3065a0b9c3b785d30a2600a4042801719260e7200bd00f04d2005400b8c4c805300d422880250ba61dbc28982bb088a0b8c164838508de5c1c1f983cf1926002c30681eb081a028c13081130fda18ac3f1868d0e56196401440a3804a00d43b785d307e60d5c1718359150e114428982bb088a0b242378c9300165c1c173832f0b0a4fe41b085a50ef618ac349871d01461a344c5809f0bfe2abc52a92b70ae500d608b823f01ca09b401a40e5810a045c15d82d90b9e05541a193730b06324c15981eb08a2039417c84451cb226ac2e1873d00fa25c20aac11705760e741368154834b1c6ca6387c482ab) (ReplayFast.packedGroup 6 0x25dc2e985db00f225ec0728739075a25a43f389710d320b644dc82f1016252642dd8c3312e604bc5fc951d12e901e61e7800912ee174c2ed8079019e02c43cd896905e23ffa067c0790d2a0f3c00489770ba6176c041879b12d21f9c7ff89b9010e42ccb6e886712de1f5c300887512d6108c4b9812112e1021eb0395ee80f3020c16c807901620c1c4b487e70d3225c203cc5db04c2196403c896928ae0cfa03cc2d90bb61c94115830312c2259c58f93408013021c0418009010201e40e38731079e2bac2ed83d52aaa472c2fe85fb0bf208ac4b783cf15d625a4b71869b07b615dc44d889d0106133c4b886530f0e4e043ff834507620f92043c083001202040e389610bfe5552004c0090212021c1d680830bbe229c450889f038e13d42829609019e32541ea883505b647a405880a50bf617e42bb87a105d23f340a389930c9e1e22084c0090212177c0419275045606e44ea4109879e18540f5959b001b00bc04d40098106071c1e7889b15d6176c27a9273106e20d44b0881d10060fac1f383a502120e14094840d00120d7c1b4897318ca0f54aaa8199014a029c2bf86fd0bf617e4242876900060032094c083038e13d441c88610bb61cc4890896e82130f3c57585db0106071c27a883510060f9c1d283eb1066201c93989610a7200944b5835712de44dc60783911a71021e1be8083810e052410680850252020c0fb82330266316c8d3408782121634043808303ee109c214948d04d5021e0a4823b0ade0834042808303ee08cc0ad808718f5056e0428233041a0bdc04181f704760c6c09486e8829303dc2914129810607dc04284fd046503de358856f0e4a021411982ff010607dc27e92d11116218407b40838212020c289876f0ade04240418c1b084217f404282330a460bfc358820d0636549a041c52302120214119809101060394094823b01621b5ca214083810a08cc048850f0a461ac4041858d05fe15bc10683ad06362914b8081490fb61f54210880510da0d5c66e83a508ea0fa2094c08504660244287809d0a461ac42e9808305fe38b4180822b0ce90426042823304de148c118856e810b042411581f102121cec042826f2d7a04a433a41098a46042405882fb010a056c10641f1821202c4042826f047603342c641298a02163207bc89104560aba042c0f7010a0394084866b0b1a02c411d86590e8207c42b787252402174c04885db0a161b94854851503ee104c210842304d6204c39f40f7810a0394084866b016208ec32c856f03221dbc28c96b1012102162c681090162083417881f1010a03dc32f812903ee13dc6bd864917761812094c515021203dc5db812883e31b0c25481f103cf0c0c3cd410983f6083429182f50212056e0ad858c821307ec0f38109042e280c105421783f6190ca9c820a821315bc10b84210bfa07ec106852305ea1ac4084421783ce07ec106852305ea0eb42b78c1b22d60d5c900861503ee1c1439c823b042e50243ea886d081e163210bc6432906460474441fb9f9a08ec183856f0a461ac411582af0bfe1e6c137858d09621404a2241f1810a16320f3c1e703f61e6c048858d0a46083417a81f1010a12a2105c0f70b1907ee18284a9060e0b64048858d03e31b0c29183ad041a15bc2ef850b057a3f3c0f685f70bfa627421041e78ade024413787310a46177c2c684ff037208347e6823b0cae12c4903853b0df620d44368b8883730bd4b8741298476021425486c3016208342b785230bba1ed207bc0f70d62148a07bc26b010a12a409480f70e7215bc90080910a16478444687d1254a07dc28a80a281ef021425486c302520834188856f0e4a08ec32b86770dce2224441887507b2048499a85fd0bfe190c1eb842104a60aba042c129041a15bc29185dd02b6073c07b84ef0a1613dc04881f716d2320499381b9025e600418291b5016202145ee865f0c7a424a0dcc56f01ee142c04884ef041a04a4291815b039e1774501823b0cae06e4a9c8642837315bc19985a107ae12ec2a540f7841a04a40ad81b90b76083409483ad02b606e439c81cf04d603dc0fb851523da600499385cb236a089c20840f78a4615bc2ee842901ed06e62b785230bba04a4106823b0cae07c43248b830c85056e5fb826e8253083417a852281ef15bc3928c73041901c603885191885033632d86950a7204a406680f70892452413082650ea503de0668129096214e434a84c701ee098433587e4827319e44d640cd8272196c0dc81fb106a20e44368861019a11a4b548944819b1a5432d84b102520984335815b037207ec41b80cd29ae206421381e70a0211da0f3c53901ee13540f385172119079e0128091211a424c26b83d2819b196c25881b903f620dc43a80cd2212079a0adc69504c219ac09480f709621cb429c865b02b6079c154820b10f620ec280853a83f7071cb6f41e784aa11c4280960912c9056e98690f1099a0e6c1fb41298962196c280815b0eea224c41b8833107e206443a88070fba11e4066842703ce04a43ef820c825314e434a87df135a11043488129261a43c41af84cd181e539c4ea41e78d2a12c429c84c70cb60984335908682b7056c0dcc5010cb612c4396856f0a7620d441c886d10c25aa4291415b8cb612c428081c7112620dc43a80cd0372056c23841c9a1e21a44094930d099a))))) (q (q (q (ReplayFast.packedGroup 6 0x26604c84c680a30074180802f03ca159c181870100be1b6c196935b101a02dc0188051013a0f3c058808102de42b405f876f09de0d2c16c80730d1a1c942ee821b0f4a222c37692d10cb22f3205fc0b1098e147c4ac9539063a2b642ee8ec6816f02dc00e8301020502de028801d06020c0c05b832d05c20c84017870103ca562c474856713ae5e1c075851109260e1a05bc01d06020c0c1968051016200c4264802f0e02079402f88e92a72158c2b3923115b25e5c2524051803a0c04335401d80a2581409f81cd0f365af40f7822b0e060b5429080630ada1b84071802f2a76328c3fb824b07f6312c00e801b073a30d42668ee523650146115879b05c21bd401796ab0db640fc16a92510e1a1c0c38786cb2b7e0cc40d182a504b6338405b8ee512be28940418071198e014205bc79b19ee4f4a015c00b158a028c1078e730056076a055d7c102c5028e3789092810319ac3f64051864201cc1cb808300122584048808112ee014439580a3128a02ac16c83010162196448e829912e902ae4b080810f3625da051c13f0606428c0c34081810602a41cb85ff038e5a6c3b590cf228620e4110931f18ee07b44ba96d7128901c61cb80830d1a01c4040846900fa0bfc05180ab08961b04a408133088255f4072878309b222348c540ab81460e5c040846905fe020c03e80710012024428991350fb655dc3b7844081470e5c0408469010617cc261409987660da4aea841d087e0d4460e408180e20e5c04084c3013230f422040998102026439d8fcd0162028c36196bd0a85028e346865f072e0bec2618083038e01c48bb85b7095e311c22d4099839a020426187270106071c038868d072e002404884d91126033432b8833106a02c48a1886d060e028c04c833104561c0c2789561015207b411086fb01a22e22051c68d09b2033405883070cae020c0e38e330d821b0c22585430a2e069c3fb80b72021020600480912e0e002404880710d1a0e5c04186450882291417a87db0faa202c436808108961b043bf96eb09b1020617a80910a321a340418c1b09ca02acb7584d928ce1dfc2a186fb245647b2038c68d00120244286850108d2130cb75868d0a1a11a427b844b0282140426184ef072e0024048808309b201c4aa392010ede12ec38287030c8a110424084e905ea035422482a10b6901c63468501098613dc225850d08d2116c038874103ce5bd4ab384c9016254e431440718d1a136425980830012024428084c309ee112c60d84e50cae1c8c055850d08d2050427783970c8a110417a9217055601cc2388c7908ca4b3c90280b106121ef483a932700e219ea004c0830012028c26181c7072e02040dc8c65088202a411584f08147020c004839701020f3c2e985e30146136439180bf08d202740df850f241e4be417f8e2d0a86112c346916d0cae222ca1e8e650f4a18e413e8c411d2502fe00480a309b20e5c2f180830102032405f844b09f61b04812865717122224446881d0fa2201406784812896116c21193f509c9033e33b84a72d69032600480a309b20e5c2f180830c8a110452282f50faa21b485d868c814700241cb85e30106020407283ad0c8a110452282f50fb61f543b887a124ee08641a784e480f31c9428782ff16c2219444691e480a325dc4b480e512f50026041837d0012020c03c80810bbe033c39580ad01460424064805113a2168408f96d880a3020c00480790102177c06780ad01460324084872b00a2304c08fc9d710ba21b443288050a16195cabc83e713b60e9467740518106002403c80810bbe033c05680a3019204240e783cf027e0eb42fb85fd13aa030402881bb03d60f2434f82530255032615b83ad043a1cac04195770fb2218431186210bf216840e287db0faa1dc43d080c90196000c05280a7009e1d5c881811e8213177c3bc89dd05ea0422051c0ad010626e405189c1038a1a644e340a3801201e406780ad0e56177c041808101461de4bdc89dc8147028c04180790102177c05681cf13720f3c2e981eb1ffe0604184908b0a9e51d428584fb0e0611ec62e8a0c8147020c03c85df019e02b44dc8313075a0f3c2e986c3025e1a540408129079606d41ab81eb1ffe142c36480a2825f1cac04185fd110204e425b412980f20f3c2e985df1f7502b606780790bbe002405680bf025208ac4c741298106336444889cb10b64914b6b40bf879e174c34a879b0a2a0c1c05f9024815b01e400480ad143a1d04115898d19b25af44e440ad879e174c06780790bbe020c040800909f608ac09496ad014602b47ff41298d821cac2ef898f062e17fc66c9163096e272c17d8679016246e44dd40cf8106002403c80cf028e0b6409780790012033c0a381290e4a0b6403c85df010602042dd815b0292276c4eb89d909f6598c214888d232e1dc40cb818f0195056e39c8c908253002403c80cf028e0b642ef8128828f08ac181881101ca06744c740cf80f20024067822b2c0a20440f38a24819f01e42ef83cf019e02c417d8146825f27840e2812e8293177c04181c525fa1a6450641478ba63ffa067c0790106033c4f081c505ea04be34c8a12819f0f3c2e980790bbe033c7ff41298ef22774084c8210c3d033e1e785d300f20eb42ef800905ea3f1c4ee94990e7216ec61989d713b204bc5fc951d13b501e60048083079e) (ReplayFast.packedGroup 6 0xa1c616869b2a45017693d80ab022202c4142828701ba09e400b95f300b9044693d8111044a02ac11580dd006a1a541308c35012a0c3c18481cf200e2fca0a6c24708860804c474111a4f603ce08880dc81570374055927b2f820374055927b006a03cc2d08f9f0456037401a8695002e49fc6d68c530b8103ce93d80ab01ba5f0400b908e81bb08ac01a869506f2058c00b8fba815700d434a84cd006a1a5400b822b01ba03cc22c81631f2a02ac5cc97b301c6061c37040f3806a05340798ffc829b08ac01a869501ee0534bd282e910dd053601a86950456037407b8125039e077c11281fd17e617d42644125a7d6581c17640f7a4f6548a06ec0350162037407982fb1ff903ce2d0807081bb00d434a80170d3a55140b18f948157089401a869516b22e64bd981fd1baa073c8c18c01099102569bb8035a4f6025405583ad006a0374017956328321f140ba81812dd204cc04a80dd01c602acab180350d6e0eb401794190f8a060407981750a56128430d8073098a1a3450787250bea06ec0d7858c81e72ffca7c8e9881bb04cc6308133186a03dc04a83ad024a089c07980ab006a04cc00b85bd1b5e548c15b82bf058e06748208a7501ba4554616963d0f6221a44268489001503de09280f3015604cc00b875118a603dc0ce80b1050e017602e800a824b044409940f3812a02ac1d680350266005c9fb94150ac65064079817d1a8503ce9fb8565050a02c4a0a9379236a5a84187871f02e241b4a2c8a2104ce049204ac0ab006a04cc39d832d012a03cc3859415006656fc0a68c3511c21aa20d3c301016103ce04a80350e76039419e4095a4f603cc05580350e7604cc00b95630b120a1ca208013034e11fc7d090c1012a350c161965d0b2e48c20d3c0f301560a1c0588133033b36bc82082652a45044600b942f022204bc10881ea81e700d4055873b0d661a040a695bf0d6e0cb4099822b01e602c40678953135e238424a82c5243a207ca91801701ea3adc75082671ba2084473840f584e65e52079c22b006a1cec3598683029a04cc0f08fd907ba00d47e680ab06020534adf94190e7604cc00b80150e36080c6a185cd01ea0efc49e40cf819e5162055d27b026600d4055960501e61bd40e883cf2f8204ba079c03501561cec19881a32d7e06840728133002e2d6c0c78199033a1624356822b2c4e03cc00881e5034e2de479580c4834f005c12884050121067609980350156063c39d80e527a5066e84982131a9d066600b8df8815704cc055927b2a3e005c0cd8199211d03b600b80ec8337547c26e81970333084c0f54197802e36ea0c7c017078a363c10983931b8902ae01a8133005e02ac35b9421146e3182055c3ad006a04cc0188c3501560d2437a86e12dd61312055c133006230d4a8f83ad002e123c0c780ab0dea08940878bf50569063e00b8dbb09ba423a075cd1501d505f67cf834082d3354ca2c8265024901463878715050e09e40f0857124f6192c1bd8c34806b00d4028813585ea2782028c01700a204d426c416185ea177424e4051806a04cc16c84d900a2020c4f091e31411014601a83ad25e2014426c8133002e177493d927e81ef09e415f8c1880a300d41d680512a720d240838e1480a30b6401a8133132a03dc3e183050b7a014207bc6430b820eb44f08733038a478c33883cb0faa3e7c3d08214810b00bca9c834900c618dc1fc405186be314c2e0864300a20f2a01ac22b006a01c404280f707c208c411740f7810a00d403889930bfe02a454c8731038e496c6688540810b00d40388993010a28949809256806b05a407b845d006a10ec11681bf01521e6c16c924b0ed61db40d4913d0a6e1a8c058868d0a1a058207bc16901ee264c2ff80a9256e257a0b7c6a3016105a6b8380be82b7583c0cd4149802e3b9c0a08fd4828f005c6ae8ecb1cda05061d6821d0b22168a09cc279016104ce0b180171b76423c7888fbb007604cc9e4828d051e3df451a8eb50046013c3b088511e46424c0be851c8267005c6dd8f1100761e4c86f875f10963c8c849941510363ad2097c0171b76002c84780af1e2104a6b0284cc823f1a3488c832882130b7c73140ef8c860f2c0d885c080c3026c04e80611f0103ae14580b081a3084c746400d80ca003205fc0090121028605081810062038cab180bf082a409205fc01d005e07942b380a12ac602fcbb382590162038cbcb40cf94fa354a034d219073a106403440cd81621e2c4bf85b10be2495c13b40c98e9a122c1a340bf814206040179563065e00740e681e50ace02dc06480bf093202c4050802f2ac600740e68181045607942b3832f016e032405f84a1019a121c067878b12fe16c42f892572e0e09da067c03101c6007420a9459073a08f2066c0a126b600bcab1801d01c600c40e6818103ca159c19780b7019202fc04785f517a615940b48b7f1742006c24f870d09d21e6205fc1810062038c3a68347091602fa064c1cd0062038c88483f90542017c032870d0e2a47fc3a780bf9d32409205bcc190f22480453440a1839a02c4071801d17b61c14381802f03ca508411585671a2a328c5f380ef00be4892028c7250bba028200ec01d06061c6c028802f2535014600e83030602014417086f5016e1cecbb395bf2832095c16b40b7aac60072028c01d0602014418182e10d75)) (q (ReplayFast.packedGroup 6 0xc1cac5802f06060cbc00681cd002e311ca0c9767204a3064030809b02ca4e1c4d98069017d026e2a688c91d31018605891bd017e0f3c28b8bf9149a35647358d9b015e03d4158402f860e0cbc00680170456562ca208589001e004c017866b188e13040aa939f0256171c08b884f189e4f5402f8be300d2146a02fc017081621dc048402fa70a00d2006c22b001a0e1401a86950142559c3a084cc801b038c01881cd024a1a7c397802f001a0284ab3809b0e6e018438187070e82017c099874721e65c7c6158382824b0f3c00e935101c600c400b80a1060e002c0978ac50862083c7398d6d1daa3d1c665964282234bc41cd840a81e75cdc2cd40ef80e2140c33e8082819f033c06ec07d0105033e067895b075a014426084bb0b320c6c4aa894f12ae017406a40cf894254044a740858002087400b80852b160b3418786031ffa033c7168de70bce387a067c071010a0c3c3018ffd059a562c10e85dd002e34ca042c607019e3ff406e808501d23a32042c0cf1b163ff40ef805d000201441c2801703ae021406e86951d1a5054638822509a615dc0a091b6819f078402e8051070a0b6414393f7019e27cc07786950d6e1284038811101e6283c18f8a6a82231a541bf80f38bba19740a340ef83c209e40a6805d0109033e0f08279029a0a1c16c826100ba000404286b7094201c40428695002e1774067826f12b6283c03e80fb1be635343128e08819f020ca8092c1198e29aa042c94b0c8617046638bc480bb017406780ef010a033c07780e900a2374c0928ffd01ba3a32074c247071e080420f40dd9b1600040288385043a005c48980e901ba3bd2077c051019e374c02e8385043a02c41879259194205c2067c051019e562c1dd8994819f00040288385002e033c143827921a61eac2e085dd1c49033e0ef800100a20e1410e8017019e434c2609115282a40fc43f93eb1ffa362c7468913074603a43e380dd8d6a379a067c0170f56170409285dd1c5901760288385043a16240f181e121a602c41878171132a45fc73d83f8803f033c113860f0c2a037472f801f049251cc02e401f9cbe033c0288385043a02c40f282cd061e180c92c801f1ffa3a340b882650c7e03a476c40dd819e089c0008051070a087400b858903c60784058830f02e2134c8728242819f089c00080b9802e5e8202ec31b0f5603ba015c21d01b90006017802b013a1c04028805d02c200c400b839d080203cc0d2971f04560002015c16106ae08ac028805d02fa033c0bb816b003600bc0798181022200c40718073002e1de40d480b90706531c1e7808f0a2e158c2b5844522e209840c78809044a211c015418f8ac645c42b5805d005e40fc0878b6d036d05f60b0811100ba00bc0be818e835312fca9c80ee831f00c42508051002e0e74200869f0d9a1cbc05c91af190e2ad4a9c829c82fb058402e8031005e014400b84bb073a100405c41718d7e3ff46c58e8d004609cc0748ef682c3044402e8031005e0144032880d001a0f3c1fa817102c21a54097822b14d2018a0b8c3cf09821dbc9008705244a018c097416180ba00c400683cf005e04bc028839d00ca20341158171313643345598bd302c22b120b8c22b00ba00c400683cf025e01440888063097e05f40f086a500a20174018802f097e05c400683f5101a053c03280e3070a063c74c8ec505e640fc595418f8892061c357863d05ba1ab472f84de830f002c26a882882fb038c058942100da5e5c0bac449108d05c602e8031001a00bc1fa8051073a203408880e3082e10641b68369076a3e7c1db95d721963d7c8c0920b028a50841c48e5900d9051618289188223017410e803101bb03746bf40f380a212ec0d285190171037600b800b1f763b842f38fb8819f00c41ce40b98d3e1b3439794c70c6102ae0288d7f070a087400b8fa51dce3f542bc8c490699017602883a301c601747da8e7f017e020c038858b0bd60fec10383571f6e0d7c23389d71962280202ec0e3005e0174055958b0172033c35b861321ea043c3e295e50451033e2f580730456190c2e0805107420d5c1af83cb23921de418d80c9aa8e02fa05cc0ab2b16162c02e802f002e51d41238e5f0c6214ac37083f907f60a042d340ab8746014202ec05100ba0e8a042c27902990176ab182d9045600bc039858b0bd6562cae7814d0d6e190c2e0835707964cec77289e080a300d4028805d010a558c772408580a203740428d7f1f6a0e541cc927b1f450216115805d010a09e4ac5810701e50216115805d00a200d434a80dd002e02140f08287029a018c0804085806a1a54058958b070e3854863405d81ba014402e8c6080c717742e0405d81ba014402e917924f6063a02ec05101ba01746bf8fb507323ee202ec051006a3e3c00b810104260f0c071802f01ba1afc05881e10dbe0d6c6d1405181560174028818102ea0214115827903c20534017861b050e0ae401880350d2a037403180b90036032411287190991032602e8f9f0692407c24387588173005c6d681450dba2882031c02f0172023c031852b0bca0324c1e405184560174017808501ba1bd4380809d0f8a3e7c100861900a1021602e8031045600d434a80dd016202ac15c9563019e0214863952280bb044406e803500ba168493d869504560ab4a91411181ba00d402e927b0156) (q (ReplayFast.packedGroup 6 0x8dc92b8a3e8127030c2a482ff043501562ee8070809b147c02a986a807f003401f804d12b501e62ff83170e4a1b0c3d792ba809b00344aa800d009a01e43cd8301129901e607280170cd6044ca2d819f0b3d0136b5680e5001a005c15b80790cd6516c18696e7009901e6072822b001a1e6c143804d00f2056c52440798bba005c32b9092809b0034234403f807e01c4b07807701ca0bfc00680170e4a1774041807d30fa01e4907804d01261e6c180828713920a6404e8b6b0cae3992049c0b1022603f450d404d81ca000c00680910ede144c026811e80ef06fc041403f8eba00fa034d3ed00ab589cae2404d801a005c02680551be6353470d8e612be202bc1f78e3e80ab0cb411580170e360b8400e93510e02203418688e904f2078442f812a809b005c6c58e2d1dea3ff401880af1fc500fe00184a1204a01c406e85dd0e4a143417f821b0f461e9c3d2881d0f06222c0af815d19ba1bac50b8461032a1be42414003801a128425d8003045600ba001c4bb097e128405f808300e24094001803f140a0264c3e8a1c807f01c4041807d0eba06c2001c08300fa01c492b87310a06132c0ac8769014e029400180fb070a08ac44f88a127dd00be4a384690106495c4ad4027801a02fc03084a114d201a200cc0a500ee1de427780cb005e433c41c87d90a7a29142ee849a802b00340f080bf0052145c1d68051097e0054222806f1d86354411480c50ae207fc00c8695004e00340f080bf0052145c1d68051097e0054222806f1d86354411480c50ae207fc00c85af0d2a0f3c1c292ef007e3ff46c58a330daa0234755403f8052098405f800d002e00fc09680ec807f0cd41d68051070a005c2c7803f03ba013483e87b31e2100be1d7802e809b0f3c1098575075e4e044fb86d51abd00fe2c783ad00a20e1410e80171efe15dc2d4884b21be4d3c76e82131bc5006634a800d075a01441c2801701423ffc6c58ffd1fde3bac2bd8140802b00341d68051097e1a5405f80290a2e005c2b5862f0ada526433186810c7609ec04994270412015400a8019074e0e0c2238717004e00fc02680df01423ffc7f38d8b1ffa388408c8eea814300344dc404da0be417436f8fea807f005c75480d11bad009e00683ad00a20e1410e8017004e00fc9a7879321be1d7c425804d1d6e3a347488ecb04263772026c0df0ab6331201fc017007e037c7778f170dbe3c52013c261001a0eb40288385029e005c013803f01fe362c6b286df1acd00fe00b804d1d19009e19a83ad00a208742ca934f007e437c0f4884b070a02847918eb7004e395a050cffd21ba03b2049c0290cc61a0400683ad00a212fc05f85170c7609ec317856b00de1a540ef8261070a08740a786311d3a035c1278093014215ec06681d901a60cd42ca934f21da175442140d3875a01441c280d31b5658cc6b840d3875a01441c281410c4a3dca066c0d3019a37ac1088ed281a735841088d3a819b03fc73440a1875a01441c28017014239b46b280ff1e09028600b908f075a01441c280170aee05040c94093802e04247bf90930aea09040b6406fa8e630ca014c00d03c202fc03083ad00a2128400b8407022200a49fb92ef01d255cc37782cf230237dc2f2822928e601a2014c1e1075a062c2a68029060a46042f2822928e602e4034c779178a018c1e5968d0b81018600683ad00a2005c0e7851908160e6c1a9958b173a33341428184805f0eb40288385002e35347308df31c7e15e40a0400d805e01847e6879b099a0184ab38703005e1e6c0068fcd04c2073400b838500d202840668189030606ec263941504fe11f4600848f091607bc02a806f27ae08ac10285af024a024c6bf80d30042084c7738fd51eba3f147d581d901c1034e00b8de51c3237f470d8e0f1c3a07642c891170c6615d419a939881270e1400b809301da034c34d85c51b76084c1d78d408127005c049812f025b04b470382131f0504be00b906504263912096c12d04260ebc6f896d51c7904b600b909b0f663c62049c017025e051c1b397490fea1d5409680931e39051e00b81472c66391c1099068828f005c78282131bd504be00b8f7f2e923dd41098e02824b362c7fe8125025e3dfcba48f60825f3ff46c58b212c665d2477541259eae382c7c38f8d03ba0084070c0e10ecd02d605a8fd681a7005c0cd40cd839a06ac09f822b125502860348061005e1e6c7e681df01421b1493640a180c201a40ef81e1005e1e6c0068fcd039a06240dd84c716ba0d74b8f406980c200bc00681cd002e06b40d98b851aa209fc4d88df880c308ac030802f001a0734250960517b61e6c3828069030600cc050823480d3005c0d5813d027e0a9410180cd1bed018601780350d2a2a4a017c307060600bc11588b4805f08ac017830701620c0c006801700c200d403480710b425bbc0844069806a005c0b1865901a63d52030c02f060e02c4006806902fe018405c80f5802e03d475b82671ba239c41088e78816f005c8dd8d7f2f4654dc49340a1ab1653141ce406180c20c1c181832f183254e424c80be80d30184183958b06060cbc00681cd00d202841f180b70e2a313c1528a9d0066314205bc647016d0286034800d060e073414f81b318a2026e01986a880d30034030802f09420c1cac58303002e1dbc06692c32162102c59b4061870a) (ReplayFast.packedGroup 6 0x12ec0e792010a32025c047878d0e06100409d8c5d09a20f32022c22b006e1304015804b008a01549008519012e023c38286c72bde4c4cc034055805625c402284c1006e012c01884bb005625b434f804d2bd2024a026c7630e5e00c45af808b00ca0f42022c09d098200dc115803100e612ec0158b0b072e25140228ad10aaa616ca40933b15ea306c5774045810205d41454037845601340228031097602741708b0b00aa00dc2898092806f01540268b0b05c20c2c0228031097600dc74c84470dea498202ac04d013a2c2c38d82e1008a00c426084bb00565eb41ce838306ae094c1fa95ef0c590136ab184bb03020114018817b1d3211240a78385030d01160158970806f09e4187402b80220142014c0250815009e18a867f07bd008e2fe90ee803f031c21b80d90e2100663d69564802b0e5caf789770a46094cab2941d12dd004600183ad002e0004008808503d6033c1098fba8023004400183ad0002005c1c284a1017e018400a801f004616243478027003213bc94e80292b1619bc50788631d0a26dc1138575016d00a60118003075a000405f80270032182428b80610d1e162400a8011002e077c14397151bee089c5d4886314ea0314c538ec306e646145bf40278046162400183ad000202fc9b8863d097e19bc22285170051008e0088003002a0eb400080bf002e008c02a83ad0a2e535c07581790172089411380f11249008e00c8015000635fc0088e7f00460eb40138d750d4a02aa013c0110006005473f8d7f075a000410e80170736162c01b835d2b16485413c8044803f004400180151cfe0eb400080bf00c2006401381df03c2007c2be91490172089411381272ea62ea4936814500563c9c4eb404580463b847dc81eb1e0e3eb4256859119d100ae794848b0bd203aa00fc003075a009c25f8001017e006428b84ef00c2020c3bc84a100560b64182805f003d00ae0158015002e4852015c003075a009c03784bf03c2077c00080bf0032145c0088609050e198c16e8a7516565c54c5386cf03fa0112013d58b00060eb400a802a8033000c1d68001017e005c02a401580060eb400080bf00c2020c0088017094200540148c510222101c0268027074a5afc43580a13049005600183ad000202fc0308083002208741c284ef002a02c403381710b125874b0581230031019e1d68001017e0184041801900bf54e427184c7020e182434394191d11006605898252c1216fa00ac003075a000405f851709de018404187790942077c0f0801505b20c14ae7954f09c6009c25f8019003f18448f484630d1a10f45e3849080331de45b28a1d0286130a00ac003075a000405f8011002e5c545c280190c12007caa7802728325afc114801523020e6c202401f83c2077c09f87d318be0514126824b059607f48c68373214d00660088003075a00045c2971503c2077c05f851700c203ac34780190342007c389887f16da07f40a2870f04be2364022cb7f06e63b0a00fc003075a0004aa7802700de29d433198a7045100660088003075a00045c2971503be02fc00b818325fe4f1409e954f008a009c1cd806f09b629d2008c003075a0004a0a8033003e02fc03080190022059c0b9817f00be2a042718027097e56fc1698067021655cc00a900b1599019e00b80b10d52019c12184d28023006404c801100060eb4000801f017e020c0198017094200a40888407004e0e94a8081f5014327542e485be8133000c1d68001003e02fc03080331502138c00c982500520a140859573120a2b3483680148033004400183ad0002007c05f801700320156014958b081500660bf8f8a8023000c1d68001003e02fc0308033282a0e1416c804d02e62a04271805f003201541128acd0d521b6483680151afe004404c82f50935026617a8b870cae19742ee814880bf030430a86d911d5015600f804d09de000c39384a1075a000405f80610ef214fc41c90cf1502138c0b982d9010600cc00c8225159a1aa436c906d002a448c4ea80712d165a3200ac003075a000405f80610106128401386950029006600183ad00020b640cc401580320052026c003075a000401482fb0161007e0198003075a000400f917f0b56017c04293eb230a015402695db00060eb400b95b305363f7c0888c0880ab0eb42d58001002e02146fb822522fe017c9f595db006631c42a3805480bf033c1d68001010a382a026c0170099015600b851f12b2013670b8fd10426033a01fc0a30aea338a008c0170169000e001803f0a72131c02a801d007e14e4001800d0e764094026832d060202643048055009a0c040068003007e14e400e873b204a0cb404c86ad002e138c14192610a3e0fbca208117002233b402f4099822602c4050958b0d6656fca0c8681014a147c0a582750131029674c841517ba2fe407a82250a610286089844905820b0c04c958b1d310266292851f09da0fb4423404d80aa00fc29c8003001a0264115804c8133015400192350132409439d801d002e0cc4adf941903420b541698bf90456589c2038a8116ae3a6204cc0550e7600fc29c8003001a1ab419881a32d7e026428f86092d5608ac02a801d002e589ca0a840716ae0dda04cd3ed2bb6571460296268127111c4234055807e0034250902504561d14a028501106a1e8402a8c250126026417f80ee8133)))) (q (q (ReplayFast.packedGroup 6 0x2fcaa3860680c3551c9f5405795fa5c62027c0110055007e3bc86ab0a460e5c027801f156d013e1cb801f0c8100ee3bc84a10c9a57bc4bb866514ea1af43678501137245da017c72b0bfe2b0a016c22b0039009e1158042804300741d6401f902a44945808abb15ee195c606401d808a0e140218083001201c400f801d12ee226c44e897b004e17fcb498057182d0076021801d010601c402187310072496c8e083211971007603885ff010602a405f8317144a1c942ee80212a7226ec33c8079139600740178a610a2e409450e86570d82054cabc402180e217743928083017e009450b867700f2272c00e8021005a256c5308517204a468c50e8657107900b603e924e804317740088025060204dc507401f808601c42ff80830152011439d8c47005a007c00886b90ce6008439285dd00f2272cb5e802fa56a256a010c08300e20b6419092c113ad007e16c869500e2020c1c2897312ee226c44e8039003e251418189670d860084013c50112e1008639885ff2d2645cc8e094130bae20cc41d9143004e322a00fc73101520c5c2848c77004245cc00f9694805b1cec0388043010602a40228385062e0cc45ed81bd005e25144bb889b113a1cc42848bd522ba00848b99695005a007e419813100f601d400f91a8805f1cec5ed8321007600bc1b889d680771cec00886b90ce601c40418025008601f411885dd05fe01e4716801d139500862ff80a92d2645cc60b91c10ba2008441991430446088401d8a7123b6013a02bc0a90bfe4704a069173106615d42ce91430f9202248b240558a120dba029c0830bfe02a42e88c770a121e044198835182e45cc45188a5228644f403a807b01f1012e8b292ad248501160048045008602443a080e50aa20a6490084bb204a0c5c1cb897512f625144b9872b1781011600885508087258402180530759010e1d6804300aa0c0c16c898f12c2251c0e084f08087263c1d68039008a581402b80710086012c22f4057808a1a5422689450bba00d400886b71316193428083d480471ccca8a87d910c21f6c4058771038a220499d8c0f221a0e34011405592c22604029808309e2263c0e385dd13161b0c174974a80a7015402980be80ab020c27880bf128e01dcc3e807d131a06c460d898880a71d0400685192639013618380b08097087c118846a808b020c022804b075a1174551800d0bba5c5c29c80252109012e27881c712c217744c597172a06195c28086fb303501160228a49089a071c4c586570a0219b41ea404589e2010e663896080833f340584039838e020a019c083064e014c238400b807205cc003810d021601043cd96050662131c383800b06d202ec47580330849002e01c8011000e01043cd810b022a08ac0a78ee3011a25dc0088523004a0e5c1c284ef0942392c0e38043107228e486785db162a015c0054043872e00644b04041800e0eb4ab98acd0072042c074906d011a0e7201cc00702161a24020802b075a55cc0748acd007225aa020c79b025100ce292851b07823002016c2eb12cd002e0058c3703d500a62ba96b6800f001ca0a802c800f001c01483ad0036004405884a10066601c1b189708067001c01483ad00364e1c57d8011094200cc7d880b104e200de4358968805b001c01483ad00364e1c57d8011016212840168fb1006660944b482f12a0100ce3438033075100b600898071f7900a60898029150207ba014c113000e00441cb80ad15f608ac0148043098e0094089800700222c6c33580b11f7a1e2c4b6910921d6505c0e4802c8053044cb0291bd000e1304071958b006d001e003802901ca1ceca0a93d280535054003811324f61a5401a80b1094256fc02080450b764e5c7d8896b00da197c51080bf091e00a2022c113098a073c04d4041875a001c089938724f61a5401a80b10366030411296bf13f64964540856318da2ad46c488f5072e25ac0418969184625ba003c689000e00ac3358191300e011436382b900810116003802b300e46f4a9189d2800f1334335819101c61dbc0898519001a001c0488b1b2be9010e0ea874117620cc2020d0b10b7100de01285e0806312f42608739006201041448036808356cc0218041039e2ee4b744037ab7e30fa018c4c10e724e1c1c089af01cd00a67518acd005100ae02883ac803700ac4b88031003600ac26084bb006e08acc0395ef28ea091c23d81df03c203a48d786670bca396442385450a260e6c984809f03fa0804369852c806f08ac01b851912d201141cb81570a465b743f387d72c2a21d40908af0808b0e5c0ab84e115ae2bcc3f39615065500de4bd822b0636181c4b480d512e500c601584bb0982006c9788357045625c402a839b006208fc22883f304b900c601584c10062006c9788615183608ac02a8971073604442a28519173602047a082891159006e2e9802b072e00c425d8385043a25b401b860f0bb607ac84781971e220084692874700fe0e6ca6381cf191a006a01bc02b098208ac4b685d3006200dc25c8055073654da01bc02b097625b42e980310e8e0e6c44291330ea208a42a291e72e8d00c602284c1196a161cbd68037006200ac025809d12da1cbc02695e922620d5c823404b808a130433597ad006e00c425d839d2296012c170871b298e077c4be405584a657ba025c031073a130465a85870cd6) (q (ReplayFast.packedGroup 6 0xc5c35b917d2cbe1cec02090250c9a182c4a284af0ce61a1477e80db096a24fc0d3806905a1002e000802700160e5ca4b801592ee502c300896a80170004004802722fa597c39d89f50c1619cc0008041128a036c06887210d6e0e5c2ff8317004a002c4bb80190a0e07b40488057127e0ee44ba400980120004008c003012900260008027001200842664009800200744b580010082251406d83970bfe128418b80090106227444d897701521cc49f180192a66142445584cb106616cc024807522861f242c9805b1c9a046c0e58965052e047464d87b8800300540088001202e0e8c01580a1003500460009017002a1adcb0b9415074600ac008801b9f6a54f44b540118056597c35b868b12d60044b5096bf0086189cb8a947b1b1d00563458001002a007c00d8025006e5ec400d8025009e028480b800701d61b1c27780c11b36618a00fc0150002013c25097a50142007c5738acb15720274ac1818c803f02844b4860105e200cc4bd40158002405c02780070d1602c400a8385003612fc01b801f2c2e1abc304808d02aa033c31d801100f6026c02c401f82e21b1c01184ef30c500560009017009e005406980112a4625aa00ac04f000212847d88d4900230a9c4b4400ba92e16ec0e94001802a002c018868b0022006c05e8385006e00040328028802b002c018868b0022006c03e805f010a551c88583a2801700c43458011003602f401b800b00ca3e2a005c0310d16004400d80bd006e002caf780872a72022c04780d500fa017c01e807f12e211ecc23845500c22d5a008c025002200c401b80150d16000487e40158016004400f9539229100460058025006200dc00a803b002100f65de80af07f100ee03f94150c9a1a2c0008779010a025cb8a84ef053e170403183d5178900460058015004a004401d85c100c62f143218101036a04d4960403b801600540128031006e0044049803b007a3b94328401580fa002c3bc80310d160e5c29195ef12ee54e4045806b23ea0d7c9f18833100e303c4b78ecf1d9a028c04f4011801600c434580112bde01ac00884a106be0052005c0310d161a541648037001635fc01f90d3098202aca0a807f1f6a022473f89b91ffa3e540338ede807f00c400582c9006e0e14345803f0d6e45f402e800100523f1c05c860680bb25dc4b4888712e100fe0058031002212847d8402399d603aa005c031059200dc345800b21a61304055807f0112008c064805c8047130434a868b072e148c1d18b572dd6557c1f680cd128a4fac4b4802312dd002e01882c9006e1a2c34a83850016004404286b722fa02e401d803d1f8e01c47fe8d8b1dda17640a0403d9f8e1f1a01dc0110745002e3bc803100161adc8be897112ee14049238833100e00ec8a9839e8077148c1cb835f181e00ec1b4896e807725dca98896901b25402005c031059200dc345806f0d2a0e1425f806d12e2020401d800b0686156401e80eb0892338c66f8cd3007e1644293408189420e5c29189770ef24f8c41988071d862de41af8c0f12dd002e01882c9006e25dc4b884bf0b4e25a489f8945001605d4075406d80be01bc164808b011e01ac23d8093014a055405b839b230256fc06585e1080a4f5a018c02b006201b44b5802b2bde03da036c68b00d6314c70a80810b7901ae02f808f013201f404580c32612027c05180f3015d00c6015868b016a25ac93d897118c249ec2dd873900de017c03e8031282a01b453a86ad00f201fc03580ad014e2dc4222406b821e01ac6ea89452a3e36bc0a881ea806349ec2dd87392b7e03140188c34818b30d44238339187d02d602f802b01ae25dc062917d0d6e02d403c8d8f12d2036689f8945017226e2062c0d724f630d401583970ef225dc29184c512e2140406b80d90c9a0f542ed807f282a49ec25093e31066201c012868b00de017c1af8487181e25a4053913f021e03144a283751fba2ba206cd27b186a121c0e140d7805625aa069c155177d01665eb80299afe00a470580591f2902c616480d280af015c058403b807602c2021c323008501be021806f016101460288042810b021402140018002010a02ec05d0085035602180e90161034e1308190808b0874022401d843a0072010c21d004101a610e8068802b0054021400784c2001a00dc01b00850346b3c80b0810f021c05840cf84c233d2062c0c50161027e04f80b0819b0d5c02140cb8a56010a063c21d04c2203a061ce5f00850306130866881771c2c05840b98e2602c205bcd9d016102d651b80b0815f475c02140ad8692010a055d1150161029e5958042814b18c402140a38402010a050c261300d02761309544813709846354099a35e010a04bd69f0161024eb0380b0811f091c058408d84c255ea045d4750161022643f804281030914058407f850202c203ec1e1016101ee113804280f30a1c058406d8cc602c202fc1df016100a66bf8ffd1f2a5e647c28d7d005100de16c806d075a01e425080110036017c13080371f6101e6036807384c2040a036c06d002212841d6801b05b22d4a036c3a301620a1414386b7075a09e40f0814d05b201b400f808300e201cc5e292c10369007eaf7801e80db02c413c8287050a2d5caa3806d00ba01ce7da88951f7a39fc23686a480db57bc6bf8fb51f7a39fc77087a91f71019e2ba83fc80cb) (ReplayFast.packedGroup 4 0x1e0008027003a0004003800b872e46b400a8026800f00040168001000a405c197800722fa1adcb2f965d0d725104a0a88630d0a003c009942d187e05a44b54007800a405c003896b00165104009815503f20672005c0b3000100260168000800b0004004855100020014001802700121e6c026874103aa05bc0058079017604e400d8071000200d400b816f0bba00642d090ab0cae007a00cc0190bfe5a94255401f802e3f5478c8ecb020a3e0a00dc94d00e200660ad8000801700040028003004e00243cd816f01ca04e46bf84c92a7201c401a80170bba33646bc8dcb1aca0a3c2c0400580020024013804500020024013879b02de03940028001001205bc3cd804d0016009c09c808300020e5c39285ff128a128407280a912f622744b589670b421a9c02386c3009618d424b8f5b0caa07ca002c08300020e5c392804d128a01dc2ff82d9015225ec4b589672a92168436180050262125c42d89650ce6115a005c001128a009c041800100ee0e5c2ff80e5015225ec3b9896a8013020c00080270042006498080010016009c004801b24ae01c200dc035004a01c44f685a10bba428200cc0010016009c34a801d0069002e0008027003a000401383970bfe002c29783ab0032138401c87ca8033000400583ab0a5e009c1cb85ff0012))) (q (ReplayFast.packedGroup 2 0x5e92005c005000e00d432c80510b4200bc37c96568013000400880078002001c2a880090002009c00084a1000e03941cb800512f625ac32c904f10f21e2ca9c8972800f020c000802d0002002c000802d0002001480b8027000e0094b02894505fa1cec19881bd072e1c944b58f3b12ee227444d805500a5) (q (ReplayFast.packedGroup 1 0x1542005c071000e00d434a9301000e002c099400980e200040028007001200343cd84a100a202fc005895130fa27ac0078513018d003e00380350d2a) (ReplayFast.packedGroup 0 0x418001000e0024001807300090026000800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35373 : (runProg 6 (evenMask 217) (s35373,get4 s35373 0) p35373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h40 h62 h76 h82 h84 h86 h88 h92 h104 h106 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R (R Z7717 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z1065,(R (R (R Z5029 u12 12) u76 76) u106 106),Z1065,Z1065⟩,⟨(R Z1971 u104 104),(R Z6022 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2824 63),Z6961,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z263,Z3868,(R (R Z7823 u40 40) u104 104),Z263⟩,⟨(R u82 Z1323 82),Z5161,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2209,Z6348,Z2209,Z2209⟩,⟨(R u127 Z3045 127),(R Z7112 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4799,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1527,(R Z5413 u86 86),Z1527,Z1527⟩,⟨(R u62 Z2360 62),(R (R Z6635 u40 40) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u63 Z3247 63),(R Z7361 u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z717,(R (R Z4954 u12 12) u76 76),Z717,Z717⟩,⟨Z1815,Z5729,Z1815,Z1815⟩,⟨(R u113 Z2572 113),(R (R Z6824 u68 68) u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,Z7628,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,Z7740,(R u1 Z36 1)⟩,⟨(R Z1153 u24 24),(R (R Z5049 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),(R (R Z6075 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6983,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4063 u12 12) u76 76),(R Z7846 u116 116),(R Z299 u86 86)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5319 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2242,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2242,Z2242⟩,⟨Z3092,Z7135,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z550 79),(R Z4852 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,Z5521,Z1606,Z1606⟩,⟨(R Z2398 u126 126),Z6660,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3264,(R Z7423 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4973 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5761 u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2664,(R Z6846 u68 68),Z2664,Z2664⟩,⟨Z3528,(R Z7648 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7761,(R u65 Z127 65)⟩,⟨Z1259,Z5092,Z1259,Z1259⟩,⟨Z2122,(R (R Z6143 u40 40) u104 104),Z2122,Z2122⟩,⟨(R u113 Z2952 113),Z7000,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4738 u12 12) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1479,(R Z5354 u86 86),Z1479,Z1479⟩,⟨Z2285,Z6520,Z2285,Z2285⟩,⟨(R u63 (R u62 Z3127 62) 63),Z7163,(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4899,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5562,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2478 u40 40),(R Z6721 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3300 127),(R (R Z7468 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4991 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,Z5829,Z1912,Z1912⟩,⟨(R u113 Z2733 113),(R Z6873 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3581,(R Z7674 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3829,(R Z7788 u116 116),(R u65 Z225 65)⟩,⟨Z1288,Z5134,Z1288,Z1288⟩,⟨Z2146,(R Z6288 u83 83),Z2146,Z2146⟩,⟨Z2989,(R Z7034 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z426 1),Z4758,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u62 Z1504 62),(R Z5377 u86 86),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2339,Z6568,Z2339,Z2339⟩,⟨(R u62 Z3196 62),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩,⟨⟨Z697,(R (R (R Z4937 u12 12) u76 76) u86 86),Z697,Z697⟩,⟨Z1786,Z5659,Z1786,Z1786⟩,⟨(R u49 Z2524 49),(R (R Z6764 u68 68) u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z7579,Z3359,Z3359⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R (R Z5010 u12 12) u76 76),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1943,(R (R Z5968 u68 68) u83 83),Z1943,Z1943⟩,⟨(R u62 Z2771 62),Z6900,(R u62 Z2771 62),(R u62 Z2771 62)⟩,⟨Z3632,(R Z7694 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R Z7724 u116 116),(R u1 Z7 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5034 u12 12) u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,⟨(R u127 Z2840 127),Z6969,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z272,Z3876,(R (R (R Z7827 u40 40) u104 104) u116 116),Z272⟩,⟨(R u82 Z1334 82),(R Z5172 u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2218,Z6412,Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R Z7117 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4814,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5456,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u62 Z2364 62),(R (R Z6640 u40 40) u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u127 Z3251 127),(R (R (R Z7377 u40 40) u83 83) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z721,(R (R Z4958 u12 12) u76 76),Z721,Z721⟩,⟨Z1821,(R Z5735 u106 106),Z1821,Z1821⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6830 u68 68),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3465,(R Z7635 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R (R Z7748 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R Z1181 u83 83),(R Z5073 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2084,Z6086,Z2084,Z2084⟩,⟨(R u88 Z2889 88),Z6988,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4109 u12 12) u76 76),Z7851,(R u15 Z308 15)⟩,⟨Z1398,(R Z5329 u86 86),Z1398,Z1398⟩,⟨Z2247,(R Z6480 u92 92),Z2247,Z2247⟩,⟨Z3096,Z7143,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z557 79),Z4860,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),Z5532,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6676,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u62 Z3268 62) 63),(R Z7432 u92 92),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4977 u12 12) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,(R Z5771 u106 106),Z1892,Z1892⟩,⟨(R Z2671 u20 20),(R Z6852 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3536,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z154,Z3774,Z7765,Z154⟩,⟨Z1265,Z5100,Z1265,Z1265⟩,⟨(R Z2133 u106 106),Z6162,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4742 u12 12) u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1490,(R Z5361 u86 86),Z1490,Z1490⟩,⟨(R (R Z2292 u76 76) u106 106),Z6532,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),Z7169,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4907 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1734,Z5577,Z1734,Z1734⟩,⟨(R Z2501 u104 104),(R Z6726 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3319,(R (R Z7472 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4997 u12 12) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1920,(R Z5843 u106 106),Z1920,Z1920⟩,⟨(R u113 Z2744 113),(R (R Z6878 u68 68) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,(R (R Z7679 u92 92) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3842,Z7796,(R u65 Z233 65)⟩,⟨Z1294,Z5140,Z1294,Z1294⟩,⟨Z2150,Z6308,Z2150,Z2150⟩,⟨(R Z3013 u126 126),(R (R (R Z7061 u40 40) u83 83) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4764,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u62 Z1509 62),(R Z5382 u86 86),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2344,(R (R Z6603 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u62 Z3200 62),(R Z7343 u83 83),(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩,⟨⟨Z705,(R (R (R Z4941 u12 12) u76 76) u86 86),Z705,Z705⟩,⟨Z1796,(R Z5665 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2530 113),(R (R Z6781 u68 68) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7588,Z3380,Z3380⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5015 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1949,(R Z5980 u68 68),Z1949,Z1949⟩,⟨Z2791,(R Z6922 u83 83),Z2791,Z2791⟩,⟨Z3639,(R (R Z7698 u40 40) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,Z7729,(R u65 Z20 65)⟩,⟨Z1086,(R (R (R Z5039 u12 12) u76 76) u106 106),Z1086,Z1086⟩,⟨(R Z1999 u40 40),(R Z6054 u92 92),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2849 127),(R Z6974 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,Z3880,(R (R (R Z7831 u40 40) u104 104) u116 116),Z284⟩,⟨Z1344,(R Z5176 u106 106),Z1344,Z1344⟩,⟨Z2229,Z6444,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z7126,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4823,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5469,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2370,(R (R Z6646 u40 40) u104 104),Z2370,Z2370⟩,⟨(R u127 Z3255 127),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4963 u12 12) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1828,Z5744,Z1828,Z1828⟩,⟨(R u49 Z2598 49),(R Z6835 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3503,(R Z7639 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R (R Z7752 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u88 Z1216 88),(R Z5079 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2099,Z6096,Z2099,Z2099⟩,⟨(R u49 Z2920 49),Z6992,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4285 u86 86) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1416 u20 20),(R Z5336 u86 86),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2254,(R Z6490 u92 92),Z2254,Z2254⟩,⟨(R Z3118 u116 116),(R (R Z7154 u40 40) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4869 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1655 u92 92),(R Z5544 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6696,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),Z7438,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4982 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,Z5786,Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,(R Z7665 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3800,(R (R Z7776 u40 40) u104 104),(R (R Z166 u12 12) u20 20)⟩,⟨Z1273,Z5106,Z1273,Z1273⟩,⟨Z2138,(R (R Z6248 u83 83) u92 92),Z2138,Z2138⟩,⟨Z2968,(R (R Z7018 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4746 u12 12) u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1495,(R (R Z5366 u86 86) u106 106),Z1495,Z1495⟩,⟨Z2300,(R (R Z6544 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R Z7296 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R (R Z4911 u12 12) u76 76),Z688,Z688⟩,⟨Z1750,Z5595,Z1750,Z1750⟩,⟨(R Z2505 u104 104),(R (R Z6736 u68 68) u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3326,Z7482,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5002 u12 12) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1929,(R Z5848 u106 106),Z1929,Z1929⟩,⟨(R u62 Z2755 62),Z6888,(R u62 Z2755 62),(R u62 Z2755 62)⟩,⟨Z3613,(R Z7683 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z244,Z3854,(R (R Z7801 u40 40) u104 104),Z244⟩,⟨Z1301,Z5148,Z1301,Z1301⟩,⟨Z2154,(R (R Z6322 u40 40) u104 104),Z2154,Z2154⟩,⟨(R (R Z3017 u106 106) u126 126),Z7069,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4785 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u62 Z1513 62),(R Z5391 u86 86),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2349,Z6622,Z2349,Z2349⟩,⟨(R u63 Z3232 63),(R Z7349 u83 83),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z709,(R (R (R (R Z4945 u12 12) u76 76) u86 86) u106 106),Z709,Z709⟩,⟨Z1800,Z5703,Z1800,Z1800⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6809 u68 68),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3397,(R (R Z7598 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z1026,(R (R Z5019 u12 12) u76 76),Z1026,Z1026⟩,⟨Z1957,(R Z5988 u68 68),Z1957,Z1957⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z6929 u83 83) u116 116),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3645,(R (R Z7705 u40 40) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R (R Z7734 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z1100 u24 24),(R (R Z5044 u12 12) u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2016,Z6062,Z2016,Z2016⟩,⟨Z2859,(R (R Z6979 u92 92) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R Z294 u86 86),Z3886,Z7839,(R Z294 u86 86)⟩,⟨Z1356,Z5188,Z1356,Z1356⟩,⟨Z2237,(R Z6456 u92 92),Z2237,Z2237⟩,⟨Z3085,Z7131,Z3085,Z3085⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4845,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5506,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2389,(R (R Z6650 u40 40) u104 104),Z2389,Z2389⟩,⟨(R u127 Z3259 127),(R (R Z7395 u83 83) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4969 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1838,(R Z5754 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2634 113),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,(R Z7644 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R Z7756 u116 116),(R u1 Z90 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5085 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2107,(R Z6122 u92 92),Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z6996,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4733 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1452,(R Z5342 u86 86),Z1452,Z1452⟩,⟨(R Z2264 u12 12),(R (R Z6506 u40 40) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3122 u92 92) u116 116),Z7158,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4885 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5555,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2454,Z6712,Z2454,Z2454⟩,⟨(R u127 Z3296 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4986 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1905,(R Z5818 u106 106),Z1905,Z1905⟩,⟨(R u49 Z2719 49),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3561,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3823,(R (R Z7780 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R Z1283 u81 81),Z5111,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2142,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2142,Z2142⟩,⟨(R u62 Z2978 62),Z7026,(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4752 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,(R Z5373 u86 86),Z1500,Z1500⟩,⟨Z2327,(R Z6558 u116 116),Z2327,Z2327⟩,⟨(R u62 Z3191 62),(R Z7321 u83 83),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z693,(R (R Z4916 u12 12) u76 76),Z693,Z693⟩,⟨Z1761,Z5653,Z1761,Z1761⟩,⟨(R u49 Z2516 49),(R Z6742 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3352,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5006 u12 12) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,Z5864,Z1933,Z1933⟩,⟨Z2766,(R (R Z6894 u40 40) u104 104),Z2766,Z2766⟩,⟨Z3617,Z7688,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z251,Z3862,(R (R Z7819 u40 40) u104 104),Z251⟩,⟨(R u82 Z1319 82),Z5153,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2159,Z6332,Z2159,Z2159⟩,⟨(R u63 Z3025 63),Z7105,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z465,(R (R Z4792 u86 86) u106 106),Z465,Z465⟩,⟨Z1517,(R (R Z5401 u86 86) u106 106),Z1517,Z1517⟩,⟨Z2355,(R (R Z6631 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3237 63),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z713,(R (R (R Z4949 u12 12) u76 76) u86 86),Z713,Z713⟩,⟨Z1811,Z5713,Z1811,Z1811⟩,⟨(R u49 Z2544 49),(R Z6816 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3415,(R (R Z7614 u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z1048,(R (R Z5024 u12 12) u76 76),Z1048,Z1048⟩,⟨Z1967,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1967,Z1967⟩,⟨(R u63 Z2808 63),(R (R Z6939 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3663,(R (R Z7713 u40 40) u104 104),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,Z7718,(R u1 Z4 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5031 u12 12) u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1972 u104 104),(R Z6024 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2826 63),Z6962,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z267,Z3873,(R (R (R Z7824 u40 40) u104 104) u116 116),Z267⟩,⟨Z1324,(R Z5165 u106 106),Z1324,Z1324⟩,⟨Z2212,(R Z6402 u92 92),Z2212,Z2212⟩,⟨(R u127 Z3049 127),(R Z7114 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4803,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1529,Z5421,Z1529,Z1529⟩,⟨Z2361,(R (R Z6636 u40 40) u104 104),Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z718,(R (R Z4955 u12 12) u76 76),Z718,Z718⟩,⟨Z1817,Z5730,Z1817,Z1817⟩,⟨(R u113 Z2573 113),(R (R Z6825 u68 68) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,(R Z7630 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R (R Z7741 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R Z1154 u24 24),(R (R Z5051 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),(R (R Z6076 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6985 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z300,(R (R Z4073 u12 12) u76 76),(R Z7847 u116 116),Z300⟩,⟨(R Z1390 u92 92),(R Z5325 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2243,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2243,Z2243⟩,⟨Z3093,Z7136,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),Z4855,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),(R Z5525 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2399 u106 106) u126 126),Z6666,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u63 (R u62 Z3265 62) 63),(R Z7424 u92 92),(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4974 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5763,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2668,(R Z6847 u68 68),Z2668,Z2668⟩,⟨Z3530,(R (R Z7649 u92 92) u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,Z7762,(R u65 Z129 65)⟩,⟨Z1260,Z5094,Z1260,Z1260⟩,⟨Z2125,(R (R Z6144 u40 40) u104 104),Z2125,Z2125⟩,⟨(R u113 Z2953 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,(R (R Z4739 u12 12) u76 76),Z349,Z349⟩,⟨Z1480,(R (R Z5356 u86 86) u106 106),Z1480,Z1480⟩,⟨(R Z2289 u106 106),(R Z6522 u116 116),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 (R u62 Z3128 62) 63),Z7166,(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4901,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z5563,Z1712,Z1712⟩,⟨(R Z2479 u40 40),(R Z6722 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3316 u126 126),(R (R Z7469 u40 40) u104 104),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4992 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1913,Z5832,Z1913,Z1913⟩,⟨(R u113 Z2738 113),(R (R Z6875 u68 68) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3585,(R (R Z7675 u92 92) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3830,(R Z7791 u116 116),(R u65 Z226 65)⟩,⟨Z1289,Z5135,Z1289,Z1289⟩,⟨Z2147,(R Z6292 u83 83),Z2147,Z2147⟩,⟨Z2995,(R Z7035 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z434 65),Z4760,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1505,(R Z5378 u86 86),Z1505,Z1505⟩,⟨Z2340,(R (R Z6575 u40 40) u104 104),Z2340,Z2340⟩,⟨(R u62 Z3197 62),(R (R Z7338 u83 83) u92 92),(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩,⟨⟨Z702,(R (R (R Z4938 u12 12) u76 76) u86 86),Z702,Z702⟩,⟨Z1787,Z5660,Z1787,Z1787⟩,⟨(R u113 Z2525 113),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R (R Z7581 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R (R Z5012 u12 12) u76 76),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1944,(R Z5970 u68 68),Z1944,Z1944⟩,⟨(R u62 Z2773 62),(R Z6919 u83 83),(R u62 Z2773 62),(R u62 Z2773 62)⟩,⟨Z3633,Z7695,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,Z7725,(R u1 Z9 1)⟩,⟨(R Z1075 u81 81),(R (R (R Z5036 u12 12) u76 76) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z1976 u104 104),(R Z6040 u83 83),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2841 127),(R Z6971 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,Z3877,(R (R Z7828 u40 40) u104 104),Z275⟩,⟨(R Z1337 u92 92),(R Z5173 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2219,(R (R Z6423 u40 40) u104 104),Z2219,Z2219⟩,⟨(R u127 Z3057 127),Z7118,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z491,Z4816,Z491,Z491⟩,⟨(R (R Z1550 u86 86) u126 126),Z5464,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u62 Z2365 62),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u127 Z3252 127),(R (R (R Z7378 u40 40) u83 83) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z722,(R (R (R Z4959 u12 12) u76 76) u106 106),Z722,Z722⟩,⟨Z1822,Z5739,Z1822,Z1822⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3498,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,(R (R Z7749 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5074 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2089,Z6088,Z2089,Z2089⟩,⟨(R u88 Z2900 88),(R Z6989 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4111 u12 12) u76 76),(R Z7852 u116 116),(R u15 Z309 15)⟩,⟨Z1401,(R Z5330 u86 86),Z1401,Z1401⟩,⟨Z2248,(R (R Z6482 u92 92) u116 116),Z2248,Z2248⟩,⟨Z3097,(R (R Z7145 u40 40) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R Z562 u76 76),(R Z4861 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1631 u24 24),(R Z5535 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6684,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7433 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4979 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R Z5772 u106 106),Z1893,Z1893⟩,⟨(R Z2672 u20 20),(R (R Z6853 u68 68) u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3538,(R Z7658 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3793,(R Z7766 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨Z1267,Z5103,Z1267,Z1267⟩,⟨(R Z2134 u106 106),Z6164,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2961,Z7012,Z2961,Z2961⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4743 u12 12) u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1491,(R Z5363 u86 86),Z1491,Z1491⟩,⟨(R Z2293 u76 76),Z6540,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3163 127),(R Z7170 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4908 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1735,Z5578,Z1735,Z1735⟩,⟨(R Z2502 u104 104),(R (R Z6728 u68 68) u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3320,(R (R Z7473 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4998 u12 12) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1922,(R Z5844 u106 106),Z1922,Z1922⟩,⟨(R u113 Z2745 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,(R Z7680 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3843,(R (R Z7798 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1295,(R Z5141 u106 106),Z1295,Z1295⟩,⟨Z2151,Z6312,Z2151,Z2151⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z7062 u83 83),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4765,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u62 Z1510 62),(R (R Z5383 u86 86) u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2345,(R (R Z6604 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u62 Z3201 62),(R Z7344 u83 83),(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩,⟨⟨Z706,(R (R (R Z4942 u12 12) u76 76) u86 86),Z706,Z706⟩,⟨Z1797,Z5678,Z1797,Z1797⟩,⟨(R u113 Z2531 113),(R Z6782 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R (R Z7590 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5016 u12 12) u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1950 u40 40),(R (R Z5982 u68 68) u92 92),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2800 u126 126),(R Z6923 u83 83),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3641,Z7699,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R Z7730 u116 116),(R u65 Z21 65)⟩,⟨Z1096,(R (R (R Z5040 u12 12) u76 76) u106 106),Z1096,Z1096⟩,⟨(R Z2001 u40 40),(R Z6056 u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z286,Z3881,(R (R Z7832 u40 40) u104 104),Z286⟩,⟨Z1345,Z5179,Z1345,Z1345⟩,⟨Z2230,Z6448,Z2230,Z2230⟩,⟨Z3068,Z7127,Z3068,Z3068⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4838,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5481 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2376,(R (R Z6647 u40 40) u104 104),Z2376,Z2376⟩,⟨(R u127 Z3256 127),(R (R (R Z7382 u40 40) u83 83) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4964 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1832,Z5745,Z1832,Z1832⟩,⟨(R u49 Z2609 49),(R (R Z6836 u68 68) u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3505,(R (R Z7640 u92 92) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3758,(R (R Z7753 u40 40) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5081 u86 86) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2102,Z6098,Z2102,Z2102⟩,⟨(R u49 Z2921 49),Z6993,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4305 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5337 u86 86),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2256,(R Z6492 u92 92),Z2256,Z2256⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R (R Z7155 u40 40) u104 104) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),Z4878,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5546,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6700,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z7440,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4983 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1899,(R Z5797 u106 106),Z1899,Z1899⟩,⟨(R u49 Z2707 49),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3555,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3810,(R (R Z7777 u40 40) u104 104),(R (R Z167 u12 12) u20 20)⟩,⟨Z1274,Z5107,Z1274,Z1274⟩,⟨Z2139,(R Z6256 u83 83),Z2139,Z2139⟩,⟨(R u62 Z2971 62),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u62 Z2971 62),(R u62 Z2971 62)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4747 u12 12) u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1496,(R Z5369 u86 86),Z1496,Z1496⟩,⟨Z2318,Z6548,Z2318,Z2318⟩,⟨(R Z3175 u126 126),(R Z7298 u83 83),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z689,(R (R Z4912 u12 12) u76 76),Z689,Z689⟩,⟨Z1751,Z5604,Z1751,Z1751⟩,⟨(R u49 Z2509 49),(R Z6738 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z7487 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5003 u12 12) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1930,(R Z5850 u106 106),Z1930,Z1930⟩,⟨Z2756,Z6890,Z2756,Z2756⟩,⟨Z3614,(R Z7684 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z247,Z3858,(R (R Z7802 u40 40) u104 104),Z247⟩,⟨Z1304,Z5149,Z1304,Z1304⟩,⟨Z2155,(R (R Z6323 u40 40) u104 104),Z2155,Z2155⟩,⟨Z3018,(R (R Z7075 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R Z4787 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1514,(R Z5395 u86 86),Z1514,Z1514⟩,⟨(R u62 Z2351 62),Z6624,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u63 Z3233 63),(R (R Z7350 u83 83) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z710,(R (R (R Z4946 u12 12) u76 76) u86 86),Z710,Z710⟩,⟨Z1801,Z5705,Z1801,Z1801⟩,⟨Z2541,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2541,Z2541⟩,⟨Z3399,(R Z7602 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z1038,(R (R Z5021 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1958,(R Z5992 u68 68),Z1958,Z1958⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z6930 u83 83),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3649,Z7707,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,Z7736,(R u65 Z30 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5045 u12 12) u76 76),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2019,Z6064,Z2019,Z2019⟩,⟨Z2860,(R Z6980 u92 92),Z2860,Z2860⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4057 u12 12) u76 76) u86 86),(R Z7840 u116 116),(R Z296 u86 86)⟩,⟨Z1364,Z5190,Z1364,Z1364⟩,⟨Z2238,(R Z6464 u92 92),Z2238,Z2238⟩,⟨Z3086,Z7132,Z3086,Z3086⟩⟩,⟨⟨Z512,Z4846,Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5514 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6651 u40 40) u104 104),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3260 127),(R (R Z7396 u83 83) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4970 u12 12) u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1846,Z5756,Z1846,Z1846⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6842 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3521,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,Z7758,(R u1 Z91 1)⟩,⟨Z1235,(R Z5086 u86 86),Z1235,Z1235⟩,⟨Z2108,Z6126,Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z6997,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4735 u12 12) u76 76) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,(R Z5348 u86 86),Z1470,Z1470⟩,⟨Z2273,(R (R Z6507 u40 40) u104 104),Z2273,Z2273⟩,⟨(R (R Z3123 u92 92) u116 116),Z7159,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4887 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5556,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2475 u40 40),(R (R Z6715 u68 68) u83 83),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3297 127),(R (R Z7454 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4987 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1906,(R Z5819 u106 106),Z1906,Z1906⟩,⟨(R u113 Z2727 113),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3563,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3826,(R (R Z7781 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R Z1285 u81 81),Z5112,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2143,(R Z6272 u83 83),Z2143,Z2143⟩,⟨Z2981,(R Z7028 u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z411 1),Z4753,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1501,(R Z5374 u86 86),Z1501,Z1501⟩,⟨Z2329,Z6562,Z2329,Z2329⟩,⟨(R u62 Z3192 62),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z694,(R (R Z4917 u12 12) u76 76),Z694,Z694⟩,⟨(R Z1762 u106 106),Z5654,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2517 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3353,(R (R Z7575 u92 92) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5007 u12 12) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,(R Z5890 u83 83),Z1934,Z1934⟩,⟨(R u62 Z2767 62),Z6895,(R u62 Z2767 62),(R u62 Z2767 62)⟩,⟨Z3618,(R (R Z7690 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z258,Z3863,(R (R (R Z7820 u40 40) u104 104) u116 116),Z258⟩,⟨Z1320,Z5155,Z1320,Z1320⟩,⟨Z2162,Z6336,Z2162,Z2162⟩,⟨(R u63 Z3031 63),(R Z7107 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z466,(R Z4794 u86 86),Z466,Z466⟩,⟨(R u62 Z1518 62),(R Z5404 u86 86),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2356 62),(R (R Z6632 u40 40) u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u63 Z3238 63),(R Z7356 u83 83),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z714,(R (R (R Z4950 u12 12) u76 76) u86 86),Z714,Z714⟩,⟨Z1812,Z5720,Z1812,Z1812⟩,⟨(R u49 Z2546 49),(R Z6817 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z1049,(R (R Z5025 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1968,(R Z6008 u68 68),Z1968,Z1968⟩,⟨(R u63 Z2811 63),Z6945,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3665,(R (R Z7714 u40 40) u104 104),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7722,(R u1 Z5 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5032 u12 12) u76 76),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1973 u104 104),(R Z6026 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6964 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z269,Z3874,(R (R Z7825 u40 40) u104 104),Z269⟩,⟨(R u82 Z1331 82),Z5168,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2215,Z6406,Z2215,Z2215⟩,⟨(R u127 Z3050 127),(R (R Z7115 u92 92) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4809,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1532,(R Z5424 u106 106),Z1532,Z1532⟩,⟨(R u62 Z2362 62),(R (R Z6638 u40 40) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u127 Z3249 127),(R Z7368 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z719,(R (R Z4956 u12 12) u76 76),Z719,Z719⟩,⟨Z1818,(R Z5733 u106 106),Z1818,Z1818⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6827 u68 68) u92 92),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3458,(R Z7633 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7744,(R u1 Z39 1)⟩,⟨(R u88 Z1158 88),(R (R Z5052 u12 12) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,Z6080,Z2029,Z2029⟩,⟨(R (R Z2884 u24 24) u40 40),Z6986,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4075 u12 12) u76 76),Z7848,(R u15 Z302 15)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5327 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2244,(R Z6470 u92 92),Z2244,Z2244⟩,⟨Z3094,(R (R Z7138 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z555 79),Z4856,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),Z5528,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2400 u106 106) u126 126),Z6668,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u63 (R u62 Z3266 62) 63),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4975 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R Z5769 u106 106),Z1871,Z1871⟩,⟨(R Z2669 u20 20),(R (R (R Z6849 u40 40) u68 68) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3531,(R Z7650 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3769,(R Z7763 u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨Z1262,Z5098,Z1262,Z1262⟩,⟨(R Z2130 u106 106),Z6152,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),(R Z7006 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,(R (R Z4740 u12 12) u76 76),Z353,Z353⟩,⟨Z1481,(R Z5359 u86 86),Z1481,Z1481⟩,⟨(R (R Z2290 u76 76) u106 106),Z6526,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3137 63),(R Z7167 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4905 u12 12) u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1723,(R Z5567 u106 106),Z1723,Z1723⟩,⟨Z2492,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2492,Z2492⟩,⟨Z3317,(R (R Z7470 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4993 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1918,(R Z5838 u106 106),Z1918,Z1918⟩,⟨(R u113 Z2739 113),(R Z6876 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3586,(R Z7676 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3831,(R Z7794 u116 116),(R u65 Z227 65)⟩,⟨Z1291,Z5136,Z1291,Z1291⟩,⟨Z2148,(R Z6302 u92 92),Z2148,Z2148⟩,⟨Z3006,Z7036,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z437 65),(R Z4761 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u62 Z1507 62),(R Z5379 u86 86),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2342,(R (R Z6576 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u62 Z3198 62),(R (R Z7339 u83 83) u92 92),(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨Z703,(R (R (R Z4939 u12 12) u76 76) u86 86),Z703,Z703⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨(R u113 Z2526 113),(R (R Z6777 u68 68) u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,Z7584,Z3375,Z3375⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z5013 u12 12) u76 76),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z1945 u40 40),(R Z5972 u68 68),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2776,(R (R Z6920 u83 83) u92 92),Z2776,Z2776⟩,⟨Z3635,Z7696,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,Z7726,(R u1 Z18 1)⟩,⟨Z1084,(R (R (R Z5037 u12 12) u76 76) u106 106),Z1084,Z1084⟩,⟨Z1977,Z6050,Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z6972 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z277,Z3878,(R (R Z7829 u40 40) u104 104),Z277⟩,⟨Z1341,(R Z5174 u106 106),Z1341,Z1341⟩,⟨Z2223,(R Z6438 u116 116),Z2223,Z2223⟩,⟨(R u127 Z3061 127),(R (R Z7121 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z502,Z4818,Z502,Z502⟩,⟨(R (R Z1551 u86 86) u126 126),Z5465,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u62 Z2367 62),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u127 Z3253 127),(R (R (R Z7379 u40 40) u83 83) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z723,(R (R Z4961 u12 12) u76 76),Z723,Z723⟩,⟨Z1826,Z5740,Z1826,Z1826⟩,⟨Z2594,(R Z6833 u68 68),Z2594,Z2594⟩,⟨Z3500,(R Z7637 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,(R (R Z7750 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2090,(R Z6090 u116 116),Z2090,Z2090⟩,⟨(R (R Z2906 u104 104) u116 116),Z6990,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4269 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1407,(R Z5331 u86 86),Z1407,Z1407⟩,⟨Z2250,(R Z6486 u92 92),Z2250,Z2250⟩,⟨Z3100,(R (R Z7152 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z618,Z4864,Z618,Z618⟩,⟨(R u88 Z1646 88),Z5538,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6688,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z7434,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4980 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,Z5779,Z1894,Z1894⟩,⟨(R Z2673 u20 20),(R Z6854 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3542,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,(R Z7767 u116 116),(R Z164 u20 20)⟩,⟨Z1268,Z5104,Z1268,Z1268⟩,⟨Z2135,Z6168,Z2135,Z2135⟩,⟨Z2965,Z7014,Z2965,Z2965⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4744 u12 12) u76 76) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1493,(R Z5364 u86 86),Z1493,Z1493⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6542 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3164 127),(R Z7171 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R (R Z4909 u12 12) u76 76),Z669,Z669⟩,⟨Z1736,Z5581,Z1736,Z1736⟩,⟨Z2503,(R Z6729 u68 68),Z2503,Z2503⟩,⟨Z3324,Z7474,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4999 u12 12) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,(R Z5845 u106 106),Z1923,Z1923⟩,⟨Z2750,(R (R Z6882 u68 68) u116 116),Z2750,Z2750⟩,⟨Z3595,(R Z7681 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3847,(R (R Z7799 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1298,Z5145,Z1298,Z1298⟩,⟨Z2152,Z6316,Z2152,Z2152⟩,⟨(R Z3015 u106 106),(R Z7066 u83 83),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4766,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1511,(R Z5386 u86 86),Z1511,Z1511⟩,⟨Z2347,Z6608,Z2347,Z2347⟩,⟨(R u62 Z3202 62),(R (R (R Z7346 u40 40) u83 83) u104 104),(R u62 Z3202 62),(R u62 Z3202 62)⟩⟩,⟨⟨Z707,(R (R (R Z4943 u12 12) u76 76) u86 86),Z707,Z707⟩,⟨Z1798,(R Z5689 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2534 113),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,(R Z7594 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z1023,(R (R Z5017 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1955,(R (R Z5984 u68 68) u92 92),Z1955,Z1955⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R (R Z6925 u40 40) u83 83) u104 104),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3642,(R Z7702 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R Z7731 u116 116),(R u65 Z24 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5042 u12 12) u76 76),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2002 u40 40),Z6058,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),(R Z6977 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z288,Z3882,Z7833,Z288⟩,⟨Z1351,Z5183,Z1351,Z1351⟩,⟨Z2235,(R Z6450 u92 92),Z2235,Z2235⟩,⟨Z3071,Z7128,Z3071,Z3071⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4839,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5486,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2378,(R (R Z6648 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u127 Z3257 127),(R Z7386 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4966 u12 12) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1833,Z5747,Z1833,Z1833⟩,⟨(R u49 Z2610 49),(R Z6837 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,(R Z7641 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,Z7754,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5083 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2104,Z6100,Z2104,Z2104⟩,⟨(R u49 Z2927 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4661 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5340 u86 86),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2259,Z6494,Z2259,Z2259⟩,⟨(R Z3120 u92 92),(R (R Z7156 u40 40) u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z630 15),Z4879,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5547,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6702 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7441 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1900,(R Z5800 u106 106),Z1900,Z1900⟩,⟨(R u49 Z2712 49),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3557,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z194,Z3811,(R (R Z7778 u40 40) u104 104),Z194⟩,⟨Z1280,(R Z5108 u106 106),Z1280,Z1280⟩,⟨Z2140,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2140,Z2140⟩,⟨(R u62 Z2976 62),(R (R Z7020 u40 40) u104 104),(R u62 Z2976 62),(R u62 Z2976 62)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4748 u12 12) u76 76),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1497,(R Z5370 u86 86),Z1497,Z1497⟩,⟨Z2319,Z6552,Z2319,Z2319⟩,⟨(R u62 Z3185 62),(R (R (R Z7300 u40 40) u83 83) u104 104),(R u62 Z3185 62),(R u62 Z3185 62)⟩⟩,⟨⟨Z690,(R (R (R Z4914 u12 12) u76 76) u106 106),Z690,Z690⟩,⟨(R Z1759 u106 106),(R Z5610 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2511 49),(R Z6739 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,Z7488,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5004 u12 12) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1931,Z5853,Z1931,Z1931⟩,⟨(R u62 Z2762 62),Z6891,(R u62 Z2762 62),(R u62 Z2762 62)⟩,⟨Z3615,(R (R Z7685 u92 92) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z249,Z3860,Z7813,Z249⟩,⟨Z1307,(R Z5150 u106 106),Z1307,Z1307⟩,⟨Z2156,(R (R Z6324 u40 40) u104 104),Z2156,Z2156⟩,⟨(R u63 Z3019 63),Z7097,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z455,(R Z4788 u86 86),Z455,Z455⟩,⟨(R u62 Z1515 62),(R (R Z5398 u86 86) u106 106),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2352,Z6628,Z2352,Z2352⟩,⟨(R u63 Z3234 63),(R Z7351 u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z711,(R (R (R Z4947 u12 12) u76 76) u86 86),Z711,Z711⟩,⟨Z1808,Z5708,Z1808,Z1808⟩,⟨(R u49 Z2542 49),(R Z6812 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7603,Z3412,Z3412⟩⟩,⟨⟨Z1039,(R (R (R Z5022 u12 12) u76 76) u106 106),Z1039,Z1039⟩,⟨Z1959,(R (R (R Z6002 u40 40) u68 68) u104 104),Z1959,Z1959⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6931 u83 83),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3651,Z7708,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3719,Z7737,(R (R u65 Z34 65) u81 81)⟩,⟨Z1129,(R (R Z5047 u12 12) u76 76),Z1129,Z1129⟩,⟨(R Z2024 u104 104),Z6068,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2880 u40 40),(R Z6981 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z297 u86 86),(R (R (R Z4059 u12 12) u76 76) u86 86),(R Z7841 u116 116),(R Z297 u86 86)⟩,⟨Z1383,(R Z5316 u86 86),Z1383,Z1383⟩,⟨Z2240,(R (R (R Z6465 u40 40) u92 92) u104 104),Z2240,Z2240⟩,⟨Z3087,Z7133,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z524 15),Z4847,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5515,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2396 u106 106),(R (R Z6652 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3261 127),(R Z7397 u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4971 u12 12) u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5757,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2652,(R Z6843 u68 68),Z2652,Z2652⟩,⟨Z3524,(R Z7646 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,Z7759,(R u1 Z92 1)⟩,⟨Z1236,Z5088,Z1236,Z1236⟩,⟨Z2109,Z6128,Z2109,Z2109⟩,⟨(R u113 Z2946 113),(R Z6998 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4736 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1471,(R Z5352 u86 86),Z1471,Z1471⟩,⟨Z2274,(R (R Z6508 u40 40) u104 104),Z2274,Z2274⟩,⟨Z3124,(R Z7160 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),Z4894,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5559 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2476 u40 40),(R Z6718 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3298 127),(R (R Z7461 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z758,(R (R Z4988 u12 12) u76 76),Z758,Z758⟩,⟨Z1907,(R Z5821 u106 106),Z1907,Z1907⟩,⟨(R u113 Z2731 113),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3827,Z7785,(R u1 Z213 1)⟩,⟨(R Z1286 u81 81),Z5127,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2144,(R Z6276 u83 83),Z2144,Z2144⟩,⟨(R u62 Z2982 62),Z7030,(R u62 Z2982 62),(R u62 Z2982 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4754,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1502,(R (R Z5375 u86 86) u106 106),Z1502,Z1502⟩,⟨Z2330,Z6564,Z2330,Z2330⟩,⟨(R u62 Z3194 62),(R Z7330 u83 83),(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨Z695,(R (R Z4918 u12 12) u76 76),Z695,Z695⟩,⟨(R Z1763 u106 106),Z5655,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2518 49),(R Z6746 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,(R Z7576 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5008 u12 12) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1941,(R Z5954 u68 68),Z1941,Z1941⟩,⟨(R u62 Z2768 62),(R Z6898 u116 116),(R u62 Z2768 62),(R u62 Z2768 62)⟩,⟨Z3619,Z7691,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z261,Z3864,(R (R Z7821 u40 40) u104 104),Z261⟩,⟨Z1321,(R Z5158 u106 106),Z1321,Z1321⟩,⟨Z2189,(R Z6338 u116 116),Z2189,Z2189⟩,⟨(R u63 Z3036 63),(R Z7108 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z478,(R Z4795 u86 86),Z478,Z478⟩,⟨(R u62 Z1519 62),(R Z5408 u86 86),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2358 62),(R (R Z6633 u40 40) u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u63 Z3241 63),(R (R Z7359 u83 83) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,(R (R Z4952 u12 12) u76 76),Z715,Z715⟩,⟨Z1813,Z5721,Z1813,Z1813⟩,⟨(R u49 Z2547 49),(R (R Z6818 u68 68) u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R (R Z7616 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z1063,(R (R Z5026 u12 12) u76 76),Z1063,Z1063⟩,⟨Z1969,(R Z6012 u68 68),Z1969,Z1969⟩,⟨(R u63 Z2814 63),(R Z6959 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3666,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,Z7723,(R u1 Z6 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5033 u12 12) u76 76),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z1974 u104 104),(R Z6028 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6968 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z270,Z3875,(R (R Z7826 u40 40) u104 104),Z270⟩,⟨(R u82 Z1332 82),Z5169,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2217,Z6410,Z2217,Z2217⟩,⟨(R u127 Z3051 127),(R Z7116 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z484,Z4810,Z484,Z484⟩,⟨Z1538,Z5428,Z1538,Z1538⟩,⟨Z2363,(R (R Z6639 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u127 Z3250 127),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z720,(R (R Z4957 u12 12) u76 76),Z720,Z720⟩,⟨Z1820,(R Z5734 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2575 113),(R Z6829 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R Z7634 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,Z7746,(R u1 Z40 1)⟩,⟨(R u88 Z1159 88),(R (R Z5054 u12 12) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,Z6084,Z2083,Z2083⟩,⟨(R (R Z2885 u24 24) u40 40),Z6987,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4084 u12 12) u76 76),(R Z7850 u116 116),(R u15 Z305 15)⟩,⟨Z1395,(R Z5328 u86 86),Z1395,Z1395⟩,⟨Z2245,(R Z6472 u92 92),Z2245,Z2245⟩,⟨Z3095,(R Z7142 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z556 79),Z4859,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,Z5529,Z1629,Z1629⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R Z7431 u92 92) u116 116),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4976 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,(R Z5770 u106 106),Z1873,Z1873⟩,⟨(R Z2670 u20 20),(R Z6851 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3533,(R Z7651 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z148,Z3773,Z7764,Z148⟩,⟨Z1264,Z5099,Z1264,Z1264⟩,⟨(R Z2131 u106 106),Z6156,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),Z7008,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,(R (R Z4741 u12 12) u76 76),Z354,Z354⟩,⟨Z1482,(R Z5360 u86 86),Z1482,Z1482⟩,⟨(R (R Z2291 u76 76) u106 106),Z6528,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),Z7168,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4906 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1733,(R Z5568 u106 106),Z1733,Z1733⟩,⟨Z2493,(R Z6725 u68 68),Z2493,Z2493⟩,⟨Z3318,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1919,(R Z5841 u106 106),Z1919,Z1919⟩,⟨(R u113 Z2743 113),(R Z6877 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3587,(R Z7677 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3832,(R Z7795 u116 116),(R u65 Z232 65)⟩,⟨Z1292,Z5138,Z1292,Z1292⟩,⟨Z2149,(R Z6304 u92 92),Z2149,Z2149⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7058 u83 83),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4763,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1508,(R Z5380 u86 86),Z1508,Z1508⟩,⟨Z2343,Z6584,Z2343,Z2343⟩,⟨(R u62 Z3199 62),(R (R Z7341 u83 83) u92 92),(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩,⟨⟨Z704,(R (R (R Z4940 u12 12) u76 76) u86 86),Z704,Z704⟩,⟨Z1789,Z5663,Z1789,Z1789⟩,⟨(R u113 Z2527 113),(R (R Z6778 u68 68) u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,Z7586,Z3376,Z3376⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5014 u12 12) u76 76) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1948 u40 40),(R Z5978 u68 68),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2782,(R Z6921 u83 83),Z2782,Z2782⟩,⟨Z3637,Z7697,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,(R Z7727 u116 116),(R u65 Z19 65)⟩,⟨Z1085,(R (R (R Z5038 u12 12) u76 76) u106 106),Z1085,Z1085⟩,⟨Z1989,Z6052,Z1989,Z1989⟩,⟨(R u127 Z2847 127),(R Z6973 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z282,Z3879,(R (R (R Z7830 u40 40) u104 104) u116 116),Z282⟩,⟨Z1343,(R Z5175 u106 106),Z1343,Z1343⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z7123,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4819 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5466 u106 106),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u62 Z2368 62),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4962 u12 12) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1827,Z5743,Z1827,Z1827⟩,⟨(R u49 Z2597 49),(R Z6834 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3501,(R Z7638 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3746,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5078 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2093,Z6094,Z2093,Z2093⟩,⟨Z2912,Z6991,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z318 15),(R Z4271 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5333 u86 86) u106 106),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2253,(R Z6488 u92 92),Z2253,Z2253⟩,⟨Z3109,(R (R Z7153 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z619 15),Z4866,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u88 Z1647 88),Z5543,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6694,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7437 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4981 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,Z5784,Z1896,Z1896⟩,⟨Z2700,(R Z6855 u68 68),Z2700,Z2700⟩,⟨Z3543,(R Z7663 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3799,Z7768,(R (R Z165 u12 12) u20 20)⟩,⟨Z1271,Z5105,Z1271,Z1271⟩,⟨Z2137,(R Z6244 u83 83),Z2137,Z2137⟩,⟨(R u62 Z2966 62),(R (R Z7017 u40 40) u104 104),(R u62 Z2966 62),(R u62 Z2966 62)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4745 u12 12) u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1494,(R Z5365 u86 86),Z1494,Z1494⟩,⟨Z2295,(R (R Z6543 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z7295 u83 83) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R (R Z4910 u12 12) u76 76),Z671,Z671⟩,⟨Z1737,Z5588,Z1737,Z1737⟩,⟨(R Z2504 u104 104),(R Z6730 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3325,Z7479,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5000 u12 12) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1924,(R Z5847 u106 106),Z1924,Z1924⟩,⟨Z2753,(R Z6885 u83 83),Z2753,Z2753⟩,⟨Z3596,(R (R Z7682 u92 92) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3848,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u65 Z239 65)⟩,⟨Z1300,Z5146,Z1300,Z1300⟩,⟨Z2153,Z6320,Z2153,Z2153⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z7067 u83 83),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4784 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1512,(R (R Z5390 u86 86) u106 106),Z1512,Z1512⟩,⟨Z2348,Z6612,Z2348,Z2348⟩,⟨(R u62 Z3203 62),(R Z7347 u83 83),(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩,⟨⟨Z708,(R (R (R Z4944 u12 12) u76 76) u86 86),Z708,Z708⟩,⟨Z1799,(R Z5691 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2537 113),(R Z6808 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7595,Z3395,Z3395⟩⟩,⟨⟨Z1025,(R (R Z5018 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1956,(R Z5986 u68 68),Z1956,Z1956⟩,⟨(R Z2802 u86 86),(R Z6927 u83 83),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3644,Z7704,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7732,(R u65 Z25 65)⟩,⟨(R (R Z1099 u18 18) u24 24),(R (R Z5043 u12 12) u76 76),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2015,Z6060,Z2015,Z2015⟩,⟨Z2855,(R Z6978 u92 92),Z2855,Z2855⟩⟩,⟨⟨Z291,Z3885,Z7836,Z291⟩,⟨Z1355,Z5187,Z1355,Z1355⟩,⟨Z2236,(R Z6454 u92 92),Z2236,Z2236⟩,⟨Z3080,(R (R Z7130 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R Z510 u106 106),(R Z4842 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5492 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2383,(R (R Z6649 u40 40) u104 104),Z2383,Z2383⟩,⟨(R u127 Z3258 127),(R Z7387 u83 83),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4968 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1834,Z5750,Z1834,Z1834⟩,⟨(R u113 Z2632 113),(R Z6839 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z7642 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3760,Z7755,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5084 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2105,(R Z6108 u83 83),Z2105,Z2105⟩,⟨(R u49 Z2932 49),Z6995,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4721,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1447,(R Z5341 u86 86),Z1447,Z1447⟩,⟨Z2263,Z6504,Z2263,Z2263⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7157 u40 40) u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4884 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6706 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),Z7443,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4985 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1901,Z5803,Z1901,Z1901⟩,⟨(R u49 Z2717 49),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3560,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3813,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u1 Z200 1)⟩,⟨(R Z1282 u81 81),Z5110,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2141,(R (R (R Z6267 u40 40) u83 83) u104 104),Z2141,Z2141⟩,⟨(R u62 Z2977 62),(R (R Z7021 u40 40) u104 104),(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨Z406,(R (R Z4749 u12 12) u76 76),Z406,Z406⟩,⟨Z1499,(R Z5371 u86 86),Z1499,Z1499⟩,⟨Z2326,Z6556,Z2326,Z2326⟩,⟨(R u62 Z3186 62),(R Z7306 u83 83),(R u62 Z3186 62),(R u62 Z3186 62)⟩⟩,⟨⟨Z691,(R (R Z4915 u12 12) u76 76),Z691,Z691⟩,⟨(R Z1760 u106 106),(R Z5636 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2515 49),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,(R Z7567 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5005 u12 12) u76 76) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1932,Z5863,Z1932,Z1932⟩,⟨(R u62 Z2764 62),Z6892,(R u62 Z2764 62),(R u62 Z2764 62)⟩,⟨Z3616,(R Z7687 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z250,Z3861,(R (R Z7818 u40 40) u104 104),Z250⟩,⟨(R Z1310 u18 18),Z5152,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2157,Z6328,Z2157,Z2157⟩,⟨(R u63 Z3024 63),(R (R Z7100 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z4789 u86 86),Z459,Z459⟩,⟨(R u62 Z1516 62),(R (R Z5399 u86 86) u106 106),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2354 62),(R (R Z6630 u40 40) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u63 Z3235 63),(R Z7352 u83 83),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z712,(R (R (R Z4948 u12 12) u76 76) u86 86),Z712,Z712⟩,⟨Z1809,(R Z5710 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2543 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,(R (R Z7612 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z1046,(R (R Z5023 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1960,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1960,Z1960⟩,⟨Z2806,(R Z6934 u92 92),Z2806,Z2806⟩,⟨Z3661,(R (R Z7712 u40 40) u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3725,Z7739,Z35⟩,⟨Z1141,(R (R Z5048 u12 12) u76 76),Z1141,Z1141⟩,⟨(R Z2025 u104 104),(R (R Z6074 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2881 u24 24),Z6982,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4061 u12 12) u76 76),Z7845,(R Z298 u86 86)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5317 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2241,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2241,Z2241⟩,⟨Z3091,(R Z7134 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z531 15),Z4849,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5516,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2397 u106 106) u126 126),Z6656,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3263 127),Z7412,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5759,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2658,(R Z6844 u68 68),Z2658,Z2658⟩,⟨Z3525,(R Z7647 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R Z7760 u116 116),(R u1 Z104 1)⟩,⟨Z1254,Z5090,Z1254,Z1254⟩,⟨Z2121,(R (R Z6142 u40 40) u104 104),Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z6999,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4737 u12 12) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1478,(R Z5353 u86 86),Z1478,Z1478⟩,⟨Z2276,Z6510,Z2276,Z2276⟩,⟨(R u63 (R u62 Z3125 62) 63),Z7162,(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4898,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5561,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2477,(R Z6720 u68 68),Z2477,Z2477⟩,⟨(R u127 Z3299 127),Z7464,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4989 u12 12) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,Z5828,Z1911,Z1911⟩,⟨(R u113 Z2732 113),(R Z6872 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,(R Z7673 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3828,Z7786,(R u65 Z221 65)⟩,⟨(R Z1287 u81 81),Z5128,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2145,(R Z6280 u83 83),Z2145,Z2145⟩,⟨(R u62 Z2984 62),Z7032,(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨(R u1 Z415 1),Z4756,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1503,(R Z5376 u86 86),Z1503,Z1503⟩,⟨Z2338,Z6566,Z2338,Z2338⟩,⟨(R u62 Z3195 62),(R (R Z7332 u83 83) u92 92),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩,⟨⟨Z696,(R (R Z4919 u12 12) u76 76),Z696,Z696⟩,⟨Z1765,(R Z5656 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2522 49),(R Z6747 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3357,Z7578,Z3357,Z3357⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R (R Z5009 u12 12) u76 76),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1942,(R Z5958 u68 68),Z1942,Z1942⟩,⟨Z2769,Z6899,Z2769,Z2769⟩,⟨Z3620,Z7692,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z262,Z3866,(R (R Z7822 u40 40) u104 104),Z262⟩,⟨(R u82 Z1322 82),Z5160,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2191,Z6342,Z2191,Z2191⟩,⟨(R u63 Z3037 63),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4797 u86 86),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u62 Z1520 62),(R Z5412 u86 86),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2359,(R (R Z6634 u40 40) u104 104),Z2359,Z2359⟩,⟨(R u63 Z3244 63),(R Z7360 u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z716,(R (R Z4953 u12 12) u76 76),Z716,Z716⟩,⟨Z1814,(R Z5725 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2549 49),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R (R Z7617 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z1064,(R (R Z5027 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1970,(R (R Z6018 u68 68) u116 116),Z1970,Z1970⟩,⟨(R u63 Z2815 63),Z6960,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3668,(R (R Z7716 u40 40) u104 104),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35373 ok35373)
