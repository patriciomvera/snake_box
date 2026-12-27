import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s20574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92364077334552) (lf 57349) (lf 57349)) (node (lf 10773348923201055662114) (lf 14093639762) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13893189774) (lf 11408900138) (lf 13893189774) (lf 13893189774)) (lf 8255135803)) (node (node (lf 40133852274697) (lf 92365419806760) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944579064422562) (lf 8560181037701221892104) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1098999269653250196) (lf 8117450199120411656248) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195179)) (node (node (lf 1187857) (lf 12483231802) (lf 1187857) (lf 1187857)) (node (lf 101167352037526) (lf 8560136003903971360780) (lf 101167352037526) (lf 101167352037526)) (node (lf 1990891) (lf 14093533264) (lf 1990891) (lf 1990891)) (lf 3514795)) (node (node (lf 6107389979) (lf 981902372954128470) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 8707610890496253411364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 59930564993069) (lf 10939662412))) (node (node (node (lf 1204363) (lf 7516815384) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 76974940848136) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750395921) (lf 107763548586026) (lf 53331750395921) (lf 53331750395921)) (lf 3252619)) (node (node (lf 7379454313395251101828) (lf 622636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538393350157) (lf 7453151215494289850380) (lf 33538393350157) (lf 33538393350157)) (node (lf 120410684874907) (lf 9003074058645175894072) (lf 120410684874907) (lf 120410684874907)) (lf 3440955)) (node (node (lf 87970662154376) (lf 13825409102) (lf 87970662154376) (lf 87970662154376)) (node (lf 103366643761306) (lf 134149814779916) (lf 103366643761306) (lf 103366643761306)) (lf 15906709733) (lf 3195245)) (node (node (lf 103914386186381) (lf 945832893937762316) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595131529) (lf 101166076067876) (lf 128106595131529) (lf 128106595131529)) (lf 1941732) (lf 756683907336044560))) (node (node (node (lf 4630814725) (lf 11274649640) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061861) (lf 90169080578056) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020456222074355730) (lf 1062950674377408560) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3326221)) (node (node (lf 11476885643) (lf 109959216431148) (lf 11476885643) (lf 11476885643)) (node (lf 11745411214) (lf 6936723446222775697420) (lf 11745411214) (lf 11745411214)) (node (lf 68725718556749) (lf 134153036005436) (lf 68725718556749) (lf 68725718556749)) (lf 3162443)) (node (node (lf 14161436819) (lf 100063612108854) (lf 14161436819) (lf 14161436819)) (node (lf 1614019) (lf 101165002326036) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 3449251)) (node (node (lf 221199) (lf 891802892548751396) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 1062939679261327396) (lf 129207314800843) (lf 129207314800843)) (lf 7852679251) (lf 783705507516235792))) (node (node (node (lf 10134560903) (lf 100066832859176) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 9127198728) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672045637) (lf 1062960569982206000) (lf 64327672045637) (lf 64327672045637)) (lf 3391773)) (node (node (lf 85771571798148) (lf 8053981228) (lf 85771571798148) (lf 85771571798148)) (node (lf 11289920815357025861650) (lf 76971183046668) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 876645) (lf 9002956971651933814852) (lf 876645) (lf 876645)) (lf 3293523)) (node (node (lf 116558702747780) (lf 113256140750924) (lf 116558702747780) (lf 116558702747780)) (node (lf 8412670170696942895236) (lf 1098959680724140052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1049465172316979368) (lf 1597484)) (node (node (lf 6509830173) (lf 12348809272) (lf 6509830173) (lf 6509830173)) (node (lf 44535388872717) (lf 8707691956389057855526) (lf 44535388872717) (lf 44535388872717)) (lf 13724936103172250566740) (lf 79171280273424)))) (node (node (node (node (lf 90119) (lf 109955994976280) (lf 90119) (lf 90119)) (node (lf 92370051022980) (lf 15570108511) (lf 92370051022980) (lf 92370051022980)) (node (lf 53331750412365) (lf 7231952432688632627242) (lf 53331750412365) (lf 53331750412365)) (lf 14020088513050138345532)) (node (node (lf 79791760605864921497911300) (lf 927833889731887144) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 1062924286098538504) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248573974) (lf 111063023042616) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3522863)) (node (node (lf 44532435656717) (lf 13422559304) (lf 44532435656717) (lf 44532435656717)) (node (lf 66524279136281) (lf 107761535320076) (lf 66524279136281) (lf 66524279136281)) (node (lf 8929278100447367282850) (lf 16375513168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3228003)) (node (node (lf 14698127515) (lf 8053981280) (lf 14698127515) (lf 14698127515)) (node (lf 40136939708425) (lf 93469494558756) (lf 40136939708425) (lf 40136939708425)) (lf 62129722466349) (lf 10939662432))) (node (node (node (lf 1597587) (lf 7516979224) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 6272559592575707807752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843385361) (lf 11409162282) (lf 62127843385361) (lf 62127843385361)) (lf 3326211)) (node (node (lf 1138699) (lf 14630469676) (lf 1138699) (lf 1138699)) (node (lf 59927477723173) (lf 6125057699778824273932) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410617757850) (lf 8707746011679214305340) (lf 120410617757850) (lf 120410617757850)) (lf 3195205)) (node (node (lf 5570207763) (lf 14228095060) (lf 5570207763) (lf 5570207763)) (node (lf 68723570745373) (lf 7305649324896429572116) (lf 68723570745373) (lf 68723570745373)) (lf 16443613413) (lf 3375473)) (node (node (lf 103914654638221) (lf 738671709124853780) (lf 103914654638221) (lf 103914654638221)) (node (lf 1044945627757707400) (lf 103365099356196) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7584210991) (lf 783705503087034384))) (node (node (node (lf 13221568645) (lf 927833887449907240) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 747672310303211528) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361361107) (lf 891820483057057840) (lf 133605361361107) (lf 133605361361107)) (lf 3457297)) (node (node (lf 42333143932939) (lf 6443073580) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189333009) (lf 8707610877302113878028) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510666338460) (lf 891820483728162884) (lf 121510666338460) (lf 121510666338460)) (lf 3408207)) (node (node (lf 46731190542357) (lf 963880277192048712) (lf 46731190542357) (lf 46731190542357)) (node (lf 1613893) (lf 8117450179329202356244) (lf 1613893) (lf 1613893)) (lf 66527500755017) (lf 3375485)) (node (node (lf 778255) (lf 1044925280483532836) (lf 778255) (lf 778255)) (node (lf 1053962173196812426) (lf 134151425392676) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8255332403) (lf 109960827043856))) (node (node (node (lf 13355835527) (lf 113260972589096) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 8560117987306438590472) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330785989) (lf 134148203872304) (lf 121510330785989) (lf 121510330785989)) (lf 3178789)) (node (node (lf 5301723143) (lf 900815590502498350) (lf 5301723143) (lf 5301723143)) (node (lf 1089971177395601554) (lf 6789203536828359393292) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942147) (lf 9003002007648207601732) (lf 942147) (lf 942147)) (lf 3359067)) (node (node (lf 5838659603) (lf 116556554731596) (lf 5838659603) (lf 5838659603)) (node (lf 98531217821735768226848834) (lf 127553281785876) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1925227) (lf 1335372)) (node (node (lf 10805813393) (lf 13154115652) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468997) (lf 882796791798988838) (lf 59929625468997) (lf 59929625468997)) (lf 16443539668) (lf 927820695592353808)))) (node (node (node (node (lf 1106053) (lf 8321859608) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1062970465587028060) (lf 1368103) (lf 1368103)) (node (lf 62127843434569) (lf 9002839863767970807850) (lf 62127843434569) (lf 62127843434569)) (lf 1007711)) (node (node (lf 92918464454791) (lf 92367299149864) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124898341) (lf 134149546344456) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430027926) (lf 1062950674377605176) (lf 14430027926) (lf 14430027926)) (lf 3227955)) (node (node (lf 82208726765350394861289480) (lf 13825065036) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639145) (lf 111060070252556) (lf 12416639145) (lf 12416639145)) (node (lf 7047258181) (lf 134154512400466) (lf 7047258181) (lf 7047258181)) (lf 3506535)) (node (node (lf 14698111115) (lf 74771018940424) (lf 14698111115) (lf 14698111115)) (node (lf 57729796874309) (lf 882795691481890852) (lf 57729796874309) (lf 57729796874309)) (lf 110016824881924623630434348) (lf 79172353589264))) (node (node (node (lf 1409359877) (lf 783712104586002460) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 81372987424776) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553901283135817486237712) (lf 127554758180906) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3178761)) (node (node (lf 5033517067) (lf 1015852) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 6936714439023520940044) (lf 1433647) (lf 1433647)) (node (lf 68725987057755) (lf 8117477222917199183932) (lf 68725987057755) (lf 68725987057755)) (lf 3342661)) (node (node (lf 10134659219) (lf 14630715482) (lf 10134659219) (lf 10134659219)) (node (lf 516151) (lf 8707601874500905631764) (lf 516151) (lf 516151)) (lf 16443547813) (lf 3539313)) (node (node (lf 121508719730829) (lf 828743701672427540) (lf 121508719730829) (lf 121508719730829)) (node (lf 50033081294923) (lf 107763145932836) (lf 50033081294923) (lf 50033081294923)) (lf 62129722695729) (lf 927820693310373904))) (node (node (node (lf 11074183301) (lf 92366493286440) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 6936741458422261956616) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206032956583854226) (lf 1044942872669356080) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3490067)) (node (node (lf 81000834017453136196747268) (lf 113256140750892) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62125695672361) (lf 7231889365801174908940) (lf 62125695672361) (lf 62125695672361)) (node (lf 778327) (lf 111063828348996) (lf 778327) (lf 778327)) (lf 3244369)) (node (node (lf 10182981046451145187332) (lf 109959484899400) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 97926681115943859833552900) (lf 8707754996888236507156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129453998121) (lf 3383707)) (node (node (lf 1319055) (lf 1062942977796333610) (lf 1319055) (lf 1319055)) (node (lf 44535388921869) (lf 828753594659766310) (lf 44535388921869) (lf 44535388921869)) (lf 16309182643) (lf 9664593936))) (node (node (node (lf 7305658333200028598407) (lf 11275272232) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 8560136001704948105224) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007206597) (lf 1062977062656868400) (lf 134705007206597) (lf 134705007206597)) (lf 3309861)) (node (node (lf 11745239183) (lf 95665028431918) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 8560117989505461846028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 127556637229126) (lf 1925349) (lf 1925349)) (lf 3244381)) (node (node (lf 14429642887) (lf 7516979276) (lf 14429642887) (lf 14429642887)) (node (lf 118211393167559) (lf 8707908119275567382548) (lf 118211393167559) (lf 118211393167559)) (lf 7181262891) (lf 1335392)) (node (node (lf 319523) (lf 13288333382) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 11140726822) (lf 1695823) (lf 1695823)) (lf 66528306077753) (lf 981863890047156240)))) (node (node (node (node (lf 1597573) (lf 12214255640) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 6789032397843495747592) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750395977) (lf 8560136020396645777450) (lf 53331750395977) (lf 53331750395977)) (lf 14093861976347205419070)) (node (node (lf 110512261111941) (lf 95665028186156) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403964941) (lf 666609713886167052) (lf 59926403964941) (lf 59926403964941)) (node (lf 104576584825608357357895706) (lf 129754720993336) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522871)) (node (node (lf 88520417976457) (lf 983116) (lf 88520417976457) (lf 88520417976457)) (node (lf 94905178124558541550600218) (lf 1062926485121794060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 134155988795496) (lf 7315693605) (lf 7315693605)) (lf 3228009)) (node (node (lf 85837127663781805736280084) (lf 990866691188293640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12101532530700077023240) (lf 1044925280483147812) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 15906717924) (lf 6420223621556246741008))) (node (node (node (lf 2483134469) (lf 927827292662120476) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 6125057697579801018376) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618214931) (lf 882806686598234160) (lf 50033618214931) (lf 50033618214931)) (lf 3326217)) (node (node (lf 11476770955) (lf 109956263641132) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 8560027917512914272268) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057749) (lf 1044938474622943292) (lf 68725987057749) (lf 68725987057749)) (lf 3260743)) (node (node (lf 12013723795) (lf 1015904) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 8707628896098669903892) (lf 565315) (lf 565315)) (lf 7047274535) (lf 3342709)) (node (node (lf 8117414155484147122316) (lf 9932890132) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233317385855918146) (lf 111061680865316) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 13577312605488510992432) (lf 95667175669776))) (node (node (node (lf 2617319431) (lf 6715398561528040243240) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 846751500763267080) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132995624981) (lf 1044943972181000240) (lf 51132995624981) (lf 51132995624981)) (lf 3326229)) (node (node (lf 702640716170477700) (lf 116556554731564) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11216124826914795126824) (lf 828739301008605196) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1585320401457348640) (lf 1044942872669454404) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3162451)) (node (node (lf 954848892909928580) (lf 963880277863219272) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377182341) (lf 9932767252) (lf 125908377182341) (lf 125908377182341)) (lf 128108608430249) (lf 11275624488)) (node (node (lf 87971266216078) (lf 127550328922160) (lf 87971266216078) (lf 87971266216078)) (node (lf 59929625469003) (lf 1044926379994775590) (lf 59929625469003) (lf 59929625469003)) (lf 68727597867093) (lf 7600959357463881646096))) (node (node (node (lf 40133315338247) (lf 900812289551695912) (lf 40133315338247) (lf 40133315338247)) (node (lf 90068884478223274941366282) (lf 107761266884616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098999269653364932) (lf 103366441533496) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227943)) (node (node (lf 11745222791) (lf 95665565597742) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 7305757406889440149516) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925351) (lf 1062960569982255178) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 10330428900450345598996) (lf 113257751511118) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486466157489772093634) (lf 7231871364596804927524) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1941613) (lf 983107)) (node (node (lf 1368227) (lf 13556768842) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929432590) (lf 129753513033766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389615731) (lf 79173159616528))))) (node (node (node (node (node (lf 90117) (lf 92366493253656) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1044950569250971730) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893157006) (lf 1044928579018031146) (lf 13893157006) (lf 13893157006)) (lf 68727329366109)) (node (node (lf 40134926016521) (lf 92366493548584) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053937981793255562) (lf 8707754990291166740488) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 8707746009480191049784) (lf 1761367) (lf 1761367)) (lf 3244331)) (node (node (lf 44531361898505) (lf 13422395464) (lf 44531361898505) (lf 44531361898505)) (node (lf 100617260679318) (lf 8707709956493916209164) (lf 100617260679318) (lf 100617260679318)) (node (lf 1925315) (lf 14764703824) (lf 1925315) (lf 1925315)) (lf 3539297)) (node (node (lf 10537361555) (lf 117655261151318) (lf 10537361555) (lf 10537361555)) (node (lf 1646665) (lf 765702099828031524) (lf 1646665) (lf 1646665)) (lf 62129722662989) (lf 8322121795))) (node (node (node (lf 1335435) (lf 8322121752) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 8117197971152999383048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843418129) (lf 8560172049193664806954) (lf 62127843418129) (lf 62127843418129)) (lf 3285391)) (node (node (lf 900812293645844612) (lf 13825065004) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477755949) (lf 81373255860236) (lf 59927477755949) (lf 59927477755949)) (node (lf 990912328639266970) (lf 7453367414664683094076) (lf 990912328639266970) (lf 990912328639266970)) (lf 3350935)) (node (node (lf 1204243) (lf 119860995244116) (lf 1204243) (lf 1204243)) (node (lf 102816283967642) (lf 8707908114877520871436) (lf 102816283967642) (lf 102816283967642)) (lf 16443580645) (lf 3244397)) (node (node (lf 88521223348365) (lf 9396019212) (lf 88521223348365) (lf 88521223348365)) (node (lf 127556839325892) (lf 8560118002699601379364) (lf 127556839325892) (lf 127556839325892)) (lf 7584211051) (lf 7600815242275805528080))) (node (node (node (lf 9463472261) (lf 819747494782402600) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 8560027915313891016712) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410953392339) (lf 12616958000) (lf 120410953392339) (lf 120410953392339)) (lf 3375377)) (node (node (lf 13624500363) (lf 109959484866604) (lf 13624500363) (lf 13624500363)) (node (lf 26941189365801) (lf 7231871351402665394188) (lf 26941189365801) (lf 26941189365801)) (node (lf 105181121531399715726983244) (lf 8707854098070271393852) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3195211)) (node (node (lf 7748434236364146507923) (lf 954865381221695546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630403) (lf 882786896194338836) (lf 1630403) (lf 1630403)) (lf 15503777959) (lf 3506553)) (node (node (lf 778267) (lf 909817291058266148) (lf 778267) (lf 778267)) (node (lf 120410416439435) (lf 115459727441956) (lf 120410416439435) (lf 120410416439435)) (lf 7852679219) (lf 783705508053106704))) (node (node (node (lf 11208302727) (lf 102265856147496) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 1044909887320358920) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132995510293) (lf 655408) (lf 51132995510293) (lf 51132995510293)) (lf 3440925)) (node (node (lf 3154255887) (lf 100067235512366) (lf 3154255887) (lf 3154255887)) (node (lf 102816619585683) (lf 9395634188) (lf 102816619585683) (lf 102816619585683)) (node (lf 876647) (lf 127556503011396) (lf 876647) (lf 876647)) (lf 3342675)) (node (node (lf 1237015) (lf 113257214492748) (lf 1237015) (lf 1237015)) (node (lf 1026937276495052932) (lf 115458653700116) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1049465172316979368) (lf 10939662380)) (node (node (lf 2214797329) (lf 12617244732) (lf 2214797329) (lf 2214797329)) (node (lf 59929625501773) (lf 846767994779959334) (lf 59929625501773) (lf 59929625501773)) (lf 16443654372) (lf 79172354015248)))) (node (node (node (node (lf 155655) (lf 5100634136) (lf 155655) (lf 155655)) (node (lf 125355601207458) (lf 15838576735) (lf 125355601207458) (lf 125355601207458)) (node (lf 62127843434573) (lf 7305739408983605051434) (lf 62127843434573) (lf 62127843434573)) (lf 14020088509751603462204)) (node (node (lf 79791760605869319544422404) (lf 963862686750916648) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350187) (lf 120955406614536) (lf 33538393350187) (lf 33538393350187)) (node (lf 118211661586583) (lf 12348686392) (lf 118211661586583) (lf 118211661586583)) (lf 3211569)) (node (node (lf 44533509398541) (lf 13422690376) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524279021593) (lf 8560172032700990390284) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876069) (lf 1062970465587003472) (lf 1876069) (lf 1876069)) (lf 3260771)) (node (node (lf 12550627475) (lf 630578720997998600) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874311) (lf 8707628904894762926116) (lf 57729796874311) (lf 57729796874311)) (lf 68726792233005) (lf 756683904919994384))) (node (node (node (lf 7158066364012550996100) (lf 8322416664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 6567707497755597504520) (lf 1384489) (lf 1384489)) (node (lf 62128917192721) (lf 990885382684540970) (lf 62128917192721) (lf 62128917192721)) (lf 3350935)) (node (node (lf 1812045835) (lf 786476) (lf 1812045835) (lf 1812045835)) (node (lf 59926403915789) (lf 6272631652368769122316) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810525) (lf 891816085681651772) (lf 1810525) (lf 1810525)) (lf 3227973)) (node (node (lf 5570256915) (lf 14362083414) (lf 5570256915) (lf 5570256915)) (node (lf 12685107357) (lf 7453223277486374420500) (lf 12685107357) (lf 12685107357)) (lf 15906676933) (lf 3457393)) (node (node (lf 103914386137229) (lf 747678908379611156) (lf 103914386137229) (lf 103914386137229)) (node (lf 127556839325832) (lf 8707709969688055742500) (lf 127556839325832) (lf 127556839325832)) (lf 7449731119) (lf 9664036880))) (node (node (node (lf 10000375941) (lf 954855485616783400) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 91268592222216) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410819158163) (lf 909834881834975280) (lf 120410819158163) (lf 120410819158163)) (lf 3490065)) (node (node (lf 24740957921293) (lf 7516815404) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695688745) (lf 765688905688498188) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832795804) (lf 108864805060676) (lf 14832795804) (lf 14832795804)) (lf 3457359)) (node (node (lf 10182981046451145187346) (lf 109957605851208) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 97926681115943860034904130) (lf 9002893894868871446548) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 66527500754985) (lf 3391869)) (node (node (lf 86441664369572614215221262) (lf 1062939679261450276) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 8707908128071660404772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7718199347) (lf 9664299024))) (node (node (node (lf 11208417415) (lf 119858042454056) (lf 11208417415) (lf 11208417415)) (node (lf 828755251310133384) (lf 8707691939896383438856) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510330785941) (lf 15570108464) (lf 121510330785941) (lf 121510330785941)) (lf 3195173)) (node (node (lf 5301985295) (lf 927837185985052718) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376418857106) (lf 6936804511016068513804) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 942115) (lf 8707908145663846449220) (lf 942115) (lf 942115)) (lf 3391835)) (node (node (lf 12282159251) (lf 117654187327564) (lf 12282159251) (lf 12282159251)) (node (lf 98530627489893313900199942) (lf 129752305074196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8255283307) (lf 13826023502)) (node (node (lf 1319069) (lf 1044942872669577284) (lf 1319069) (lf 1319069)) (node (lf 51132458639373) (lf 107763280150566) (lf 51132458639373) (lf 51132458639373)) (lf 8121147479) (lf 927820696129224720)))) (node (node (node (node (lf 1138821) (lf 11677319192) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1062977062656868447) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192783) (lf 7231970447087142141994) (lf 62128917192783) (lf 62128917192783)) (lf 974959)) (node (node (lf 110510650499207) (lf 11677319212) (lf 110510650499207) (lf 110510650499207)) (node (lf 24741897609229) (lf 8707908112678497615880) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211594469526) (lf 115461069619256) (lf 118211594469526) (lf 118211594469526)) (lf 3277107)) (node (node (lf 82209907429036952849072140) (lf 14227767372) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416630952) (lf 8707773006888699510796) (lf 12416630952) (lf 12416630952)) (node (lf 7047258149) (lf 9003002015344788996178) (lf 7047258149) (lf 7047258149)) (lf 3539303)) (node (node (lf 14698373275) (lf 909801897895477256) (lf 14698373275) (lf 14698373275)) (node (lf 44535120437257) (lf 909817289648767012) (lf 44535120437257) (lf 44535120437257)) (lf 110016824868412175078228012) (lf 6420169578360718196752))) (node (node (node (lf 2483101701) (lf 10469965852) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 8117233999950018412552) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553901350691461298487312) (lf 129753781469226) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3211529)) (node (node (lf 80396297311661228071944203) (lf 900819985864507436) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26941189349415) (lf 7231862344203410636812) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725718605909) (lf 8707773033276978577468) (lf 68725718605909) (lf 68725718605909)) (lf 3162439)) (node (node (lf 10403094675) (lf 14630748250) (lf 10403094675) (lf 10403094675)) (node (lf 516143) (lf 9002749779680795328532) (lf 516143) (lf 516143)) (lf 15369543845) (lf 3178869)) (node (node (lf 6936696433977169445004) (lf 891794096455729172) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979639883) (lf 8560172045895129923620) (lf 58829979639883) (lf 58829979639883)) (lf 62129722499121) (lf 79171280011280))) (node (node (node (lf 13221666949) (lf 92367030157352) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 8707628889501600137224) (lf 57728185999369) (lf 57728185999369)) (node (lf 1744981) (lf 1062957271447273520) (lf 1744981) (lf 1744981)) (lf 3178773)) (node (node (lf 86321394720907) (lf 113257214492716) (lf 86321394720907) (lf 86321394720907)) (node (lf 62125695672337) (lf 93467883945996) (lf 62125695672337) (lf 62125695672337)) (node (lf 778319) (lf 8560199085085080240196) (lf 778319) (lf 778319)) (lf 3260753)) (node (node (lf 117108525670547) (lf 927851480844189768) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377215173) (lf 111060607123476) (lf 125908377215173) (lf 125908377215173)) (lf 66527500509225) (lf 3539327)) (node (node (lf 1269911) (lf 6375997488) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 909818389160394790) (lf 51132458688581) (lf 51132458688581)) (lf 2007157) (lf 9664659472))) (node (node (node (lf 1122313) (lf 11275305000) (lf 1122313) (lf 1122313)) (node (lf 1044936279962452104) (lf 8707709954294892953608) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121510330671253) (lf 101167015591986) (lf 121510330671253) (lf 121510330671253)) (lf 3326245)) (node (node (lf 13892722831) (lf 927837187193028654) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 8707691942095406694412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 8707908146763358076998) (lf 1990885) (lf 1990885)) (lf 3277149)) (node (node (lf 14429905047) (lf 8053850188) (lf 14429905047) (lf 14429905047)) (node (lf 127007486189767) (lf 9003074038853966594068) (lf 127007486189767) (lf 127007486189767)) (lf 15906726091) (lf 1335408)) (node (node (lf 352291) (lf 990900776048754758) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 1044926379995037734) (lf 44535523139655) (lf 44535523139655)) (lf 1693419988264583224) (lf 79172354179088)))) (node (node (node (node (lf 1138823) (lf 622616) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 6936606350433440595976) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843418185) (lf 8707709972986590625834) (lf 62127843418185) (lf 62127843418185)) (lf 3162371)) (node (node (lf 110512261177481) (lf 12214255660) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538393350181) (lf 6567707499954620760076) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510733439179) (lf 134152767569976) (lf 121510733439179) (lf 121510733439179)) (lf 3178809)) (node (node (lf 720655664502898824) (lf 1015884) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399648939) (lf 120955675049996) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 134156257230956) (lf 7852564549) (lf 7852564549)) (lf 3309929)) (node (node (lf 85837127663781805736280076) (lf 1062924286098661384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128106595147973) (lf 1062939679261065252) (lf 128106595147973) (lf 128106595147973)) (lf 15906717924) (lf 92368640737296))) (node (node (node (lf 4630618117) (lf 963856088607408156) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 738665108900970504) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222141603906) (lf 945857082320945200) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3440907)) (node (node (lf 13624254603) (lf 927851479636181036) (lf 13624254603) (lf 13624254603)) (node (lf 96218677297294) (lf 8707601870102859120652) (lf 96218677297294) (lf 96218677297294)) (node (lf 68725987057741) (lf 1062952873400860732) (lf 68725987057741) (lf 68725987057741)) (lf 3293511)) (node (node (lf 14161207443) (lf 983152) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 828743699055116308) (lf 581699) (lf 581699)) (lf 6912794663) (lf 3252619)) (node (node (lf 8117414157133615890572) (lf 1044916484390510612) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99739700883462732043010058) (lf 11006509092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13577312605488510795824) (lf 783705505100316688))) (node (node (node (lf 4764803079) (lf 7379481348182792060968) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402149) (lf 882780298319101960) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327135158341) (lf 1062958370958917680) (lf 64327135158341) (lf 64327135158341)) (lf 3375385)) (node (node (lf 79174300680324) (lf 117655261069356) (lf 79174300680324) (lf 79174300680324)) (node (lf 91882494582086001678942224) (lf 846753699786522636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12986944728738600452128) (lf 1062957271447371844) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195219)) (node (node (lf 116558702747794) (lf 981894676372734024) (lf 116558702747794) (lf 116558702747794)) (node (lf 1026937276696404162) (lf 990873288056635412) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 128108474212521) (lf 360483)) (node (node (lf 1318945) (lf 129749620613168) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 1062940778772693030) (lf 59928551710733) (lf 59928551710733)) (lf 112434676557187077582389332) (lf 900799096754339856))) (node (node (node (lf 40133852209159) (lf 900812290893873192) (lf 40133852209159) (lf 40133852209159)) (node (lf 90068884532266470469812234) (lf 8560172030501967134728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 990909030104334484) (lf 8707709980683172020280) (lf 990909030104334484) (lf 990909030104334484)) (lf 3309863)) (node (node (lf 13892706439) (lf 95665834033198) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 7453331359479384997900) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 129755928952906) (lf 1990887) (lf 1990887)) (lf 3440993)) (node (node (lf 10330428900450345598984) (lf 113257751642190) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7896134315035445444742) (lf 747687703466000420) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129722712141) (lf 1597564)) (node (node (lf 1400995) (lf 1044946171204460618) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 8707908129171172032550) (lf 113813078204559) (lf 113813078204559)) (lf 8389615723) (lf 92361929850904))))) (node (node (node (node (node (lf 155653) (lf 95660598984728) (lf 155653) (lf 155653)) (node (lf 10773348921001831055364) (lf 1062964968028889170) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813011087502) (lf 1062942977795948586) (lf 113813011087502) (lf 113813011087502)) (lf 68727329366077)) (node (node (lf 40134926082057) (lf 92367030419496) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944578863022218) (lf 9127460872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12617996332616565440534) (lf 108863999754296) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3375405)) (node (node (lf 26939175837705) (lf 113263120072776) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 7453367388276404027404) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 15570108496) (lf 1925283) (lf 1925283)) (lf 3162467)) (node (node (lf 10537361547) (lf 117656066457686) (lf 10537361547) (lf 10537361547)) (node (lf 44535120453701) (lf 7231889378995314442276) (lf 44535120453701) (lf 44535120453701)) (lf 68727060930637) (lf 117658683703382))) (node (node (node (lf 1597579) (lf 113257214492696) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 8707493781512778776584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192777) (lf 8707746001783609655338) (lf 62128917192777) (lf 62128917192777)) (lf 3293443)) (node (node (lf 900812294115631238) (lf 14227767340) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 59926672416781) (lf 8707529812508821061644) (lf 59926672416781) (lf 59926672416781)) (node (lf 120960977617050) (lf 882808886426894396) (lf 120960977617050) (lf 120960977617050)) (lf 3547567)) (node (node (lf 1812111379) (lf 14227865684) (lf 1812111379) (lf 1812111379)) (node (lf 1548349) (lf 9003074034455920082956) (lf 1548349) (lf 1548349)) (lf 15638241477) (lf 3342701)) (node (node (lf 103914654638229) (lf 1044912086343999500) (lf 103914654638229) (lf 103914654638229)) (node (lf 110514207752328) (lf 8707691955289546227748) (lf 110514207752328) (lf 110514207752328)) (lf 7584211047) (lf 756683908678221840))) (node (node (node (lf 10000343173) (lf 900812289283031080) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 9002749773083725561864) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605092925651) (lf 1044938474622779440) (lf 133605092925651) (lf 133605092925651)) (lf 3408145)) (node (node (lf 1155085) (lf 113254932774956) (lf 1155085) (lf 1155085)) (node (lf 26941189365777) (lf 91268860657676) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510733455517) (lf 8707908141265799938108) (lf 121510733455517) (lf 121510733455517)) (lf 3244363)) (node (node (lf 1220629) (lf 927851479636213832) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 7748515297854340235284) (lf 1663171) (lf 1663171)) (lf 1908841) (lf 3187075)) (node (node (lf 188431) (lf 945846088077295652) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 127554355527716) (lf 981897982089117834) (lf 981897982089117834)) (lf 7986896947) (lf 783705508321542160))) (node (node (node (lf 13355786375) (lf 109962437656616) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160357) (lf 1062924286098276360) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327672045589) (lf 127550328799280) (lf 64327672045589) (lf 64327672045589)) (lf 3359007)) (node (node (lf 5301739535) (lf 11677859886) (lf 5301739535) (lf 5301739535)) (node (lf 837769598262853778) (lf 1044912086343614476) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942183) (lf 129755526299716) (lf 942183) (lf 942183)) (lf 3359063)) (node (node (lf 3691192343) (lf 113257751363660) (lf 3691192343) (lf 3691192343)) (node (lf 1630279) (lf 8117513229723985657876) (lf 1630279) (lf 1630279)) (lf 128108541313192) (lf 11678277678)) (node (node (lf 6509830169) (lf 1062952873400983612) (lf 6509830169) (lf 6509830169)) (node (lf 51132727140365) (lf 8707709970787567370278) (lf 51132727140365) (lf 51132727140365)) (lf 16443654356) (lf 79172890886160)))) (node (node (node (node (lf 155659) (lf 7516553240) (lf 155659) (lf 155659)) (node (lf 1026913085091496068) (lf 16375513183) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523155985) (lf 101166478721066) (lf 44535523155985) (lf 44535523155985)) (lf 1007735)) (node (node (lf 79791760605869320014209030) (lf 92366493712424) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 127552476479496) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430126278) (lf 990893079265935416) (lf 14430126278) (lf 14430126278)) (lf 3244337)) (node (node (lf 44533509398537) (lf 13422755912) (lf 44533509398537) (lf 44533509398537)) (node (lf 1405154423445192728) (lf 8707745985290935238668) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 7315726437) (lf 1098999263142838352) (lf 7315726437) (lf 7315726437)) (lf 3309923)) (node (node (lf 14698111123) (lf 666607518017028104) (lf 14698111123) (lf 14698111123)) (node (lf 44535120453641) (lf 828752495148138532) (lf 44535120453641) (lf 44535120453641)) (lf 110016824881924623630630956) (lf 9663873040))) (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 6936642379230459625480) (lf 26940786663461) (lf 26940786663461)) (node (lf 101553901350691461298487368) (lf 1044928579018293290) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 3449251)) (node (node (lf 2885787659) (lf 917548) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 738667307924226060) (lf 59927477723149) (lf 59927477723149)) (node (lf 53332555817045) (lf 8560181066288524214332) (lf 53332555817045) (lf 53332555817045)) (lf 3260741)) (node (node (lf 5570453523) (lf 14362214486) (lf 5570453523) (lf 5570453523)) (node (lf 12685099164) (lf 738671708118220820) (lf 12685099164) (lf 12685099164)) (lf 15906676901) (lf 3482023)) (node (node (lf 121506572181645) (lf 81370236190740) (lf 121506572181645) (lf 121506572181645)) (node (lf 127556839309448) (lf 7453367401470543560740) (lf 127556839309448) (lf 127556839309448)) (lf 62129856913457) (lf 900799095143497744))) (node (node (node (lf 11074117765) (lf 963862685005742120) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 8560036922513145774088) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605361377491) (lf 107757508788272) (lf 133605361377491) (lf 133605361377491)) (lf 3522833)) (node (node (lf 42333143965709) (lf 8053686316) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695688721) (lf 6789167508031340363788) (lf 62125695688721) (lf 62125695688721)) (node (lf 794719) (lf 8560181070686570725444) (lf 794719) (lf 794719)) (lf 3178833)) (node (node (lf 10182981044251920580612) (lf 109958679593032) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926681079912863791333380) (lf 7453376399873705295892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528037642313) (lf 3416479)) (node (node (lf 1319067) (lf 909820589593149482) (lf 1319067) (lf 1319067)) (node (lf 44535388921925) (lf 6936741474914936373286) (lf 44535388921925) (lf 44535388921925)) (lf 16443662547) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 11275075624) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468516) (lf 7305757404690416893960) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 134704470319301) (lf 15838576688) (lf 134704470319301) (lf 134704470319301)) (lf 3227941)) (node (node (lf 9731956875) (lf 954858784151928878) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 7231952416195958210572) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 106994141370981130044981282) (lf 13288210502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178845)) (node (node (lf 14429642899) (lf 117655261069388) (lf 14429642899) (lf 14429642899)) (node (lf 98531217785703672605851654) (lf 134150351650836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315742795) (lf 14227767331)) (node (node (lf 1319057) (lf 909835982755938374) (lf 1319057) (lf 1319057)) (node (lf 59928551661581) (lf 8560172046994641551398) (lf 59928551661581) (lf 59928551661581)) (lf 8121147447) (lf 963849491537641488)))) (node (node (node (node (lf 1204357) (lf 95663954444312) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 5460866824533992112136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412305) (lf 846770193803214890) (lf 53331750412305) (lf 53331750412305)) (lf 974943)) (node (node (lf 92918464454789) (lf 900815587817930796) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964965) (lf 6051198665889813790732) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794139) (lf 120958627840056) (lf 1794139) (lf 1794139)) (lf 3359031)) (node (node (lf 82209907429036952849072136) (lf 786508) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 9395896332) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 127558113624156) (lf 7852630117) (lf 7852630117)) (lf 3178857)) (node (node (lf 1286173) (lf 945830694914506760) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 90165322580004) (lf 57729259970569) (lf 57729259970569)) (lf 110016824881924623227781164) (lf 702640714223419408))) (node (node (node (lf 4630585349) (lf 819740901605031964) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061863) (lf 8707529810309797806088) (lf 31339370061863) (lf 31339370061863)) (node (lf 101553901350691461298454544) (lf 134151828045866) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3260681)) (node (node (lf 9597722763) (lf 100060658843692) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 738667310071709708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725718605853) (lf 12617121852) (lf 68725718605853) (lf 68725718605853)) (lf 3211591)) (node (node (lf 12013707411) (lf 917600) (lf 12013707411) (lf 12013707411)) (node (lf 1548473) (lf 91269397528596) (lf 1548473) (lf 1548473)) (lf 9003074085041038983332) (lf 3277173)) (node (node (lf 8117414157133615939732) (lf 909808494965243924) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 50033081278475) (lf 8707745998485074772004) (lf 50033081278475) (lf 50033081278475)) (lf 62129454063665) (lf 79172353753104))) (node (node (node (lf 13221798021) (lf 92367298592808) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826477860678582280) (lf 801715503818473480) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 51132995625029) (lf 108857020432432) (lf 51132995625029) (lf 51132995625029)) (lf 3277077)) (node (node (lf 86321394720901) (lf 981901273039798316) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695639569) (lf 8560054939110678544396) (lf 62125695639569) (lf 62125695639569)) (node (lf 1585320401457348688) (lf 8707773037675025088580) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293521)) (node (node (lf 117108525670533) (lf 927851481917931592) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111478853765) (lf 8707773011286746021908) (lf 117111478853765) (lf 117111478853765)) (lf 108807456308923179341512744) (lf 13087408144)) (node (node (lf 1269903) (lf 778288) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 91264834207782) (lf 59928551710789) (lf 59928551710789)) (lf 68727597867123) (lf 9664692240))) (node (node (node (lf 13745036271623) (lf 819747496258879528) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400875) (lf 7305793433487435923464) (lf 1400875) (lf 1400875)) (node (lf 134705007206549) (lf 11946033202) (lf 134705007206549) (lf 134705007206549)) (lf 3162407)) (node (node (lf 11745222795) (lf 963865984212058158) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730988573316399126) (lf 9002839847275296391180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876163) (lf 13556645962) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 963870385950048390) (lf 8053981260) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 113812943986823) (lf 747687701318516772) (lf 113812943986823) (lf 113812943986823)) (lf 15906726059) (lf 1597552)) (node (node (lf 417827) (lf 1044943972181205062) (lf 417827) (lf 417827)) (node (lf 61028331806795) (lf 1062940778772955174) (lf 61028331806795) (lf 61028331806795)) (lf 1693419988264484920) (lf 79172891050000)))) (node (node (node (node (lf 1204359) (lf 917528) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 7305541231908302716936) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388905489) (lf 7453367404769078444074) (lf 44535388905489) (lf 44535388905489)) (lf 3187075)) (node (node (lf 756683911430455428) (lf 12482723884) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055082509) (lf 6936642381429482881036) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510733439131) (lf 8707854095871248138296) (lf 121510733439131) (lf 121510733439131)) (lf 3277113)) (node (node (lf 87970662170764) (lf 13825212494) (lf 87970662170764) (lf 87970662170764)) (node (lf 103916399583387) (lf 127552744914956) (lf 103916399583387) (lf 103916399583387)) (lf 7852564517) (lf 3342697)) (node (node (lf 86322065875085) (lf 738667311078342668) (lf 86322065875085) (lf 86322065875085)) (node (lf 110514274869385) (lf 801730898994544676) (lf 110514274869385) (lf 110514274869385)) (lf 1941738) (lf 6715371526736136437776))) (node (node (node (lf 2483200005) (lf 85769960947740) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 6789140484234552836104) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438002440724053245970) (lf 12348489776) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3244301)) (node (node (lf 11476787339) (lf 109957605818412) (lf 11476787339) (lf 11476787339)) (node (lf 11745444006) (lf 6272640659568023879692) (lf 11745444006) (lf 11745444006)) (node (lf 53332555702301) (lf 127555966140476) (lf 53332555702301) (lf 53332555702301)) (lf 3342663)) (node (node (lf 12013756563) (lf 1015920) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 9932505108) (lf 614467) (lf 614467)) (lf 108203214782563847118569510) (lf 3375481)) (node (node (lf 270363) (lf 1062930883168428052) (lf 270363) (lf 270363)) (node (lf 99740291179273090748661770) (lf 990882084149657636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13577312605488242360368) (lf 7600842263873569800208))) (node (node (node (lf 4765048839) (lf 783718700582027304) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 909801896485978120) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734814781461) (lf 111056043720752) (lf 46734814781461) (lf 46734814781461)) (lf 3424537)) (node (node (lf 85771571798154) (lf 7516979244) (lf 85771571798154) (lf 85771571798154)) (node (lf 11216124826914660876304) (lf 882782497342357516) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1585320401457250336) (lf 115461874925636) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227987)) (node (node (lf 116558232961156) (lf 109958679756872) (lf 116558232961156) (lf 116558232961156)) (node (lf 954873085387358340) (lf 1044916484390387732) (lf 954873085387358340) (lf 954873085387358340)) (lf 128108541542600) (lf 1335340)) (node (node (lf 2214830105) (lf 1062947375842844722) (lf 2214830105) (lf 2214830105)) (node (lf 51132727140421) (lf 101166210285606) (lf 51132727140421) (lf 51132727140421)) (lf 13724918087124272316500) (lf 900799097828081680))) (node (node (node (lf 13745036271621) (lf 900812291967615016) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816082649227) (lf 891787498379329544) (lf 102816082649227) (lf 102816082649227)) (node (lf 1098995421161226388) (lf 882806687403638840) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3424553)) (node (node (lf 13892968591) (lf 12214730806) (lf 13892968591) (lf 13892968591)) (node (lf 101167352135846) (lf 846753701128798220) (lf 101167352135846) (lf 101167352135846)) (node (lf 1892547) (lf 134153975529546) (lf 1892547) (lf 1892547)) (lf 3473761)) (node (node (lf 1946378259) (lf 963886874932985940) (lf 1946378259) (lf 1946378259)) (node (lf 8486430125394151096454) (lf 91270471270436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129722712109) (lf 109962102308936)) (node (node (lf 1466531) (lf 1062960569982378058) (lf 1466531) (lf 1466531)) (node (lf 13893189830) (lf 846770192460939306) (lf 13893189830) (lf 13893189830)) (lf 8389615707) (lf 783718697226534936))))) (node (node (node (node (node (lf 286725) (lf 360472) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 14764728412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535523156041) (lf 6936804527508742930474) (lf 44535523156041) (lf 44535523156041)) (lf 68727329235005)) (node (node (lf 79791760533807327459983364) (lf 927833888658145320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633913991695749628042) (lf 1044909887320621064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248672278) (lf 8707755016679445807160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3359023)) (node (node (lf 44531361882121) (lf 116561655005256) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136297) (lf 882782498147827724) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990851) (lf 15838576720) (lf 1990851) (lf 1990851)) (lf 3195235)) (node (node (lf 12550643867) (lf 119854284406874) (lf 12550643867) (lf 12550643867)) (node (lf 57729259987013) (lf 765702101975515172) (lf 57729259987013) (lf 57729259987013)) (lf 68727060930605) (lf 117660831187030))) (node (node (node (lf 1335443) (lf 117655261069336) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 6051198663690790535176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750363153) (lf 9002893906963499352106) (lf 53331750363153) (lf 53331750363153)) (lf 3318163)) (node (node (lf 900812294115631236) (lf 14362001452) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 33538124849165) (lf 9002677717688710758412) (lf 33538124849165) (lf 33538124849165)) (node (lf 120960977551514) (lf 8117450201319434911804) (lf 120960977551514) (lf 120960977551514)) (lf 3178821)) (node (node (lf 3422724115) (lf 14227996756) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860077) (lf 6567779561946705330196) (lf 68723570860077) (lf 68723570860077)) (lf 15638241445) (lf 3285391)) (node (node (lf 121506840682645) (lf 1062926485121916940) (lf 121506840682645) (lf 121506840682645)) (node (lf 1044945627757707400) (lf 846766895268331556) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7584211023) (lf 756683909751963664))) (node (node (node (lf 11074084997) (lf 92364077367336) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 747672308155727880) (lf 31338833158153) (lf 31338833158153)) (node (lf 118211795902611) (lf 1062952873400696880) (lf 118211795902611) (lf 118211795902611)) (lf 3440913)) (node (node (lf 24740152582155) (lf 116553870311468) (lf 24740152582155) (lf 24740152582155)) (node (lf 62125695688749) (lf 8560036924712169029644) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832844956) (lf 9003074060844199149628) (lf 14832844956) (lf 14832844956)) (lf 3359055)) (node (node (lf 15944596496403) (lf 954873077803089992) (lf 15944596496403) (lf 15944596496403)) (node (lf 1728707) (lf 107762072190996) (lf 1728707) (lf 1728707)) (lf 62129454243913) (lf 3219847)) (node (node (lf 778263) (lf 11006631972) (lf 778263) (lf 778263)) (node (lf 1053955576127045770) (lf 129753378816036) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8255332435) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 11274911784) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 101164197019656) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135043605) (lf 129749620490288) (lf 64327135043605) (lf 64327135043605)) (lf 3522847)) (node (node (lf 5301723147) (lf 11677925422) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376620322978) (lf 1062926485121531916) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 942187) (lf 134153572876356) (lf 942187) (lf 942187)) (lf 3424599)) (node (node (lf 5838675991) (lf 116555749425228) (lf 5838675991) (lf 5838675991)) (node (lf 56630687948871) (lf 9002956945263654748180) (lf 56630687948871) (lf 56630687948871)) (lf 128108407095464) (lf 95668451278894)) (node (node (lf 6509830161) (lf 891820484734795844) (lf 6509830161) (lf 6509830161)) (node (lf 59928820162573) (lf 7453367402570055188518) (lf 59928820162573) (lf 59928820162573)) (lf 134706416615636) (lf 927820694518611984)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053424152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 1044956066809110620) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750412361) (lf 8560118005998136262698) (lf 53331750412361) (lf 53331750412361)) (lf 1007727)) (node (node (lf 79791760605869320014209028) (lf 92367030714408) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926672416811) (lf 129751499767816) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430126230) (lf 1044936275599687736) (lf 14430126230) (lf 14430126230)) (lf 3162419)) (node (node (lf 44533509529617) (lf 13422788680) (lf 44533509529617) (lf 44533509529617)) (node (lf 1405189058262794264) (lf 909804095912099852) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 7852597349) (lf 1062977062656868432) (lf 7852597349) (lf 7852597349)) (lf 3424615)) (node (node (lf 12550627467) (lf 738665112055087112) (lf 12550627467) (lf 12550627467)) (node (lf 57729259986953) (lf 846766893926055972) (lf 57729259986953) (lf 57729259986953)) (lf 110016382146554406048989228) (lf 79171279847440))) (node (node (node (lf 872488965) (lf 10469343260) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 7453151213295266594824) (lf 31338833174565) (lf 31338833174565)) (node (lf 101553310987325458780586000) (lf 1062942977796210730) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3383707)) (node (node (lf 5033271307) (lf 983084) (lf 5033271307) (lf 5033271307)) (node (lf 90671650296583557193433100) (lf 6789140486433576091660) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53332555817037) (lf 8707755018878469062716) (lf 53332555817037) (lf 53332555817037)) (lf 3293509)) (node (node (lf 82814444134824463330082835) (lf 14630518874) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 516155) (lf 90169885884436) (lf 516155) (lf 516155)) (lf 16443547845) (lf 3506545)) (node (node (lf 121508719730837) (lf 801722103908155412) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 882795692287361060) (lf 1663051) (lf 1663051)) (lf 62129722695761) (lf 79169937834000))) (node (node (node (lf 13221601413) (lf 92365419544616) (lf 13221601413) (lf 13221601413)) (node (lf 57728186064937) (lf 6789167505832317108232) (lf 57728186064937) (lf 57728186064937)) (node (lf 8929188018558074372242) (lf 13153894448) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3424531)) (node (node (lf 81000834017446539126980612) (lf 954876376337989676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 6936741460621285212172) (lf 26941055115281) (lf 26941055115281)) (node (lf 778331) (lf 909834882237677636) (lf 778331) (lf 778331)) (lf 3211601)) (node (node (lf 10182981046450943836164) (lf 109959216463944) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97926681115941660810297348) (lf 108861583835156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66528037642281) (lf 3359103)) (node (node (lf 1319063) (lf 1044928579018416170) (lf 1319063) (lf 1319063)) (node (lf 59928820162635) (lf 8707628905994274553894) (lf 59928820162635) (lf 59928820162635)) (lf 16443662515) (lf 9664462864))) (node (node (node (lf 13356032135) (lf 11275206696) (lf 13356032135) (lf 13356032135)) (node (lf 1044928033423917192) (lf 846751502105542664) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 117112149942421) (lf 16375513136) (lf 117112149942421) (lf 117112149942421)) (lf 3260709)) (node (node (lf 9731956871) (lf 95663954690094) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 101164465455116) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 1062958370958999622) (lf 1892581) (lf 1892581)) (lf 3195229)) (node (node (lf 12282159239) (lf 119853210615884) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821732469624815622) (lf 9003001981259928535060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315742763) (lf 14362632278)) (node (node (lf 303139) (lf 945864779774967878) (lf 303139) (lf 303139)) (node (lf 59929625468941) (lf 891803991053746214) (lf 59929625468941) (lf 59929625468941)) (lf 7986667575) (lf 963849492611383312)))) (node (node (node (node (lf 1335429) (lf 95665028186136) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 6272523563778688778248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843434513) (lf 103365502009386) (lf 62127843434513) (lf 62127843434513)) (lf 909407)) (node (node (lf 110510650499205) (lf 95662612267052) (lf 110510650499205) (lf 110510650499205)) (node (lf 59927477723179) (lf 6272559594774731063308) (lf 59927477723179) (lf 59927477723179)) (node (lf 51133398278219) (lf 127555697705016) (lf 51133398278219) (lf 51133398278219)) (lf 3424567)) (node (node (lf 79724190736521) (lf 917580) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064487979) (lf 1044912086343876620) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 129757942218856) (lf 7315693637) (lf 7315693637)) (lf 3211625)) (node (node (lf 15944730714125) (lf 9127583752) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874249) (lf 11006246948) (lf 57729796874249) (lf 57729796874249)) (lf 15906717924) (lf 756683905188560912))) (node (node (node (lf 1409392645) (lf 900805692481929244) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 9002677715489687502856) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 8707908131370195288106) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 10403029131) (lf 954865381221548076) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 90169349013516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555767885) (lf 990895278289190972) (lf 53332555767885) (lf 53332555767885)) (lf 3227975)) (node (node (lf 14161191059) (lf 983136) (lf 14161191059) (lf 14161191059)) (node (lf 12617973920) (lf 93468420816916) (lf 12617973920) (lf 12617973920)) (lf 7047274567) (lf 3309941)) (node (node (lf 8117414157133615939724) (lf 945837291984273428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 58829979607051) (lf 108862657576996) (lf 58829979607051) (lf 58829979607051)) (lf 13577312605488510992464) (lf 79172890624016))) (node (node (node (lf 1105927) (lf 95668786282536) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 828737101985349640) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327672045651) (lf 13288128560) (lf 64327672045651) (lf 64327672045651)) (lf 3293461)) (node (node (lf 702640716170477700) (lf 116554675683372) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11215841098488869093392) (lf 8707628891700623392780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12986944728738600452128) (lf 13153992772) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3342673)) (node (node (lf 85771907383428) (lf 954873080219074632) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907571875973) (lf 9002920916466635718676) (lf 125907571875973) (lf 125907571875973)) (lf 108807751456828358694338600) (lf 1335320)) (node (node (lf 1237135) (lf 120952655151152) (lf 1237135) (lf 1237135)) (node (lf 42336231399437) (lf 11140464678) (lf 42336231399437) (lf 42336231399437)) (lf 68727597867109) (lf 900799095412162576))) (node (node (node (lf 22541129293831) (lf 819747498674798632) (lf 22541129293831) (lf 22541129293831)) (node (lf 32438747504683) (lf 882780299124572168) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704470204565) (lf 990889780731052082) (lf 134704470204565) (lf 134704470204565)) (lf 3211559)) (node (node (lf 13892706443) (lf 963865985285799982) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 7231970430594467725324) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876131) (lf 1044946171204337738) (lf 1876131) (lf 1876131)) (lf 3375457)) (node (node (lf 31337759285257) (lf 113257214640206) (lf 31337759285257) (lf 31337759285257)) (node (lf 127008023109831) (lf 6789149506826970382372) (lf 127008023109831) (lf 127008023109831)) (lf 15772246187) (lf 983075)) (node (node (lf 1351843) (lf 1062958370959122502) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465358) (lf 127554489745446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1693419988130267192) (lf 79172891181072)))) (node (node (node (node (lf 1597575) (lf 983064) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 7453115184498247565320) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192781) (lf 882798990822244394) (lf 62128917192781) (lf 62128917192781)) (lf 3219847)) (node (node (lf 900799099506311300) (lf 13422362668) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416805) (lf 7305577262904345001996) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510733373595) (lf 8707908139066776682552) (lf 121510733373595) (lf 121510733373595)) (lf 3359035)) (node (node (lf 87970662170760) (lf 13825343566) (lf 87970662170760) (lf 87970662170760)) (node (lf 103366643826842) (lf 129751768203276) (lf 103366643826842) (lf 103366643826842)) (lf 6778560549) (lf 3178861)) (node (node (lf 103914386186389) (lf 909804096918732812) (lf 103914386186389) (lf 103914386186389)) (node (lf 128106595147913) (lf 97867541135396) (lf 128106595147913) (lf 128106595147913)) (lf 15906717924) (lf 7379454313390888255504))) (node (node (node (lf 4630683653) (lf 783718697226567720) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 738665111048454152) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020455122562727954) (lf 1044936275599491120) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3293453)) (node (node (lf 13624270987) (lf 109958679560236) (lf 13624270987) (lf 13624270987)) (node (lf 11745443982) (lf 6789149493632830849036) (lf 11745443982) (lf 11745443982)) (node (lf 68725987057693) (lf 129754989428796) (lf 68725987057693) (lf 68725987057693)) (lf 3457353)) (node (node (lf 14161240211) (lf 1015928) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 97866467393556) (lf 680003) (lf 680003)) (lf 15638257863) (lf 3424633)) (node (node (lf 778273) (lf 90166329212964) (lf 778273) (lf 778273)) (node (lf 99740291233316286277107722) (lf 1044925280483409956) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 13577312604388730732592) (lf 783705506442493968))) (node (node (node (lf 9597689991) (lf 783718701655769128) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160359) (lf 74772159791112) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327135158293) (lf 13556596784) (lf 64327135158293) (lf 64327135158293)) (lf 3490073)) (node (node (lf 85771370446980) (lf 8053850156) (lf 85771370446980) (lf 85771370446980)) (node (lf 11289920815357227327522) (lf 909804095509233676) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 843877) (lf 8117513256112264724548) (lf 843877) (lf 843877)) (lf 3277139)) (node (node (lf 954848892909928580) (lf 109959485194312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1026930679425286276) (lf 1062930883168305172) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 128108541542568) (lf 548908)) (node (node (lf 2214830097) (lf 12348547128) (lf 2214830097) (lf 2214830097)) (node (lf 59928820162629) (lf 8560118003799113007142) (lf 59928820162629) (lf 59928820162629)) (lf 13724936101522781798484) (lf 927820693310636048))) (node (node (node (lf 22541666230281) (lf 927833887450169384) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199679471754) (lf 108860778528776) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9003002017000365523092) (lf 107764488110136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162411)) (node (node (lf 7600842263877932630150) (lf 12214796342) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101167352135830) (lf 103363488743436) (lf 101167352135830) (lf 101167352135830)) (node (lf 1892515) (lf 8707908148962381332554) (lf 1892515) (lf 1892515)) (lf 3490145)) (node (node (lf 1946378251) (lf 116555749523540) (lf 1946378251) (lf 1946378251)) (node (lf 8486466154191170060422) (lf 8560036937906308562980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792478765) (lf 10939531340)) (node (node (lf 1351717) (lf 778320) (lf 1351717) (lf 1351717)) (node (lf 113813011087502) (lf 93463857463338) (lf 113813011087502) (lf 113813011087502)) (lf 8389615675) (lf 11274616856))))))
set_option maxRecDepth 524288 in
private def p20574 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c00881a91b9b0c740ec4dcb9b7a30346dc806317ba370463f8dbb174214b464c8065190a0e1c29b833b00ae007428583ed069a1a9c30e86b306da0fc46e582a51879372e2968c9907da07c46cc8c9b09ea13c46e4856d078e32226e4c50b069a1a9c30e87050a5a32642768dc90b8618146398d8d18f136f66dc806317ba370463f8dbb174214b464c856f00ca32141c3833b1b32326c2858dbd18f20a5c3028da11b930d342c986ab1b8f1cec3914dbd9b72018c5ee8dc118fe36ec5d0852d193215bc0328c85070e07c419d850b1b86371c57783ed015a0d34353861d0cfe36f413c4dc780c62f74030805f003a004427b84f5035207640d080d71a7a024c61e8239108906a60d48dc58232035a6e1c28f187936ee0318bdd03e2142c6dd4dc183e2142c2998ba11b7708cc1024db980ca321402b801d1b7631fc6dc8dbf8a662e826dcc05700ca3214334861d0cea018c5ee81f10a6e08cc1098db9181a36f61598c3c9b7719c431386af0cd2187435985370676366464d850b09ea13cc1c3836f069e120c229845b089e324a6dcc065190a14dc0318bdd0cd2187433a805703e208cc10982b109ee13c41414db380ca32140318bdd0466142c6d9838b191536de30285de9b6b0ba46394db38cd6187c38b8065190a14dc6d4cd7f0aa936662948c991b3214c45d0852f18fe01042858da90a622e842948db1993236be14f8c3c9b5b363c63f4dab9b4e08126c5c3831b1536a66968da7848a30f26d2c3d507da368e64480bb15dd366633886270d5e14c45d0852f18fe010419c850b1b3236841a64d998a5e31fc2918d989b430f7c64546df8dbe119422f8d9f992a126c64946df8dbe1cd46b785df0c0632526cecba1055600e464d81ef0a16081c1f683390a1613d427986690ce2187431386c10d5e0d446bc845308c2116c5a08c95192604dc228849509363224057856d077d366e15582069b2b05cc17f4d8d89ee13cc18d82ea9b17363464480c3017630345778d8b1b230a641498c990a5a2e826c5cd8d1912364435586210c7a02ec5778d9b0152362c0674d8d9b36142c6ca86af0c4e19c46c68c970a4e14845d08c9903de36141034d8d9b363654353861d0d820ce427780a9004a006c1c38c8506fa0fc41de85710ada303464c80b90a5a2bbc5d08d8d053a30f26c6c571181a02e457786ab0c4218f419c850b015236340674d9b80822e842938d999916365e1c88c969b2b0ce428584ef0152009400d8d95193614a429185311932325c5d0856d070e3614642837d07e20ef4360861d0cd21c7c69685510b1d365619c850b06a2114c6bc846108b62d0464a8c931b2a32141c28c8a9b2b0094279802108a2064422784ef0036004c1be848b01ee07640d3815e9b230ce428584f3004a008405d8aef00760d442298d91190a0e1c64b85231936118422d8c951b27324c24d84509b23114c27984ef004a008400d837d0786322c22883911926325c22d8523193536062938c970a6631fc6c08d8f8722322a6c0c52d193215bc2998c7f0672149c64b834d0d5618843918d809b1b1abc31386710d56188439186a70c3a1b040548d8d174214b464c856d0b1e0ef420b8c8a9b1b040400d80131a5a08ac0508a67020a30f26c5c0bb15de322c0858c3c9b1314cc5d08039040d361e2958c990a662e846c28525192e142c27780a9067a322c2d78d830b1e35141de4d85852a0aac60680b915dd360e012801b07e20fcc1be8c849b03163c6bfc5b1187935f600d8013013d080e01d81f30526147c1014d7b867235e45a0802100260d2c1a684610076325457781ad02b135e628d803f08ce0d426bbc45f0252053a6bac51d040d35ce0b9848e9ae307840e584d90cca1d4437b4d6f892a126c649833f0b8204a421f4d6d8e4e19526b5c04f06bd359e32f87010e851cf60e882c08b2b0cc40b285ed05e617d434a87510e790586293820a82b7058400a815a814f02e406b40a5814e00440524591868a359a270c59509c216426b4cd6302ad359e2bb80c3078d35962d8850d0546181416d868b0d1a187c31087210e3216342718554984f30242f88c269ac704cc09881d89ac30a3c6a84d579aae19d235dc6f50d75357e3a286c09abb18743594d5b83ee08326acc007000214e41094d49800e00146a44d578e8a1c526a1c3411a8535563a2867e9aa71ad43614d51800e000c2b782789a9f188c36f4d4d8a6e0db26a5c61f0e2d352618b85c305c11a4e31186928d6b187c35a4d478a6619226a2c6c10e8a1c7a340c681042519de3a386769a8714bc23b83628d0319dc3a386808d231d1433a46838d221cec341464983ee083a2d0c6fd02e31cb4324416d82da05c4015459d8b4213c42ce416b82de05ac0154d4180de089a69fc13505d134f60488095005517a606581108bcb17a427985e49a7734e456582ab180934e614f829d05122b5a69bcbc7172e0a9455b4d35854a0a3460d4d338b6a16cc64f4d31839e074c0db4d2f83a207540db4d2d83de080a695c187063d311669585b30b5e3112695cc470b6a3312692cd251a4634a43ebc94b08561f5a694c42508222582692cd2512e21f8c213894c9a4b3494693c95d08421f72692c419083a101c3f34d238836107c20589529a43019c03581d89a3f013c1b14d1d855a0a8c14b8aca97070a5c15182a91705) (ReplayFast.packedGroup 6 0x1a2c5d0853318fe36943908c89018602ec6068aef00760a646c04d4986720d2c2298d7a8e4315b4270868b174214cc63f8da5067202a42a284ef19160e442d78d490c3a1b0439083bd0746360a6a4c4e10026142c27b87151b791c866cc8c9b0a1615b42d784e10d162e842998c7f1b4a0e4419c80a90042006c00984f709ea13cc27786c10db20efc1de849507e20e04390845108a60d2c6e586a88e43120c2998c7f067213dc2798c931ae6116c21e812d1b691a2e2bc84e11b32151428581ef03fe361429a8655067a15b4340839d191632141e785af0a6e163c276871f0e8a1c12340c56d1b0e0f3c645465589c2322405d8aef018630342b785450af236640ff85351b0a07bc2858d890cda188461e87230b62163c1f38c8a89c3366464d850b09ee13d4278868109c22e840f7872118fe14ac0248c99005635245a0803d1afe19545ee85391b8219a4337861d0c461c143458d9b867a15b427646559b32326c34084f709ea13845d0872118fe01240158d7f1b4e1952345c68b191135fe2e085c31926050463946df8c0611942ef465589c22e846a48b41007a366464d868103de142c10286690c3a1c1433f866f0c4613dc27a872118fe0124015852b193213bc32a8c0d0ade0a5436f8c89067a02c427682790a6e0ac46428229073a0dfc1ae84471ae51b7e28584f509e21a2e36f83c88cab13845d08d49168200f40f7850b040a19ac30f868b0e4231fc0248d7f1b32326c34084e117421c8463f852b19322bbc1558d49168200f40f7850b040a19bc31186550cd6187c34586690c3a1a3c27b84f5009200ac61e85b1024613dc278828505060c5415882e105b631cc0a08c93114203346bb4d7f8a5632646d7852b193213dc27880db050630f408082b10b620b6a6a4c68109ee13d46cc8c9b09c22e843908c7f009200ac091852b193207bc28584f1026a31cc2e18d9b1a9219a4335861d0c3e1a3c34582e1062a36cc6e78c0d050e35fc5ee82b91ba2358c5778119034603626bfc4f11b32326c34084e1174213dc27a872118fe0124015813518e6048c0f785c30a1614ac64c8d9b1a9219a430e868f05c20c546e78c0d050e0ac409b8c931afe19d42298539042601746dd4dd1856230f42d882db0216322a6e7c4e1174207bc6cc8c9b0d0213dc27a872118fe0124015813518e6170c091850b0a5632646cd8d490cd2187409b8c931afe1c14229833f0ade13b429b8dbb990a0e741ae4db389ee13c414a8db29a9307bc6c78aef04020aa46a48c789b3713846d38ba09b1f07bc01c8d9a9aff0cfc334866f0c3a188c36c8735087e177c6db84950c0631e464a8473035e1322390c7211b32326c27a84f11afe19a430e86d91b1e010c0228aef16820f5c1f58467191232546b783c89b1f35fc33886270d5e13845d0804106721a046cc8c9b0a1613dc27a802b1b5a2d042338d8f069d36b609186710c4e1abc334861d0db20ce46cc8c9b0a1604d409b8c731926170c22d843d069e120c6d64d7f89c22e8402081ef0a1636aa390c4e11742010419c81ef1b32326c2858d7f008a2d043908d789aff13845d0804103de1a046cc8c9b0a1613dc27a802b1b721c8635786270ce236aa270c68109ee13d4023802b0a5a32642998c7f1b32326c28584f109c22bbc1f6803b0e4235fc0808db90d52187c104868b045609645ee8c3d054a0b6c15882b3050630326dcc3391af20d445a0845b026e324a6bfc53318fe00ec2968c9907da048c19c80471b32326c28584f71afe2d0409a813718e6324c2e1845b06a21a9c354861d0c3e1b6438b843d090636f46d6c4f509de0e0c1c38da986fe32126bfc53318fe14b464c83ed0672011c6cc8c9b0a1613dc6bc86a90c3e1c5c6bf8dbb1b5135fe02382088e4314b46bf8c9889c314b464c853318fe36e463c8dad1b42373c6bf852d1932366464d86050e4213826e7cc790a5a32641518c3c8e43011c28584f70e42372e30f87171b7b36a41044dad8a6636b26dcc68109ee13d4023802b024614cc63f83390a5a32646cc8c9b1a922d0401f84671b7206540d88c9507d235e435686230caa053a6ddc383013d36e602380de9b670a146064da9845609642aa853917b935260d481ab1ac6045c06b468189ee13d4008801d1b72359464c8d4918f21a042998c7f007600fc5778b410356035c69e82088d0336e46b28c991a9231e427b84f1174200e45778681181a373c14246819b722e840318bdd0466359464c81f100ca321429b8057187a0acc3408d609acb14b42958ba1008231fa6a4c06317ba352411c8c3c9a93142c6cc8c9b00ae018c5ee8065190a14dc00e8db91aca30346d98ba10a6631fc1c38d490c3a1c546d44d49852e15bc00181f109ee13cc6a44db3852e15bc00181f11b32326c28584f709e608cc10086690c3a352633a867f0d1e085413d8d4905de0c541768c729acb36e40318bdd03e2142c6b28ba10466010463f852b193236cc15482009acb36e40318bdd00ca3214030805f0022366464d84f709e214cc2968c7f19320e1c01d803f15de2d0414182b11aca035c0ce81a303b136e60318bdd00ca3214030805f0022366464d84f709e236e46e08c7f070e36ec5d0852d193236f46068dcb15de0a0c14282b11b9e31e46e881d9030e029c6b2c101187a08e46b24dd18022046406d4dcf80c2)) (q (ReplayFast.packedGroup 6 0x1c0437f461f83da047a30ec04b1ac600aa0ddc0f103da046a0dcc1b9039a06ea093c467024e053a102c51304090dbe29d805d06dd175611885499a5a13a604484e18cd6048e3a38632805f142c0178c970a4e14945d08c7f03de01040918207005e325c2938ba10a4236c20edc2a9040d05660258156824719c431386af02b2048c63c41598ce2189c357866f0c461cd433686210e4600bc64b852518fe0ce42938ba10082148c64d85211932142c30282a902b20d442c984e90ada32220acc02f192e148c64d852518fe148464c850b09ea13c41ea8da507d2322464a84e9079236dc24d85c11925048e0178c970a4a31fc2908c991b4200bc64b852518fe149c29185211932367457783391742010464d850b1af20d445a08453009606ac6dc815e810f04d4242402f8a161384533808702462e840f7824b02b22f740178c7f0c56187433a8205072a19ac30f86330e2e076a017c52b193200bc2958c9909c2299c0ac8bdd00b214e40918ba1049607bc04384f709e20a546c28c0d1b820a0c33482b10c3a19d4109402f89c2299c0ac8bdd00b214e40918ba1049607bc6cc8087005e322464d850b09ee13cc69686690c3a19d438282151b360bbc2e18d7f1b690d4e0ca84c882b3138453381231742092c043850b02b214ac64c8daf1a5a19b431087230cd21874382802f191215b40f785451b32326c61e82730b62214c2c685d90baa212c6cd83530a9221120acc4e114ce048c5d0824b03de021c28581590409121602581ab02ad05662708a6718fe0e546cc8087005e322419e8c9b0a1619c431386af069a0d3c1eb83d308a6119c2428aef192a2d04037804b035a36b40ac448589c2299c0918ba10496021c285862b0c3a1212315c1ef0cd20812242c4e114ce321402d8c7f072a021c0178c89067a1acc6a683f31915076e0f88539047e016410980890aaa0b3461e41238a5a32642708a670a6631fc1ca8087005e32241ea85330a8a0eb44814087806a00cc6df8c7e805f00bc6cc8c9b09ea13c40438339067e31fc649852b19320f2424d8c951916180c1f18782810f00bc2708a670a1613d4278808718fe14cc2958ba11932092c1e381db15de013c1f586730c561b8c0918c8a87d707bc10241238b5e1384533839709ea13c401783c707e20f2424a8d991936142c27b866b0c3e1b3c38b855509ca14dc29c8c8517ba01bc015812307d60f8c64a849b192610fc22f8b41035a037a1f5c4310202036a0edc3f104960aac696866b0c3e1b3c6458169872e0f9c32a4087805e13d427880870791040e37287510cb5021e0438c951b32326c274802f09c2299c1ca83490a8a13d427884ef078e322c1d683dd128e11e424084370942110c0a289490206015c02d8da8820715141a484e11b32326c0178a67072a0fac353861d0d660eb41f886a90c3e18cc27a84ef1a9a3214081837f02ce01bc045823f17b9040e2708a6709ea13bc4f08c85090a0dfc1fd86e500da01bc31781d917ba196c0ed823f02f2022a043cd99193613a401784e114ce0e541f586a90c3e18cc353861d0db20d242a289df13c219fc24a849b1ade324c5a085c1087e10ec00581690256322c1d6808707c20f7c5778c99009606b406c852d02022e841258088810f12ac4a384c5106e252c0f084d91ae21bec081862d010e19740bc467f805e13d427883c88cab041c275c5af086113a6233846108b62d0464a8c93026e360a1f5c50b09ea13c41a7846108b6367c1e4402f89c2299c6cc8c9b0a16008405d8aef005e13ac63f8339072a13a46a4834f07d6360c64a44e989c2299c05d8aef005e030c6068d910a161abc313867109d232642968ba10c7b092c69644e98d56188431e84e114ce02ec57780c3181a364405484e889d7138453380bb15de00bc0618c0d1b2202a428585330a562e8464c824b1a5a19b4310863d09d3322c273c02f07ce041c06744e189d631fc299852b1742326432a84e109d631fc2958c990a662e846c28d9919361a2c2e08c9309d2139c05480210a1613d4279868106a611446458495079e16bc1df8d450b1d13ae6cc8c9b0d1613a4270850b0d82325423083eb1b160d2c35386af0c3a189c33f86710e422bbc05c8c0d09d614b46b28c728e431a2c2748d9919361b0464a84610a1613841f58d8b06961a9c30e867f1b021c8464484eb01863032360cd9919361a2c27484e709c2008428586c11912030c05d8d83181a2bbc6c88c8b07c20e44390834b19321aac2d786210e46163a6bdcd5d0d4d1b066c384e11b022bbc05c8c0d1b32326c34585c1192613a427380a90042142c27a84f31b16352435386af0c3a189c33f86c10ce20efc24a845108d62d0401f84eb0a5a31ce6bd8ba089d7366464d868b0b8631cc27584e709c202a40108c991b8613dc2798d889b030d246cc8c9b0d16170c63984eb09d2139c27284e1015200842a2850b09ee13cc1eb8d8b0e42352464c85350d4e187433f8d81181a0a646c4c27b062a0baa6c0c03b1b9236341568c7887d70fac1e98da28d171a2c64c8d810a5631fc2708d89191202ec57783e1191536263458c991b0214ac63f8d87879a322a6c1c4f509e6114c22d8d929b031a2c3908c989af730f412282891a591c862858d99193613842958c7f1b16352435786270ce214b45d081ef1aca36aa345c4e10a16) (q (ReplayFast.packedGroup 6 0x12ec2c587df09ad1d262a082248e6b14b410547298a860dfa34fc5fd093106f64388919127624dc20f8325127e161425d872909ae136c0de81e10fa620cc19588af12020b442ff82770c12239c3a480f1057e1a7c39a4729864a1be437e870d0e1e18243078d490b751a060f0868084ef17fc4a485a904ee1ca4343869f1aca09ea6ddc37107fd207e0f2881e9b7303c415f4db5808e356a340c4db0d02066a6d9c0bb01bd366e1ef8adc9aeb011c41b4d6583820c62310c6210e5d193632681149a9b03c40504d4985a222ba68ecd4f0d5933e66d787df8c121d4e38686f88ea3136c2d081148e9f08fc5cc463b8c761bda030c05f00c20762312c6250c9d1d36290855e8e63044c2dd864d8c9a1cc23a5c01b01391d1e1b884908e8b12fc6d747418842246239dc04704111cd613a83188ba305042e882ea82bf004400e815e8e5b0314090472b9a920892393c1f91b35175601985d48dbf145436f47138a3a36da2cac3090b2917a60ef85e88e2300d46b24363868a0d8a156c2a905591c061998d1c8deb0ce467c46a586721f7a351c33b1a990ad601e8d74840b07bc10241a9808606a2093c03f024d09ee19982b483e707cc13d427983e609e21b4c33b06d10bce19882f2842b07c410a421383e2084a10bc1f1042d0ade19982b6877b0cf41de42f586620bd2100c1ef0401081e0f7820685c307d417042df83ea0b7a1a6c33906990d2e19c834a86a30ce41a8443d867e10f21b5c33b06d50db619d836c88770cfc21d4441867e110224cc4cf09310fde26983f683971a940e546998d4a1a62344c6a50d111936352864c825f1c04097464b8e02192a32fc7010cbd003e351800e8ce71a8c33946418d46190231cc6a30c71189637a86248dab1bd436a463f8dea18fa370c6f50dc11c3e396872a8d971cb436546bf8e5a1afa383c7410e0d18a63a086288dcf1d04373470d8e9a1d2a375c74d0dd51c263a887088c771d4431d46e98ea21ba2372c7510dc91b1e3a886c68d3f1d4434f46958ea21a52385c7270e691bce39386f28d3b1c9c34e46f18e761bc2368c73b0da11b1639d86c48d1b1cec34646cf8e8e1b3a328c7450ca1186e3a2861a8db31d1436c46198ea61862384c74f0c3114f6389853c8e0f1c3c29e47058e2214f2276c70b09d9199e38484ec8ccb1c1c27646518e0a13b2327c70d09d9072e33381ca8c7719940e5412f8ca204ba314c64f025d02ce31d80b2801f18a400746258c4a003a30dc61b001d076e0f7851503b536c602984731b550c661978318890f1344243448989a212221fcc4d307f134a620d8d2887770cf41dd43bf867a0efa1dcc33d077110fe19f843e9b5f133426c44d5899a135226bc4cd09ad363612c8d8c9b170d046c54d8183f2360268fc3411a3d11461a384508e47150c3914ccf83ee333a26dc1e709b535062b88d4093bf07b44ef462b868a18aa6bcc3391af1363e28c8d8e82c307dc0b04675868a19d21b7c33b06dd35ae1a08d6a841307dc104420b83ee082a13fc1fb04fd0a0e0fd8282850307ec1404dad868a347a1b0c34106c10d7e1a0835e86bb0d041ae4dab86820d8a1adc34106b50f2e1a283ca878b0d141e24d3f83fa34fa113c1f9044d08a60fc8228850b07ec14242e583fa0b92174c1fd05d1088e0fc822286ff0d0c1bf42ed83fa0bb2173c1fd05cd0bae0fe82ea850f07ec143438186860e021bec34306f90de61a1837886f70d0c1bd43c7868a0f1a1e4c345079133761a18cdc9b5314b43604ad783f62b5a6d3c5310419350e0298d429b4b148c2f14da3823e368603382249b3f010c04e417982f2367637d865d8e8219726cdc2bf0445366609b815e9b27148c2af8d9189f6178a33ec7410cf91a5e3a086968e6f0d3c357873699bb01bc2a1838096c703e407a802a869f0ce41a7468b883e1a2a5a3cb6308be116c5a34b6396c6119c66e4d8d83ee011c6c084ef1ab5337e22f8cde89bb133426e4d8b80920d826c4c5410ac5361637d873f8e821cfa689c5410abd2c3e2998b0e99d32dbc674845d1a25114609b84509b07007404e4d8180c6089a156c2a3055a2ab2227c347089d35fe38d86378dea18da68ec0e3056d2c0e0c381b695af15dc0618284959f07ac19b420f83ee14c41074acb95962b5c567828f16052b5e68e828b15ad2b2e5658adb052e2b9a69ac2a11a6935c60f980ad04f535be1ca838919e135961ca8511069d35260fb825705fe08a26a2c05102ad35060f980b104f531ce0fb8c7299f3145c1a846af8dea1aba66dc5310bc5195e37a8656999f01341044c73809a083a32cc6a30cb12c3e02a8d5a8cab150c32a49e18b520ccc16680e30569277e078811c929316a42c385ba89b7133421584da92070ce41ef851706991a3e3a2868e841b07dc028820c85e30cc4178412382461aa241bc5271ab51f7e01a834c8f070d0c03480fd07011c8e17b86548e43335c1f48d028e2f335c1f68b148dff149c360c04d1ab51ace0b6802b03060762345c42b08261f7a343c7510d0d1a0637c86618e9a198233fc1ed01c303c408f40dd81ba004c070422583f2089233ac0bb078d19560fc8d408c67319c1ea8c5c8c5f18cc66d862f199d18ce31983d707aa2c62319ccf907da2c3a090c1ed024118be1ed83d5160d18b607e84008c5702ec1e446278a42188e2b9859a8c43) (ReplayFast.packedGroup 6 0x28942a5843d087e120c24a837f0792287450f85370ada125c2768a231ada0d4c6bb454b83de1b8c6a786d90ce61ccc10282b50bbe17742a5857f09d912d654785c10252363c33486710cde1b6432b870b087e35dc36f8495032a1324545407b8a1601ec25a414d8a6e0e3c02d836c819315bc14c8d7080f713bc2858b1b025213c419f8bb70dc619646bb814d120e01ec489876d0192003a5dbc5c1025210f421f8483092a0dfc1e48bc717722edc1ed838f128d2c6e094833f03de092c68a44b58b8204a455b824b07d619a4338866f0db2195c385843f1aee177c24a8195096a2c6a721c2f7044d2c6e2648b1a948b2c845228d1a9a2b34541f54a459c86291415588a49c8738046844079815e0f6c30d80cf00f2251a700c3e7072e251a351c38f0d4534563388657029a241c489807b1c011cfe5b48d190252142c01685c11a2e2f1458e8a8d03de0aac39f82b5087e19c433784950cae1c2c6bb86df032a132468a473f83de1b8c36c86590ce61ccc0a682b507d6177c2c58085128d0de61bc838100ca0eb2103c041040d0b8609682e10e7e081a16dc21305b61a3433c4e418042037a71fc49b08a138f601080da8e7f1a3c3344663833617d439f86629c77010c06f4e39825a172c21f4e37801a0b8271ac61b0ca538ce34882129c6315bc2c74e2f8036036a716c0151c57008406c4db788be17046db4e29855634b2713c5370b5e0e2c2aa4e25811235fc2aa4e238b6a1552341c3170d05354e29b8554877b354c1de4e2188ee057270fc3eb061e0d3270ec035069e048c044464f8d76193a70dc4ef18e5386627c85969c2f17c40654e15807a05dc1238dd29c27165c708c5010bc5383e008801d02b91f7e3ef83ea9c1b016c0bb808a850f02e41434e0b8aee030c14346e18dc210f2704c0330409381e1e7858e9c0b1a4c2aa4e039a9e1ae2700c6690ce2186c32b80c9029d1b8637086709bff150c03782289b170e746c543698a6e0da26fec49b0c5537ee032837e9bf314bc2388d1e9bef01241af458d9b8e1632341c003000a07cc34182e09beb14342d8858e9be716c43e84df18a5a31ca6f7c0ad01a137b6010815c9bd7148c2f34de98a7e0dfa6f3c13702b9379610385dd1bc71c2c3374de180920e841af422380c6088a2ddc5a90b750cbe19785ff0e11377e1878d2c9bbb07ec0fc82bc9bb715d42cb46f981d61be26a4c40108060f046a44dd98bd6059c2444dd7808e00aa51fc1e701ca28fc26e4dd58066091c28e8dd38116138627083ea94d303b4077802a890f059c2f5848694af091c5cc4a3d947a295c5d18243187d295e128824b171928f652b8a69048a28f26e8c13b0055373e26e8dcb0d321c0a30ec0b903f6187209fc309027d372e18481650bda0bca6e4cdc905560a945cc4dc995ca0a7c55c4aaf9b922b6414f8aae9b930aac1528b8c974b2bcc14e8ba49b872f2c638829d164534de69b8dc305560a7c5714dc398da0a7458f4dc1849231aa6dfc1e502f536762f585f2827f0594300413b827e04ec0ec498982ce1802408c8110b0a2032415c9890b1220aa4c4c58b0b0e2082300c1e50c0125e6008801b01bd238608080dc8feb061c190419983320a0a2b3c56713111fae3f589890fee10544bd47eb8fd610ac20b89788fd71fd420987ea91bf03f420147b791c2237c21587b68dd7026c08f46818aea0a0a2b3c975081225ea0efc6eb0fea1fdc20f87e4819b077c06686808acb159427785668b43168408942f583ce0bd408a4c158086035a31dc4cd02ce18ec26e45bb859a16ea524c045013d28fe1fb86cb8d961bf2172c13505c924fe0b9849092772d8c160493781fa0b02498c62d15ae239a490c01d02ad246618889188e0316a410887009233086416081d70601239e07e82be915f01cc108854504e121c60228061005520ce030809c8ea71d4c6d747d383aa047a3a0c04906b906662bb8400819724dc065819912751bae3a089368197318c3e9883303d2032c19b893b115e0b44163887111ce03c4375867e8c6718cc626490d8a62082a419c833019624fc48c88af0652162c2ce8cba8dcf1b9c37d4901852a305247fca87147e08cc52447df861e0d3a340c5850d011f4e3e9893f127622bc16985870b3a319a3bcc6e50dee13720c2c07302f5060e0c1818500551dde0c581d88dd7097416046c98dd61b22398c18302a606d2320c6410e491c361d886f98b560fda35fc5ab04f51a6e02886488d27352c335468181c616a4398460d897e135a304c6bf0df9032e49d8937033224fc49b891901960c9419588af120217fc3ef460189ba36740bd4499809e0d72187c6730d610bd62d084dc838318041d88498837b05ac1804199883e24620a3c0eb07f1032e49f8833126e22bc196893b097e06f419280cb0fa607b40a3842508262434490817d8136207a0a3c325097e032c3e981ed0b0e0c540f081bd09ae1bec37c86fd0d2e1984386870f0c12182c306860f0bf617f42fc85bb0b6e24c4163819311ce03c433f81d90136058c486850f03c21de43bb85470ca213b434d8693058206f411583250422086447f82f505e60b84187814702fa0662065c1e108560b4c06584db0d021bf40e081710225132e25484a70886132a6dec01505d1359602580d8903f03cc08f47df903e1f7a6a4c3730a11252603182248fbf)))) (q (q (ReplayFast.packedGroup 6 0x1ea60d080d68f2f1e5c16582d50f512d860258b60900b201416587fa8d770b2c449436f8cf61aec1b74c6985f6089a461c8c30b0a22e23cbc797059a20fa616c0b70342037a3d6c84505aa1eb2304c60909b92fbe4588585114106be0d7815a979302e415d4bb9836212025dbc17909b92eae0eb811a96e735fc0444b6991260b343d54b61835638ac0ab4b5b890e229a5abc57b09b92d562f685f4824700d40914b51873e01941764b4f882a234a091c08902461a925a6cd8509b92cfe07882ba8b6f1bf438785b696670f7c1f38ab296632ebc1f68ab4965b02e406d4b2b839a075408d4a1d806a0e5402c86a3143a0222594c04301b52c9e2718df4963701941be4ad78a720e442aa87150e361a443578d5906992ac655882a305422aea558cab1054a2eaa553c05104112a960f4811a947f0b2c45f42e18b960b8231dc1e50c75032601c80c88bb714542ed470d882a28fa193cdc91b85033621180cc84ef0c9c13b45a183ce168218ac0391c5107060f7831480f7143403d40eb81d61c320c0c181038118f628f8aa48c1b00cc31e41e183c21832388c3390e210ad60f782b4954b01041a64aa1985a0acc5f94a9f839a075408e4a9b8a6e14e45f74a99809e36ca54bc53318e52a5651e8241049e290a548c87f082a2202545c2c104fd2a1e2928de0950314946b542f18bda0bc253dc26b0a4e09c253bc0b9016a0afa53ac1890949295e52b8393071a332a52bca7f070a29e2522c06903b1109e5228427084a10643f14a45948a1fcc20d87e0948b10a420e897084a709341298a56944329145108107021a2b8a510ca2102162982522cc63150a041458a4a3794ea28dc6b7838f148928de53a8a3714ee0e2c53d4a7594ea35bc5408a4494eb28dc53a4a819ade0e5c6644a45948a3362109c539042529f63d588a3082a22aa522c397071a333251bca37150e0e1c53e4a3787220e145404a3584ce35d2378c0f303b11b7637886dc946728cc1f483d5196128ce65383d91945168616680e30856168426d40e581ca105c2d383f8946302e41424779879e0fcc4b1448783ca1de42434a2f8b9e178a064c2ab019128b618d82fe9457102c4434a2980623832513c1ab1ac917762a985dc9447095c58743eb9bc60faa50fc25d1b01287634886308fbf01043ef4a1581720a0a4a3c0591ba51db62958d6a8e7f144c1228e228e5338b46a2471384562c3a2edc6030bb51b9615982da8bab01642ea46e19c0a34b236fc13502ad1afe01c8513053a0914696457f87e615fa351c53900b208fc109463d8a2618f232bc65b0dca122231fc0630145081e28f82068be7011c324457f80ba14ec1b6457b9b0a17d21e5c0c30aee0f2a074c5cf05d5039e07380e90c35152e2988c728a8f03ac35f420f80a2083a275c6210b79139e159821289b314b46da44c98a5a1a6a25ac1f903ee09b2220c06f0e5110f626684b90bb213641e4cd850be50d5e02e8212862b0aac15a42ed8a7e0df20b4c31b15ad04b62b983c681a30a0c27c8224819f15dc1e440c98a1a389c057c6931a5901e6027804900aa014c0168013002214bc295835706b2149403c80c908be2a440088013005a032422f8b210022004c01680c908be2f240088013005a0324057845f1a3502be0088013005a032422f8d190496142c1558d2d0ce218fc36a845f09e202bc1e383f1019e034406781211be631a2068c3e7072e13aa057ccfd18de041405740cf820a041c63440af815e0f6c06740c996d228c4278850b09de2a8c06480d1025a2ccc5ab824b05560f1c69683f10ce21b540b48b60825b13c428584ef165e2d4c1e483c704960aac69686691aba0fc40a684950db21704096844109060dfc5a7412d801a092c1558d2d0ce218fc2738b5881a32dcc5988b550b82092c1a983c9078e19a4338849507e2357436c8637029a2d441bf848316be11041cb810700160222064cb6b165e0f6c2b680af04960aac69686690ce219b46af863f1b8e0efc27380d10b261254259819509922d6a03dc56d0b5e381a03cc4f309e2142c277802d002a004c008833f086e1cfc03d80c900f22a9454a8aa703de17041a986690cde35546ae86d90e161c4c54e843d096a2a842b686510a6e2a7c1bf8483025a2a6c2a38a971a8235cc18a82ec8a8f13cc00a831b1ae60bb225ac3c9078e12541f8843b029a120c1bf8a9e887b0a7c54c43538496382203cc07916d504b612585c1025a1b84704407989e613c428584ef00f22cbc7008b6104960aac696866b1a9619b46e3866903de0cfc2e0843d0a8e0d4c25a45478ada0f6c328858f0a8e251a25ac437169a0dfc6b982e8887b170412582ab1a5a19a436c8d5d07920f1c24a83f1087e10ec005848306fe1a8c5a740798a1601e4334843d049638a221ece01165901e627884ef067e1b6403c8b33164e17040fa812d1c7210f424a848307920dfc5958b29015e016c30d40798a1613c403c43538a6e0e3c32889470af6155203cc2ab049634b4338863f03de2cfc36c833f025a38e403c849507922d4a064c4f309e2142c51a8a27146e285415585c11b1e19a4338866f1aaa1b6431f870b0bbe1c4c3018a2d146603245158e39092a0f242648a2f032a02bc1ed80d081930bac18a831b019228a203dc4f10a1613bc01680130022291403d8a410b8204a419f81ef096a) (ReplayFast.packedGroup 6 0x2de05b80de94b7296c52f8c65072a313252dcbf307220e5c52d4bf394c60e4c6284b7b9cb21f4c08f86f100d12d965308b97049631aa3c4ca67174208c45ee478196ca252a3bfc77f083210943c0477f8efe106c3c44975950a2eec1188bf091ff2dec47f4955881225522a8c5530aa225d25bdcbf3047e092c5bd4bf3977e08c45f94c5980b2138262ac2951a75301602c851909c1300e59781771741138601984e09633016467e4ab5956a0a7c58c829d15692e0e5ca82ab15c11de66368c5718d6318c62f85af0ef11be65c186f897fb2e64601829518e118861e783df18950e1e1c3862118a20e1462c4387989a31541c38c6497072e0c602829117351be65fe8c47052a2e3a365c6870a8d008e36586f8802f005c01180de9a7313742a684ea8b7b15342de4b659a4625725a4cb6508b62d22660c51f0e49312620989448c430e2c1c88c488b7f135431085be997b30f463585f118dd2d5638785b8969b33042f88cbc966f2d346ce4b3580ba085217bc2f704e51d0e59a82b3166d06160b2859516aa08443a1818504dd20a66458d391a11197e0f384dc830b197c0c248158086027a3c7c81510520b343c74e7b99ae341c1ea8cf496b32a145ac8c8a9cf316d42ca4e778d2608026b8c5290b2d18260c78d70873318241cc4e758b0a3812739ccbb0b6232e2738c3cd0e49173e2e782e89cdf03cc1ff45498066152253fce6f1ce20e5c1c58a7e9ce32a341c68cf09cdf2a14676838f1a092dc65b885b50b66345a52bcbf9056630ca306ca570c1a2a12736ca8519ae0e546824b5982ee2d625d5c1cf175539ae1ea87249cb3073c72c4cfd8a2e048a66dc5cf19b51e8e05b80b503b11d4e3a98e6b0f451e5e3cb8cfc986b014c2378daa96432c841468c349cd710243d0406980d20df2734c0c103b1399e40982c710391f4e0e687d29ccb047c13780ef0451395e0e78e5691c70c244714e63851e2b52730c0f9058134d616887fe974b161c2c4891a9597153468b40a7809a029a557cd35159522be5578ba48f3f0c24457457b89ba17ac2bd42cf8f3e0b44167437986f20e8a72fcbbb045a2fc272ec24314950ec646788c70762235272dc6c11ab6011c0904e5983ae047a72bc1d7023936164518409114122be0f284dd1b0a22ba222c445091d39560f2843c9ca707e40fe82fc8bef36142fb4e518b3a346a727c019004a037a726cc9918fe0fb45774e4b868e0d0c2464e498c9209aa723c09b0cfd22be6e7813f115e2d52722c043014538ae64b8245174138a62a6855310a133266648245045a2fda6e9c5cd0bcd2a5654a824d147934566e98d149c4f12ec26a4e23817a0a0a364cd0519ae0e1c67640eb83021b240754dd3853e388a5c5cdd3171505e60f2816502f1388e61782891781374e144829f18652936122822d149934e62f88d04917722f445d840911712aae5558d389b47090c5e24d39977e08b45f94b7f9292368a555c24504722dea11bc251046e090c5bf4281850223ce69c8aaa91df0c6c14048eb91d623bc20688f291d7105421088ea89af374c065417982f2135a548c17306051d4e2108a908c17077425f87530c15201640282d1058e1ff2452c82f029222923d6c42b0f591ee63dc8b6996be22b23dccb690f630b1c16987b88f5b104c3d842c3858623923cbc7ad05a21e5a706c06507fd1f0e16382d30f8538162128e049c130dbc1ab4e0782ca04fc6df85b50cbe1d0c5aa45b7884a16da3e4c2d30f91040e081817a8b6f07942db42f182ca0bc26e7c1e51b9d38162a685b69c0315340654df39ac605d22fac5ed061217d22dbc5b709b9378e0b582ff027a07626f0c411084a23426e9c13f1135370e209813e85bb19b434682dc8c1b33b41c48cd689d300cc306838f00b613a26a8c2d91a592fd61598bf499df05cc18042d98cda1a3416c4a89803a027a38fca891a1e0e3c677458f8ade1c7c2c747258082370a2c6c58d0cd91c7e38f87251aaa19cc6a88d2c9b9330dc529839518490d5e29d83569b87377c31e4ca38826213a270c4e101110b3e167879e91331e7c16788990f3f1e7c437489985a2328a167c8ad059e1f423cfc84105a61e6a3cbc84505a61e7a3c1c7990f2e21443da82c911310aee66e8783057528b651682289aff247c3e88415126935d63e382d31ad935c60c58d3c9adf093c11a8b7e8fef23e416287f68f8f032c3c683090f8d2bd657a82a5194135b606588fd061220726b5c7a70f46355e20987a4991f34cc64885b1191d290e4448a43111901ae03582269577327c535839519052aae5558aba9a8335045da47a9816e1ea22e8c5d106051f066a28d368f331f0416982c705a21e6255acbc1054a2ad26a2c2630e7535061478b8492a3161c2c4895091d3216c43e82c311d1216e16382d110b5257e4af858b1299290e2048882844b01bc1124a39947208e45214c6980d631a2653cca714812e2e5e3828f17112aee5c5828d15752f2607a8bc89a3314e43518d570aa92aae152828f15551fa63f487f308121f8a68acbc1051e2e1a1fcc1e7082a0fe436584dc8f8334543d382c30f81345616282cf10bd33f643e82cf0fb92d7e3e882c511c92d765af8b5c96e334142d88d0696bf16d42d98b7096bb2d7c2d88b5c999b004c00d80a299932f1411c8b7c9963079426e4ca7846e2df2651c2d50f55)) (q (ReplayFast.packedGroup 6 0x19442e18629001e02a422882f1033726840cd899e88a326cc4d889af0e4626aa178c1ad1ac905a6358867302d10016233800485bf170c16f427b8a1609ec01a86a51396240c4d2427b9336263c0208902842f1ab43798217133626641ef84610221085e10b8461140d085e35686f30a16085c1ef8111139e04344eb42178a1600d44e5812793922694742810d13b5002e506808f00162822063c0650745002e06383df09e6142c26984d1024e015c032821706961a9c3568d5d1abe1b64379836b077210ec08889ef13da27cc0cd800a84ab11ac22842178a4e031c1ef84f308b6085c3538d5f00160ee4101421787be085a093c527018e0f7c09386a7042f18f44e341279376002c02281268407114c2308a07140238fc4fc419b88d638fa093c09d0ab6027a005c0c707be149c26984cd001626a46bc86a90d9e10b42d989be8223133c2668e908017031c1ef8e851a8e16cc020863d0d6219cc0ed86ad0de61c2c32c869100e6142c30b84cf038606fc0e484cd024e044432386430c8a19f434b86870cc205a413d82030b0e1cdc4d684670a36130c2ef819b09ca170c0a7800505e2002c185821704a9080e31e86b10ce60ad44d64169852a081a093c1c11359031e4dd80730a16185c26984cf037e07244e4804113962694742863d1a8e1a9c3588d5f0cb219cc6ae8a090a4228144ec8203137a0ad416985b90e5e192c08885e9018e0a4c1538127077627444f289dd02d227f2101c4f709ea134c2678045026e00ac05483bb13fa02ec06189a713a2080c115809c93b3134c268805700ca0dac4fb49a587ba26924e5c45b13f527264e58a130a5a27224ddc4d309a204044dd805700ca27641ee83df134a116c21d86db0d6a0dac4fa852113ed276626984d1099a3a1421786cd1aba0dac4fa8527138126ee08084d3099a280c230845b13b20f7c742842f0d9e1aa448189bb0a4e271a4ecc1010a16134c26689d9134a3a0c1a649a587c20f344d24a038202142c4e783e107ba0f7c1e689d9134a27ee1a78d1d087526962788a110a42269450789fb1bfa280a508ca11134e27f46fe8a048877133c26885c10875276602089bb1397148429389ca939f134c266842f17a20d2a4ddc03f0076010427a89c9134a26ec2968119022e284c4ec861d07be16cc4e7828f1195023e04785dd93d20e4450442058bba081236ec1190de1127e021862b07f602ec24f8dc503b1127626784d10b82115c24e86dd0875127626784cd0c06115c2614351817600aa047c08f13d1069e05c802a811f149c290838309ee13d4279850b09de0e4c1c28e8b1d1e265c4f889c716a2019402086f51402023c6e883511af2114c23089b908a2281c0228137093a00ac07b81d9034e36626e8c06509ee13d426784cd0d4e1ac46af86730772076c4fc89e307f637444dc8045026e00ac1e1896e9ba313dc27a81c11346010c05d81a91ba11bd626784d108b6170474686f49d23180c2614e8f8a42282a746cd1d08753a2e1ef8a0a9d1314cc1af466f816a02ec20043b989a6133c2b683b886d3134c26883688143134c266866f0da634b4219822b02020282376cd5f0dd93a1626984cd0c7a3a0e5e8842e9c3f10d46d9c6d10cd9351e26984cd1c3d1b9e0d68db2877f15b41df44dd80aa351a244c4dd0dce122271ecdb509de25220bec42b082e2472067c1ed02f9021606180ce80df01bc0424c55802a38f2114cd2104511e6e3cd80810ffd02162a1837c81070214041878c921f332462a4447868e111c5b1456389f213c42b14907921e17644834de58a3a37922ecc5d901950b6614e86bf048a0b6270fc63d085a2f4636886aa96eb054c0aa8b628e8f14842ae437f86e21d1c0eb8402847b079c21584dc811f122c036837e811b023c000808c846708cc5e88249047a2dd270cc52b06c1110622082c09b8337740158b6300c60b026dbc54d10dd2f7e116824117bd28ee51d8c4e9a7313bc70c4233987e08cc5c645d180a60d720a8c4251a71052e0b9893f1ae608942e8400582a200140a545618a7e0e7c2b04d298a2a36da066c2cd019909de16382768a2f147c28b42f186120bc20a3c5ab028d0c5628c8314844b150c1124bd197b208bc5cc4b139b822e5a119c23317a118be3178b1307be0f9c1e78b0499ab005400e80a2918b2314464841311952c4e58983d107c23352589cb0d079a2c4a424c84f1092210c42987fb1b86214243dc87d10f6107c43c497792ee34a4203840f12c5328e58a8cf507ae335a62acb9718d608cc5eb4a438a42166a4bbcd2912e2101e6948419080e25da39bc51f0082387a2f0cca310a1146e28d803f08ce1cdc2f04a2b94863a1420f8a2a8e9f31547414237846e1d3a743c84f0ff604fc4294c5598aa2e2414c8ab69947328c4244e859102104c43f4e8398662c7c1498bc69d030f9c1e78b109893322c5338397192d286650c839515d92936624894c947301743124237846e293451c430f840e0c3c31e45178a2e14445e54e7d8a26146428f8cea943b08fc50e4c5984623162637c5c30bbd2cf6600829518d928ee637846716791d3e3a78a631cfa28ea3a7ce810e9e2dd2740c24b04622f6273fca63049228ea720c0151c8139f61258233148d36762e085de980b08c46024d3b94c22f5c1188b9697ff319c14a8bfe97e7315c530838f18d5) (q (ReplayFast.packedGroup 6 0x14045837106ea1e144be844b06aa00ac1e180f70801022e1a084d1099a071c3c2897d08960d541fe84030786041a002c0a900f20e0c0028a0d09a613440e18a090736265c500808b13e1070e1d08a08815328340018127025e02a403c800514120e6c1fe41c189a213341bf87ec8153114c6d580530152281c24d89b908be28020dfc18d0055066e4f4845b08c2280424d8a06825f1334269891c80f3000c26984cd00f2254c097819b1bee27c41c68996825f04bc00281c2825f1334269807912a6000c1be8b1b038101e60938003099a06fc1a38079089a04bc3be81c706ee14241e0840101e607263ed895d0846252a0e3c40303ae1242097c1bf024e01e42218003025e0d6c0cdc9e9070a27c2097c12f033601e20dfc1bf00f1070e29f8a08838300441af89e90726265a0dfc005141212340cdc377000615720c9ce8b13d105a60ea83fb095104be0028a08824f133c266892e8223075c24940d9832612a2050c0f30805023e02983608117016c21d8e0306d501e626884cd12d6256420d898280ef25bc20d898680171dfc3be4005941a01e404585af0a8a000c26984cd000a002c03b80a101b2281c08883690d6e1b4421683e7011e27a2088c9e713da11a41b1835b00920eaa06cc00b0b5e134c26683e3085a1b346ae812713e10286002800b141a01e404589e901b20284503400b871627c2002ca0d00f2022c00589e9000a281c06cc3e3093a2802002c00b000602841c183970009028603c85af0006283426984cd00ee28044fc8db11372117c21d86db0db21b3c399842d086a34a41f3810113c6268c0d8804f01760362005ca0d00f2022c00189e900160f8c1f38a07011f02844d1400b825e283403c808b13d2000c00589a3011e281c050c4691a3d023e5068079011627a402785af0006134c26681690dde1b3c216838306bd002e0978a0d00f2022c4f485af0006134c266808f132e362c2298469140e044437786cf001610ca047ca0d00f2022c4f485af00060e5c04780a100ee271c36989f900aa1bcc0b48a0708d20d8a0b4c0a9022104be5068079011627a40018c34811716bc287839107be022c6a380770d9a1b3c6ae86a9024e35e41a589030d4a116c016803b134627e41a280bb138e27c44dc8997140207dc09b80650055035e02680d6824f0e2c1b440a189a613341cb80a0820f03ec01540a988ca26e2050c107085d01e62ce8a0a800b37dc4cb4003941a000c29580051416149450483830a66142c1cb80a100f204bc500845308d227e450383cf07721bb408840a18b5e0e5c1c583830a66142c09380a9138e04bc1ac899713e22804032845308d2281c4d183e302220aac01c86f3014104be3a08996815314cc285807980f217041c1835d08a602a44e34127872e0e2c1c185330a16126422989c7025e1704054c43b01521b8c36c84730ce61ccc09389b8825f13bc278862b0932280422189971bf627c2054c0a9140d049e01e820481530f8c24e408f8b5e134c266842d0dae19cc1a9407789a613341e783b9085a1b3c361400580062834047850b09e214cc03b80a913aa16bc02789c7048a0a7c00284d3099a10b421a83e3079e040450389f9017618ac6fe80d9098a28040d6897f08be26e2059c065073a028a054c52b141501de03b8533138d01de4d1852b00ee276c26984cd0b5e0f9c21686d70ce6363a047c0030a4a282203bc4d3099a16d435f810b1c3d00166d98200800727a4506808f0a1600140018077140e0f74230834b0d521b3c505808b89a613341ef85af085901de03b83dd140d01de047852d138e351c2da89d48017042c4ea4003800a2834047850b09a6133403b800307c200ec1a686a90d9e10b42d7800b1415000e03b8005141a023c27b84f509e2142c4d1800308b6272c21d802d006a00fc36d8d4f0d6a1ab41b4834b07be0f34054852d137a27dc4cd89fd035a276404540a989ee13d4278898f135227044e18065035a022e05d8675005604c424f400380ee000c005c52d138d000e506808f000a268c25584f100060f7c1e68a108007134c2668003001635e2001c50b09a61334001834b00171aa4367800a8007134c2668003001710b42d78a0a800713cc278850b09a6133c36686cf1abe1aa41a680030776002a03bc0050a8a07fc2ce85348017080c0454005941a023c27984f100162824290852704f61a9c35882171abe19cc002899b131e0f7c1dc80410dea264c4ca849b1bfa09544c581c11319001635486cf0d4e357c278850b09a6133401a89cb024e0f7c1dc842f085a041c002899d138a37f44e14005800a01dc39b408b936a37f44db4005806a1ac433981db095619642858615038606fc04582b51c2a1cdc2c3807f0a36198c002408b89a21a9c6ae84d306d604046af83b90a1600d44e586b10c7213cc054846b1baa022c11582310166170c0b4845103360bc405d80b9139902ce35084d11aba134c1b5867303b607bc34783390a16185c30a86110386071c0598207052a15f418c865105be14f434c82f2816713446ae84d306d619cc6af83b90a16272c19c820703de185c30a81c3038e072414a857d0166194430d812f0e0902a608080a908d701fc39b40a989a23574269836b03de357c1dc850b006a272c3398639067213cc30b86150386071c6ea808b045608c438382070afa) (ReplayFast.packedGroup 6 0xb7214ac31500f600241ef80bf0b620f04441400997e202fc18a85b100f614441e083830a72155438a871b1aaa1a443578009073a0e0c614810b162a072414a4009851e002218acd0717f202fc2da834300ca07dc023802b00f614441e083830a72155438d86af05ba2c7c00280b9062a0d2c56b834d08a60acc01f815d16710c561e68cfa85bb0f8414ac03b069909e639f86930d7d069e38a871d0d2219cc6ac8d2c80f701ec1ce8ce480f702fc1e0839d00ca0d0c2d8829500f60a9414781a71a822b440fb80470a9635140158c271792223c04d87f6834f0e74584810b83f601941a18043034d01ee14a80bf0b6214341e0839d07060ee429c85550e361c6436a8dc704f207ec16e8baf021601ec5d642dd84f207ec05f83c10b6214341c183b90a72155438c8dc7073a01941a180470056335c061807b19a109e61e080bf0b620ee428683830a72155438a8d550d2200241ce8c2080130acc2b78213001209e2085c39d175e0e0c0328343000a2ccc5598e3102162e1421883f10b210a5605f85b10a1a0f041ce8383053e0a54696866b1a96155429c8bea852b0d0c0328383073a0f0405f829500860a7c2d8850d05ba2fa429c87630aaa00ac38a80b91aaa307c1598d6085bb0d0c0328383073a0f0405f8295053e16c416e8763000a2f9c1e788ca85bb0a7c2d8839d070614e439f87150e321a446e38d5900f60acc3b1804300ca0d0c002802b0172307214ac29f0a1a0a5435f8d2d15862c1c01685390e7e1c5438c86911b8e356403d82b3160a0f6c56842958b621434336866b1b8e352c2aa84e30a7237d45f483e7158502fe1e0839d073e0e0c05f81ff1cfa0a5410b83270e4a33646758b0b021616cc16e8314852b0e741cf80bf07820e0c032834300860a5401581fb057a39f41dd8d171a0a0d4e1ef8352877707ec66c8bed19d6308c2d982b30ecd0a5605c80bb07aa33645f68ceb18460eec14a43d59cfa0fac1ea8c3719fe0a2473843eb83fe343c68a8e6b19ed0f561dd8353853e1c9205fc39d073e0ff405f83eb06a602ec05c8b71083a343c66c8aa119ee0f54478441d817602e45fb8d1718620acc1dd88f087d701941a183eb03ee375a1a9cb71042e0f941a987e2817f0fac1cf839d00ca0d0c0fb8047005602d405f862f16e2245a1fec34305820fac0fb804716c50fae1cf8bc487cb07b408e4217842e2c8c10b83e5162d0eee1ef83ba86a70d4c68243e5842e0f7c58543c1873e0f0448743db83f6030c01543c3878608e41228b8087872f2c1168bfa878308ac39d43bb879e334a1dcc39d17d50dfe1bf8b7904722eca1bfc245045a2fb21bbc23915710dce53b80da86d7322c1ef8c9886d303cc1b1c0ed078d0d861af8b7704722e8a1afc24517bd0d6653b80de86ab0d641aa435d9a0a064c5f8435b8d521aac6a58dc7164e15521acc3cd07ae2c521aaccf507c22c421a9c10b163907ce18b8e3703e50d4653b8dc0868f147c3ef424f849e09045e242d995de325c16c8ba08207059c0818dd8868303c416042ad813e011c13642a7864a0a9c14d8ab0854f0ab45cd82a715cd066e0cd8cdc8633011c31f4085810a239c1e242f389f613cc2ae42f184320b0216fcd0504d2322a15ac24b09d10a5614a8519045a0acc2d9858e84f706d46fc81b2817b09fc05e8e68847b0b342d4823d085613aa12ac0cb0616219a10bc21707c20fb4687421799d60f9c66c4207964617c459242059be60762101c4ff09ee15720edc5210386165a0e4c71707ce0f7c58441c7838e3a0467a83db1629071e6838b1f07a233ea0e1c4f909e2157a0e0c4ff09ee157a0dfc4f909e215720cdcd730ca9064e29c8554832315bc2c9405580aa3a220c6c1f1147105a628e83eb1b3904be0178c9b1926116c22f8c7f1b622d02093c5c1087d041e2958622815306340a140798a1a09142d88d5080ef07b4375400b832206fa001c4cd09a6000c48e400580860d42001c005020e000c29185290a5e049c1bf84cd12ba01e44a54005824e392c1bf807701521334002800b0a120f0420080f3084e0722093c12709a213343c2878700ee02a44b589830846106c3f6895901e63522093c4d1099a000c294852f032625aa088c1ed066d01de26784d1099a260403b837f12b501de26784cd00ed02a626680a9099e000c2e684d1130204441b8895b0a0225bc20e87f101e610043158e57091d02a600185cd025e049c25281d302d202a400185cd024e12940e984d1099a123c4b5416989a21334222892a824f000c28084cd024e11c448a81931ae2000a097c3fd02d21002093c5e5000504460888402820f000c29785230bb901e603c8a0a819b14fc6fd40a98006281c1ee83e513d2268c2978dac81171e94211888c80f30f7c2d789ea800b0ddc0e3400389a213340978079011604bc5068127000a000c0cd83fc800704bc03c84d1099a000c045c3711255000e00184d1099a12344be8127025e001426684d1091a11e4262883b12d6261446f88f50806134426680f301161fb2001c005025e01e409384d1099a0d1c00183a5038e1e144be844b07fa100c1e184a109360744438848080070d1c0978079024e000c26884cd06e20dcc3c2897d089214241e0862d080223d40ea80f3094e0704262898512d620ec045c0cd130500160978079024e134426683410152))))) (q (q (q (ReplayFast.packedGroup 6 0x39521b0ca33196632a41e98cc280531024014435f86ce10e4312435d83ca2eda178c30b0195009607882f0803f0d1c672401989ea0094281801f0506167c3b0801905390d6e1448b96853b2e2c59e8b9685272e2c37c428985122b4c14e8c0085130a241498ae286a72e2c61e434b8696090411a8b7c86972e5c1178bd6868b1b241c2839119e1006627a80190c910d0e653822d1cb908ce28f8d2c842714ec59a418b968e339c5b6845d1a2103ae0a38232805312bc075401f8316007c72789de803f062c014891903d203c400f80250a0613f41608db9050a0cac0d38e43066d00a62838029004a140c17481a7050a36e20c5c7550eea062c3b5841709ea140c3bd87610b320b4c2c38c66834f0cac695418b86860d1407e8404821f074c0e781b481472ccc5984001800202940328e4513be1674000834b021e019405180471c8a01cc1b281a71a6e214442987fb084a0794109410f8002019405180470316043a1a5c00100ca028c023818b044a243c1a541a7834e21f21a5c88d10ba0b1c42742138a9a0e620d3c85b1089066e1b4862e831700042b24185912e211c16588ca828f0d7c6b78360821f0894487410b821608b41bb410b958e091455440bf881e24d2057c7a5059a2172054c165061236fa042c7fd059a1e2a03cc51f017d00062ce8000804f060c0f481d9023a034c0b540098aea36e2000c0650686009c0a38001012e00240158a7713bd002601080090002026c0a380af00f2150c3918c69021602a40cd80850c59042e0a3800101e207b409d407986b6000404d83c110dd00260a3800101e2002409b813102660b0404d819b0dba277a004c147000203c404d8097015e009c03283430012055c2a18c69030607a40ec4001873e2dc4000403d8846102c3f340078f6a2d3c46e40018002042c057830506ca01cc003803d0fc623743db880d082a040c469837111b500f608787e2800f000408587b508422372000c10b028e0ac4057839f073a0d2c1a9838300f208ac12e800916e2001c0008bbb1a0a06145f48b430a7200f43704185808234b43358d4b06b900061ce839f07060002003c10b028e0ac41cf839d06960d4c1c180070e4a2fa466c8539034e1552003c39f073a0d2c1a98007177d00061a98001175e2f045988e2d035a0fa45de400186ba1c5438e86910ce634b4000804117d2084c66c407980ca0274016810b028e0ac41a5839f1a0e2eec03c8d0482f713c4708410b830a051c0578027069601941a1817b012e03c41dd854318d2042c498840111ce030c015818b0dba34da085c14702f60f546dc810b13bd0f560c2814702f603c41dd819b069604ec08c8d3687770b040a3417b830a01946cf817a85bb222420a888c830b02bc04d825d001231540bdc34b1a6d051e1cf8b71015e0eec1e0886f06ca026c16e8147104e205c3c8837101c620943c785ab07f1051e16e809b015e0eec0048021002a009c032814703d624b41a1837101fe1aca0a3c0af01360b741ea83bb001200841a58c1502f60dc469b814711b905ee3f788f7058a236a0a3c09b00e60ff447e809b07e202bc1dd830506ca01cc0b2817b0cb61b1c0c288f912f61fac0a34185815e0c141cf809b07e201cc0b2817b0cba1bec32d869507820e741a583530706372c6d78185097a14e40038e770aa90ff641a883d0f2a20e420a813e85bb026c1ea80af060a0d94039881d02ce0fc408189410bde0b721f8c1e503c61fca1eac0af062202bc1dd800907d60f04182836500e6200c44583d50206223a1f5ca9107b705046b943d583ca22321ddc25d0449009e0fc802700110d4e73e8517176a14345d940bf808202fa16cc1d1057d09e649a84210fa102be1cf8b71015d02fe6ef834e815f02bc13c834b073e0e74136822b070602fc6b6821916d102fe6458c7f19322e8428b8352815f09e403280bf044a0ac413c834b073e02bc021835b05b2093c43742798686025c04d81ed04f207e4112865501e2277c6dc8a771bc6042a13cc09706960e7c1ce8343078200240108027037a2dc404d838304f2223c446889110ee07942f68309087a2e841a38c7e86970d0c0fb80471a8a0d2c04d835b077208941e0800904f2223c01081bd10ee0c240178d5a8773333c4ef435b873e2dc21a5c39f008e35141a5825900122dc41ad802f0c910d6e01081f7068606f46b6434b808e02ba193c9370b210c566228e7285bb195c0bd429591022004442887f10ea370c44140bf8012005404e40af80ca027203dc54b177100fe18f827e800f00241e0839d07062ec45dd8007015e0b72003cbb1070601ec1a6803f000e02fa13cc09b100502fe19c8b7d156e2cbc29c8ad7026e04d42aa82b105662f0c5cf87151712172c3288569142902be19386a91702352c0c9407b87061aa46a585550a722df2004c009017e01ec28883c1073e0e0c5b882791a0e2eec1ae829f008202ba13cc39f16e2002405f807b0a220f041c18295178e2fe402085390aaa09e438e8b1f0ce6042c5c58d2c852b14441e0838306a60f7c1938b7d156e2b5c159810b1711002605f807b0a220f041c18065068607dc023802b062a16c400483df052a0c9c1a58ad711e22f24562434b81360f7c2d887e307060f0419380470a220b141ad8903069600fc229815d0e86042c551432787be16c428882a506b6) (ReplayFast.packedGroup 6 0xcdc10382d885d30e3c655420994322bc201ac29b006a2c3c667820b0e760584296857c839b1cf419b4051851e306201ac03500a22b3a082cb4d18f1014601a805107060a6c132826309ba07342be852d0c92004c10486810209082617582c0839b0a6c26e826304ca01440268c731be213c41b081cd1429073e1318265075907361a08b2c806b014414d80350a4e09940888337039a073c0e882c1060231cc3248013002a08246ba856684132a2c141831f0a020ba201ac051053600d4263820904e20cdc02381cf0c920c042968d750ae9082614d84dd00a20e0c131857d040e041629e8209020a156c1468c190a06304a2bec0510706132e28885930992156c1528cc50a0632a2263c29b013606ec08881ed16560c4408d859d01da2abc13f8283063e13c42808dbd0c9100d601a80dc86c301441c1859f09ca0fe42cc8503058b30641478cc4816f15f405b82c511f60ca441840b78f2a0ca43fc40358536013411580510706040404d811103da033c05b831109ba31cc6f8834109e2285406f89791c8219d43d181750996131c2cf84e507f216641b080348b3f0a2c1518bcf186e294c2818c2487f329cc1478a50806b016401a8cfd07f11666609828f1951165e547858f1931164e53982a5143515b62c8862e8ab72c042818af68a7b0a2c1508abd15aa285c2818ad08a230a8c1508a2516462b2458685038a7a0b1c28844e5979a0a3c5f244c995820a945f244318ada305a104cbcd051a2b02082ca51051a286a028c29b0ab610c408285930536132455782090416004c02884f109ca0a12264c29b0e6a10c6082829b04ae2b3a175c1d503a213240d94105820a140c16742078a5a376a082c5930a060a6c12b825905d615d42cb8337039e10c4103859f054a29cc66281050be21f1c2cc8cc68b3f164c57f42078afa081c6b6859999b60bfa2cbc5930536095c17585750a0608646ba4321854a04145394207840e032a175c29b04ae14b43248011002a0cdc6ed85991a7207340e781d10a020c8415f82eb0e55065e0cb810d15f9081e15182a1040d15d62ba82a305422bca2b3c56705160a8456645938536333c14d8257159e140c06e458f82ee2daa2bec2d3058e1e4c19487c48a070a6c2ad85028aeb2bac1528c7a8adb0a3457f456795d60a34603455b84b605822a1c1d902d608a2281c29b0a0610b414d83ad161e14fe12b81108a0703c41f280f1053607ec026850304b2363408c8e5b09e229dc2228db902d61ddc5184503853613741d64227844e060c0b581d8824707540e881b4806b00d402c8122853714fc14d859d0a05137e12f8d1282470224091863109be38ca29fc29b175114f628882d314390a6e14f829b0b3a32fa29ac04f01b514ce13788828a23016429c8251006a144468c8555058a2dca28dc0590a72389228bc0431659142657d8af907e62bf2283c7a301b5141656780dc8a070a8c5e344ff826a00aa02fc05f1c1913f65fa8c6689ef032c471881289eb2ad45c18c668017002c25244ed8c0605a2275c0210891125e61e8ba1045a2f72208ce5f18c50ff668a83fc817f13ac24b8411017d125e275891f084a2472006c5150ada0cf424b85c10cce13b43628d4f001913ae485890508262422226c39304861132274cadd189a0f4462541e18c66188463083cd18a5008e01181e088c301146b4445589d211545b384611689115622a8457169513a65a48b6e815317d46b380a889cb07ac0c3832b0365134e1f588c3117d0fae4a8895e878b12941e2418f83b2060c6b4414b82e6052c1f5802b0876063c0ec44d198062902129c30504a62a5473f44c580da0df20cbcac104b2286a0a7c125032e053a261cd7b0afd12f603182610e9112be21588868957352c6a944a789e6157a118c0330462251a250ca1509e231ca24fc4fb0bcd06be23981ae893b0044490420d8a4e096c10643818a7e0e0218bc04502ad0b8618b82e0893713e44a443bf80723792093c8a9115612c4458400d877e003409344998a3a31ba249c16706b912460088e2e8303060420486e90dee389a247c0130e951206021883285bf0b7c54242ad855a02920f9c5c30a2a18142b785df0e66355434781f288d714cc34d411383ce044a036c06d1489030e0618577050503ee07d802a88d30c8c0ec82b91b41116e21581e70ea1114620b8d56889b0a7c1ef8cc086db193c1b6443f825210fa225c5fd09621c2437b8dae83c7078c040864d0b790dbe029813708de0572013c36f0425006600c80268893006449d400580320012005c0190015111600c8dc0888700645ba41838032060a0dec019037910f600c86088877006453444398032187221ac01910e105ae00c816a82db00640b64433803234f2015c019005510c63e187f686a3006404b8351023910be0fb81f9121d08ce1848e0680830104119442d84b238f2001c00313a5107600189fe85a3006415883d316c50b0e16882c2880b25dc3c041dd83ba1d1215dc8e705750ff65ff8b9487f30acc60d43f181e610021eac7730ee2107c3b442e18b961a0c17041fb89ee14142cc875d0ee60f4c0fb81fb058e1be211dc23b16f90f4e6ee8764864f0c9c59f43c192e6259420985668777147c1c98c58873b15041308d8087330a3c37243858856107c3d7418d8a7606321bbc5fb0bf219921b3c5ed0612)) (q (ReplayFast.packedGroup 6 0x443d48d7d102a06a40304091802e010c2ce80110122045c0b681f704c617cc09c832d003200bc5b88d6c827305b400b821904b207dc08b8119012216740ac8035087a0c8c0ec8139000a0fc45b888e514ae0a3c1f58977185108660b68035094105b600b859d006a0a8c25a826d053a045c08c804305b2285405c816c82b300d40ac807a840f14a47094159802e026c01a815882eb1e8c06f401b803605d20d0c681040d005e01a801700f505661618180802f005c090407b8f622d7a016c02d1cc62c8a016c28d054a30da00bc035002200b400b8799152e086200bc011005a2a5c00b803501a60cac13f8158802f07b4016804f002e086a016c1a1009a004403d87a9075a037406d81eb18e600b42778a370cde131210dce410876047a03dc1a100220eb463984ef009a16740f6854b1cb22dec3d18a3701be0fac0d5807b120e346a0d0c03505120eb44748a37044a08dc0c0c857058e21ba0b6c4f90a8505662ce829c81eb074471184f9045100d60c08159006a167439d82bf01ea36e459488f2812f004407881ed012e0b0439d81a102da0cb20d0c21f05620f4c18d827d063a05ac2344181802200d40ac873b0b3a06040f5832b02db34dc15883d301720684518848100c213e4078816d0581082608582a5078506060ac80350e76050c0ac80b91c7505b606a822682b300d433f82ce8287167469b40d79c82056205bc0010745029e2318454813311542338ce8807712ec0c040358456004404c859d0076035c05384dd1b72246410d832b04e2087401a8d75041205b201ac2bf03ae075426e82b107a60044026854b18e606ac168850b09e60b9c6ba8143051602dc01a8447057628dc1c4828f1816293c60482a1181d0a2e608828f1941035e12c82bc814f00ec2ce80991232086c6dc82bf01ea035c1b9403b8132004401d832b014e011c12c8300814f026401d801106560a2c48c859d03760dcc008809900760cac14581bb09ba095c49b83011cc2004c14284f9075a0df4190403b9232167404c82b100221374151836104e2011c1758649060203c407c850b0a620c6c05382ad04560e0c6ba8af5006a0ce41528be11906327c29c803b069e1aa46a58c8f0aa90ce655f8ae915da2bc457981f10a72170c19c85b10aaa1c5438d86910ca21abc6ac858106990e266438c8314d60a8464f4361813209641b08099014e0a8c48c859d06e735d414d4361837601341ac4321946e00b218cc58f151d082610482a515750c560268b2c86030ac41e9864909e213ac142428b851631ca175c25905810ba609d844e85372bbc1528c988437095c15e40998b3a0a6c151826d04e6086c04c8815115e0b4e48c8d7481330a8c2ce8099115e246414d8d7481330a8c139809905360dca162c51705790a8e19a80108543016c3888e1d0d520b4c25541cd839a1e3214dc67f0b3a24641a0821d143e2dc46b68c99053e2e82145c4f114610a260088219866a09ca0bac02102e9081e1448ab7051a2e220e6c2d31039065e34587ce82db0eb401640b7806a1f34169892680a30ac41e9828502da373201ac5d9127a0b4c3ea402d8f92242a00ece791b9d004614d8035002200b400e80510a4e20dc3608013155e158c14140518536004439d801d016e00b414d8011161e065c0288219040d065e0cb801d016e00b414d8011161e0d840e68219942a13c436041978022007405b829b044a10b414d8011161e28da00ec29b002205840fd829b006a0044145801d032e00b410c428b8536004401a8319032e00b414d801104332c3c10c8ccf040d00760238449058200746a6419780220a6c39d81970433004401a829b07721e5a0cbc02d053600445878ccf039902de008803511d100b614d873500230b140168aaf00220a6c05b85270c92004c14184f9006a157205bc011058a00b4557829b006a065c05b802d058a0a6c26e81cd040f0bac2c941cd85460a845868a25072a2c8a05bc011058a00b4557829b006a02dc0cbc04704c619242788283022235f205bc02d058a0a6c0e68257016e004455780c3066e04440e88196816f00445678111016d073601682c505361374265402d80220b1414d852d0c92004c3408431058a004414d852d0c92004c340828b05422b4a008c2c505361374115803505620fe410382e9039a149c51a825b04ca192434d8593126e13242ba8011005a0bb402c830107120d5c33d8637145202241908a9c839b0a6c18a821904b2073210cc207058a0c542ba8271043206ec6ba4315840e0fe4162829b09ba095c13189370b260bac09084c6840f0a6c18a8206898f00d46928be3197232942818a6e87f30fe40e683f9058a131c2ba8219022235d2263c3f9040e0a6a1fcc2a105460b1414d84dd04ca095c1318315161a2c8c288839514490c5614d852d04ae376c15e42c5858a141408882c5853631cc2788315142a149c6f884dd04ae098c1b082c50b321394028850307f10d8614582a31b92167a18ac29b009a29dc06d829b0a7e0d02180ccaf054a2be2174cca9054a2bda16cc1d3087a02f2028c3f90b320ba41ca8050832f0a6c12c8211006a100418a82d900de1f74190819685d70ba41528b01072a2bda174ccc5072a32a216cc40100de0ba453882d914dd0ba61748cad071a32e2174c2e905b30e2c1cb8a6c832f065c28487d8840f) (q (ReplayFast.packedGroup 6 0x1ec31784ef0a62277c0f6837300c21bc466a837918c6052c1e083131979015e02b803d016639bc5438c6318d6315c62f82c514560f041f9854f12c5052e0a581fd152101ee01e807b1cde0e8c05f8c6280f700f44ef822480af01ec01e80570aca0e7c1c1821518c62e5c6278c5718be2f5c261863c842b277c25e405780f600f472b8a9f13be015c0f686f100bf318c4878a2a80af089410e8e6f0746252c4a68345128900f61de8049013a017c063823300920274031805700022a1c06380a5070601cc4878a2b1a0a2a6c5f88bbb162a33b435f86690cd61a446a582150a260d5c2ab82ef056200f2116ca2b06aa08b21e1c9170f960b5443343bd814a031c119800107460ef40ed862e877b031c119833980222282063c0a5008e20dc58780c684670ce4024809d00c62a1c02f8232860f0c1c40c438d972e3304627433998c601ec11cc9170f9610ac48a413f80222dc43b1813f00420dca09fc011027e21440508db9121e126c1e3413f871a030a042ca2b18c500f6042813f1a0a08e45f8400989f200244a44007800e0e1401e42dd8b5239d2161cc5115ca0f84632419b83360f9209fc33905861fa2042c2dd010a04fa1bfc4fd185d042e1e1837f07da042a1dcc36907c90e562228782871b237c2c840c7818e02721c4c7e112c2105c4b8437d91960e14464413f90ee223409f880286e710ec1f2436195c631b46358c5718c6243c0648b9686b733245b88850869f29344a5434d89f6129a1a5cc391676117461d43458826318a119c90f04650d0e0088895147e2112119c2dd18c502be1278e2a810b021405782330f3a0b3442c433985960b543de84130f7d0b766b582dd1ad61144257432391061e84215888085930b2416a88f0859f077c16782fd0a9e258c20a8970864321e44a7854f12990c3e628830f17310c76031822301e21c9a180c0151b050bf63f1854f0fc90bae46588470a9e2332173c4f11b690b6e0088cc90ff6213c4c4884c85b300445fe42b9974a2fba066c39f019903d615c80f4829f00dc0a742d79bba1122157c011055d0b4e00882d685a3004416d42cf8ea62202163cc7f1b0e3222058cc571802318c62f80b117ad0b165718c6307a2317a161c2c911d50b0664582bf95de0f44644407b80f613a462e83d715c10566008815918850a960218e2f013907260e48ce5163e0f8468342a1854a0a82116cbb1045a2faa15ec24315090aee17f8e5302d50ab66d18a8c814f11640538ce085570aac5738d9b15c10aae1558c4d07da319a155c3e707c2314a153c24114c10a9615283dd07c6320a0dece5303790156540805504e50a966488c7d07d23232151cc4107be30e2150cc9d19020f7c646429f98720f8456c429b9bfe09ba04ccce90132337c22a428f8c1a09b443240cd897a33bc066428d83ca2d5c2f6889a8517047400c81748513201c26b88aa84a7094c61e40d581a60354015428184a209f645580cb16b6201a136c3431a7509466c288aa848b09441228a4084b30d2c24b425394ce090c5d0422f848e08bc525413d81a603540b5802b03b204f4181423f84a628f2014c86710c621a44368857005221aa10fc01118790876364834519960e2c67140b3809202ca10dcd63027611f210cc23f0a35082638f820919e60e5c541420987160e3454941cd985e0a4465d41a9970e0a5c5d340b18ae202c41f983bd0afd063619d818c83432a3c1238bc6830301c40c1406f80de18320accc6d05522e5a0a1ccbd0195046e00882a7171e2b6c1558c4680f713a41f083cd15bd00d6008835a802f04640d440118b3a005c03d81611a6e005c03d86ff053a005c0e180350022050c518409186360b9c2808a3080f7004419a811b012200d445782d300f5024603d8035002e024413082c48123046c01a807b002229dc51380910399050e19580dc823701ec01a8017146a096c48c80c106e501ee01a807a818309ac53d8c7280d705641354035802e00d40ed806a812f0304142406b80d600d400b81611a6d01ae1518017006a070c0ed81ed0aca1bfc008811b01e236e41608a77050a150418e81d91a4201ac21c8097012234d440e411b802e00d40ed81c3142a005c37f8b8a806b00d41048181002d00d600b8209034200d40f6801102360cac0b6814301362eac2ce821a8287005c0df81430501046e0f680170412068401a80110432156404d8bab02361674077816d065a23cc516826a843702f44794219802e06fc0a1816d11e60a0c71180131ad108260088035037706ac06b41a9822e358c21940358b3a005c01a8121146a34da0d0c1bb04c20d020c0c269024100d60088335002e00d448c8341073a19fa01ac017006a026c0df8a15146a050c5c54035806a16740488e6682db149c34d41598a8208a20a1cd390e8d04e650a83fc8123134414f8596806b005c2938c72805b0f6c6ca4017802e056401680a5002200d400b804302b200b47228119185a018201ac091005a056400b8035199a04e4479828309f2252410481808273005c016873a812300b400b84d902b200d466681a0805b04e400b80910b3a00d4008814304b217cc278853102da0a6c6b682fd11de00b470b8b2082db00d400882c702da0bf4477802d0b622c7c1468c3282db00d427b829a828702440a141398b3a02443e080168123024400b804302b2) (ReplayFast.packedGroup 6 0x70c5218063000a07041a686ff073e0e841c1804300e6017c024808500220d04050813f0cea006418982591091006649f801905160ba445281d30952062c1d88b52810b28ec0488a15010a0c4c6318913014a0a8a048c32703c2244a042c01901be02ec042406383aa045c240405f8002001c0e0804300c60e7425e809d01e2006406f80b91b710016000834d1b4a000400381c31486029c08b809300be070437f839f07420e0c021821b0056001405c8bc907fe012423e8437010a0044048825910810246189814b050102160f080b080bf000400383a10086018c68984bd013a148c078821b06a1012608b8119032d000600380010166029c08b809100be100c5878049161e03ac042405f86260c140008b0f016624fc0488007014e045c039805f00220b6c201890f0bc1017e00080b3127e001c05381170126010c039805f0212006202fc0010122001c053811701662a641ff8b0f00bd02460008b0f015e0244024c0110b3a2dc402440af800207e40538093012202bc6c084ef09f6178c0a140af800e045c0598403008600642ce8a990ef1024600380a7022e04640498043062607e400c82fb02e9012605788508003001c0538383016e024c0248001022e0c4c20180110222333c02180731092051c111831d1b0229dc04884f9050a069c1ac4049814a0122064c4ef1b21029606580a50196218418487fe80930c4c0038ccf022e046461f8c3902061184024819b01d604b409d834b0191066e02183590445040e08881170232010c06981b106561674150810315160d4c17541098ede1d5c3b883d5131102de05b8108832f358c23081ab03f60352084c049014e024c0038043022e006472080a70126001c0218ccf070600ac00280b90b3a0784084829d05d504b6003804300e600ac002866f0b3a04b209fc011100a2032096c1e10529042e6368c4f07be318a084c2d9061d040e0fc8227003213e4142831c819303ac1a38b8c814f0a9400340998132115423280a6818f1a3416940a586160c1a051cd6302b901262178758808f31ac065804710ca153c48540478aa636da01ac3210aa2220c2a6888480130ae44374007800e01240238009161e031c01a80b3150e04fa023c007020600d2003c007006a031c05289df007a011c0cd856d09f213c44a48db50146004410b8aab10a220fc2d8837e808f02944ef80470069029601a80010012123c052878311be070c1e340a5814a02dc01a40c7801215cc1dc848f001200d400081090259022e10a8bba806b318c003c009006a001c5878a870092031c064808b13be0f9401e80c3020e0da424d8212811702740318147011503260638011000e2a1c58780c9021600f412785e08217031c00381038092123c18083948193071c063800700922a1c5878035001202740318147020e34cc44140c7818e00f40ef80c7000e2a1c587800913be030c083874f16261782063c007009202cc5438b0f00120274031810706c1001e06480c70216001c051c1c30335001e064810b0556002401a80c7146a040c0cb848f0116001c11a824111be028c25e8b808217002431380c68207189c72640c7818e00f408580c8818f032406381030002042646f87828207032401a829f05560b0c26c81030492022a081caad07c22e42064c1030002032401e8108819308b400480c907ca070c1b1422d820600041d180a5007a02fa081c103007a08e2081c00901920f940768103017e08b41d142138e9e03ac2f041df806a30f2085c009018e277c1f280ed06d204b427c84f10556085c4a48db5002216d40858850818f0024247812d0556085c00885b50f6a10344694035806a031c0528a9f1cae07b43788d23080e255420241978002158429082aa818f00240638a9f1cae277c0f683e50de20da451584f909e2070c4a48db5121d031e01a80c7032e07240ef800103b60e8a0efcae307c2313a0cbc08b150e012410940078b2204b43a78006806b00d40528e57153e07b43788196806b071c01a4103946a040a0e3c00907ca071c6da84f106d1071e0048e57153e07b437883e501da040a084c8df06460b243f182cb0f7500d61e18009006a070c1dc8a3503b634dc1be41038b2204b43a788c48193071c1c44035801200d45158103074631ac5718c57161e2e5c064810718d9040e1c1800901660fec1f28c4f018e1cdc5cb4035860a0024039803502060e8c5878049121e018c050809c82070d941b883fb07ca31ac57181df05fa153c0848821020625b201ac0090b2208b41d18b0f18d600d4175422d801208b44ef83e5044a0da4173805e845b0b3c6354213813a018c48741c78d161f8c20a89628117022c210841f0f4d065e4bb834e830b244448b8413122905f66bf817d032d01ee49a8409123d015e008835a808f00440c2403d81e60f92004c03d00ae00047378047161e2a1c004890f1456000400880731a0a2fc45dd8b1519da1afc33486911d0e084a004c047007a01ec0e3852b0012166a03dc03d00ae011c543801113be252427784f90b362dc4465404780ae000401e807b03ee011c41b83a319aa0dca03dc03d00ae0004737807b046608b46514233807a015c000807b1cde004442388c5082108566608cd680f700f410a803d00ae000410e83a313be0d0a02bc03d1cae2a7c02b81f7008e20dc26c8db5161e)))) (q (q (ReplayFast.packedGroup 6 0x36445483b50766068203ec129006214dc6ae86d9031219440a6843f0766039c1fb4057883e2282011c8ad00ae008c215842508261eac44f80cf1145008e4568057100e0c2444d8919112616a4199830502ce17ac24181e5099a32c413e84890dee1bf421b86870e1205c4387807d0f5607b419b88b1065e066c44e88a90656036441783af0046228c067889f0572381203ec5c70b520ccc0f282cd0b76038c11e89e1022a044c15b856b0c761434056807d02560632022c0cb100e22b444f8893008a1eaa054c1c505e9011607185a9059a063a014c001003d00260008121037607b404981fb001201140ea80ed01de03c4079843b034a04dc0ee831f0051024e000811e80c703ac1d64009801201140f6831300c606b40ad849d02ae35a436f8473026203c408b8303044a1d241d4886480c7000409040098002024c0318383008a02a409081ab01a61db40fd8a81001200ac10440a981ae0482031c3830aca00040314093808a051418280930ff621444258855109e12e4212849302f221344218de71ae5024e19a8011154e0e0c02280010aca296c70c8158808b012c022812080bb026c05f4021800209841a0809b037e290c000826104ce008402e80bf053a024c01e405d827213d2010c09b0216318c04d81bf00e615140008269012a09841018a871486008450a810b051200041308269045604040668ced17e2017461440218392233440588c906e602a401081bd1169017629d805d018d07fe04587211a0d01960328a48817b34c458180bc839f073c2698c6c821707fc10588b880bf04842ce805e812703cc49b819880bf042c02f833504be0994067838302b20404128809280bf042c0df833504be09942a28a43068228541498893115a227c45588070572017a063c4e70566031c33c42138c262d5a003c2130836001a109c915084a245a0ccc0b90331042e0858213062219fc30f826f027603d41d5829d14fe227a109cd3903da0c4433f8e64841722fc20f88bc83ff07fc20c841b11b907fe4648425119507f600881fc809320ac02441fd9166230445e8809003a22fa085c1211be2042a0e7c011146e134c52b88948217048454b8257045604040e7806303fa313c6368a6117ae042c58c41fd80222dc445f41f9924e24a42c2891283e7095c667406b80d609ca0f1c5d91161023e297808e83c313bc24f41df80c637a430641858a3a152203dcb65048a0ab200cc185003201ea0e0c56f0381057665b8d0d1a1631dc0db8c2a81bb31540ae40b381ba012c05941dd878a128a0cfc19f02ad03fe05a80fe82bb012c0ae41d39052032a0e3c1c7124a24e42608914838f071c48984b91235071e25b84bb125103ae1c083a481bf03ac06f8939096624ba006c3d90019070614882e0836f0a5c0f940f583aa03d20d2c1fd09fd068619f835e827b07a409e405180a20a0a0cdc4cf0895065e19d836c801b115c006418f8852078a0c4c5a30b4a1942075c0eb124906063d687b3082e23420bac183036d05861be8161070a10843da41618f66108c46e41539a5e34c40c081b68213109c084414b9a06342422b8d00828f09a40004143834a067c0304015802a2a2209fc0f70805046608c8bba8137026c00040fd84ba000207cc44101f203f41bd402b834600aa084c1091a4e108c20f87da82770c4414d412d989e01e45cb40fb8c0e05a207bc0f701f5046603c8cd68213109c3eb894c820b07ec0dc8d311a5e05541818221031d004e0098dec82071fd417240eb925212c449140df895a12e449940b78312128a01ac239006a09e2059c1a30a0d02c606588ab11361e7c40340af926e0f2a015c153033a01b401540a788de1232052cd07162a0fbc68140a18b1a34b204ec5251b550246129809104a609340504093950a2eec6838c0517e102165dd8cb5052230a2031ce6d00c62a341c88a7880c70e5c1c98ce28093018c41040478022318a00fc01f00ae011c024801f00ae28f44204049803e015c0538840803f0044065801f121a027200fc01f015e024c11f881d0092344c29080850341024e00f823f015e007c049881d0022029440d409381261d32057c01f05e202bc023c1ff008d02be00f823f003e0bc4053c02f1a261e22052c5891881011e017820b1741007e023821f10da1ffc437838310e6161c052890d040e179418c8bc708a611dc00f40a58196029441685870022029c72880cb0be2181c2df841f04a9029e0f280cb014e0cac43185ff19f212ec12a40a7820a076c65f40a58b0e079400884bf03ba0ca43058cf90dfa17c43078b54814329841238b96809308bc02440638b0e208a023c0630022011a04ec161197902162c4881a80c7015c0428062812715043c44091854e2902042c02f041628f46c4878880c7214c4228e290aca325a02fc5a90b6d015e42082f1100d011e2b28046809308ec520404381e2388a01ac423083e1f3a00cc41f08162472003c4191269001646e840f11a500060028b0f0002001c3b68565008618fc02b8b0f0002001c7228065008618fc00c4005800a00042b280071c8a01940218cd5199a111410e8342800b00040038e4500ca15941c380430c7e001200cc56518c631ac62b890f071621ea002c56518c631ac43d8035121e36a40854001800e000408c82a480030004002834d1bd6001c15280930002) (ReplayFast.packedGroup 6 0x17404a840101f219bc2bb8050809b004405880928093024c01283410422391c0fe40078222000e0018007015a333a003c0031a8a0482001c069000e000c182807b00920c441378211009a01cc08e4079903e0012039c21103fa3804456404d972e000c03d8305009231ac0808a61056a315c33f81248093024c42788450ff6214c42881e50099000e00180070241000e2ce81ed0006001c08f40418672318a01ec09318c500be04c802f00221674636402f9156026c00080210b3a00bc406880f101620240248aca805f026c085807303ca0a24450889f1232032c45688b105ba224a003c09b000e042c000807306220a22003c02f0022001c631402f8136010408580fd017e24dc0798d450b3a00bc01e40418136227c2ce809b00220fac633402f83320a7200fc21f003e0584645401f803e299c04d8041192e322c0178c3d018e01e46fb8c7e80f3322c6cb8041987a007c5338021191600440b0401f8082039c09b8c3d067215e400f836b18fd010600f8c7f187a2e840208c99089a322a020cc8b003e31fc61e8011174201cc04880410ce21abc28f80e7072604e403c83dd058e32542b98d711bfa04ba00fcc3d002202a464b8073003e08ac645810d020e0e0c1cd8c8500b604545d085490a3204aa08ac1150257167464c41158152325c083839b190a01cc00f825b17ba14ec02d8c3d01ce322c086822b0b660e641688c0d05621282083c0e700e6015400f40e7820e039c64c4107987a02a464b83390c4e0b02073cc3d0152325c645803b022902a60a0854501ce322c0548c99022a30f2054c54500e6322c0958141075a041c15f80a88283322c03985451892031c61e412b987a15140398c491916004406380e7075a14d43378a7c81cf039c04d812b04e504de6f88c98825704ac577802f18e504ae04d872c823b226c0658595100d020e041879a822f12543154115802216cc0a6408783d6021a049c89903da024c008884101fe004435d40ff802222b207ac2bd1775001600288ba81ab07a439881fb01aa06e40aa811280cf019c07f40ef8022227a076c60300f902a619c8c3c80ff0b54215807f061602a430040eb883a072a06bc41d0e110176090811d01e60172021c043016503460628149032a114c008815b0bca078c5b640c58022201a061c011048634b204cc2b9115a245c2c5893c810f061c19581b480db01b417640698042017c2b24017802e0002026c1510a9a1094109403f830609ea01dc021024100b62a5804303ee013421d802d01de03cc07881d703a2075454b8c73007e13bc114872b02820b8c19681b114ea094423f809911aa236446b88cf116e00ec08a404381e207dc026843b026a03bc0eb869b007e13bc395402d81e203b4008800303ee013421d804303e6030c034854b018a2a5c0168087057500b601680ed0576045c1d38a5b028232f406b402d81e600b466e40c583a2075470d82288187096c37f406983a2000c02181f3066d010e001803f822e333c6398527015a09c2001c003053a010c08b81c3007e016602f826a807f0a7402180030386097c0eb80f505fe03c414e804301da000c0e1825f04fe074418d833680070a7402184f901e2030c00880ef022e03b40e881d5018a03440018b9517362e4c5cc85af079e016401f806902560bdc07a4069822e14ca02cc0ed01e203bc0688275002203cc19280eb055e09bc342885f0d962222001c29d008613e4008811701e6000c1c1806917e5000e008813703de03b4078811701de0a7406880430ad2030c13f8275000603cc02c899114ca298c52f8a5d055216bc19e8a59063603ac52a826f148e217c44485390326151c1fa87150d1219442e485c50c3104de28c851318e1016614e804309f2004408b80f103a205b409b816700b6016462d8bdb024a04aa0b3c16702d904de0088117020204dc0758c5917a904de01981010b5e086407680f101de0344061801101d609bc09b8bd281d7010c27c81d101d505b607680f1022e03bc14e80d1008613e400881d102da01645ec80eb81d604aa068c22b01a208da0b6c10109c1059e080824b09c102be0578e0a82a711b46e9414f84ca364a0a6c10d0f6904ee6848c2918ea341c0db8cb482730e4c3524137879e220a099c1cd178104564a1896912ce045446341318a320702024c049102104ae0498b7e8253014c7104125827609ca015c04b0055044e0fd8174800b378400240dd824a38d40a740db84560002059c3150e5206ac66780b304c62b3a059c20f1be21ca40d681a3033a05b466784dd009602cc06d84910226095c5e480dd08f2075c1888205091628dc1d481ce822b09dc47641138e5206ac567408f88ee023a049c0f10125025e5188097036503e607c88de820704cc0cf40eb80be09ca073c09b003d036606588ab001e229a06bc18b08fa255a067c7a301720be4081405784be015a066c265106d031e00885b5117d02b6131805e814303dc6dd40898bee32c203ec5190141015e2928d88806307ec0a940239bde19040c8400f900e07943af875b090617ac0b388ad0046015c658827d09122cdc4c4857b06ba1bdc29b850f08be17041c7805b0a9e00c409486c70dd201f431886530e6602246bb8d9d097e02b40a681970d7a1ae40078d4f02fe10fc1db869e815b10dc266875b0b4e1c3419783af113a)) (q (ReplayFast.packedGroup 6 0x38c075400991561684449400180021ee2003c0010069000e3d58001800200bc30f80f300310006000802f00be00f2000c02f0242002401e822b000e0034000802f18c6004400183830b3a2d64045801d1cf5002601e822b000e0004631801100060e0c2ce81fe800f00a401781210016003400f800918c6000c2ce800702ee2d740218076801b318c00f802f0202000c04981210706167411581ed022201dc003808d005a18d400a869d002d000600080c518c50006000802f16b100061a480010221001e542809b000d002e2938c730075002602388ac800f318c001c003005e0482001c00300420044456859d16e1000e049800303da001c0778e590fa6047c378859d00aa00b403780588003335c0138001001a023c0058d090ba2114c239846f1a0634042e0800900261db468385db0e7219cc54b8d091a0e14545dd80470401004e6848d010b822c54631801109ba0efc5dd400b80ae16746838d050016318a006ccd7004e00041c1800d0026167451180fd17762a146a18d090066341c682850d18c600445b880690cd6352c2aa84e301da01f468185d908e607e2009ccd71a86335c013800103a600361068bbb1a86318c00883a1150a0e6c676805b070634240c2810116c22882004c8290a4a15042ae400199ae00046a18d088003335c013846b0012006c1b7859d000234145f88c751776341c2878539035e340419f85c30ba6340c0a58603001a12640b48cf50e6600e436c8651162a38e42b4811680130dbc2ce800100a604d46828bf117763404683850f03e214e408181af02ae12142528d03032a2c540528603001a00e467a802318520c6c0574001835e00046818009008100060008013150e0302009c03b00560e84009402b800214940298e4880030dbc2a28053060a16740668001007a0b7c5dd8d091a0e340401981af029613b4681402799ae1c4c63180db01e900563e980e100d5001607182cd08b5000601f8383066a00042ce8523029e056445684df002a051c0138005020200ac2d98a8f19ca2f1c1dd8bf880571674000803f0706053c19a8159115a148c26f8015028e009c136882f01a20462013c26d18da2e5c1c68a6117ae160c15588e10ba9005601f839b066a16740a7815900ba123406c4001866a148c6c98a2f034e07ac00085e508e211d4229817b04ca08ac01f83830b3a0c142e98545012e0a4c456812d0672032c4558807083e0222000c3350bca148c00a855f0bc61734188825f04d207ac01f8731004e173c00040278372043c091847b073601c4015400183d61cc429180150abe178c2e6825f04ca09a401f859d02aa000416b8d2f02362a940898031017a22b41ba8181004d00560f5803f0ab215040f08313002a1cc40748303020a0004087403f8a4603242ae402b83f6013c01f402798ea30a46808d07196a04c45dd401d80961b9a00dc1ef03ea2e7200bc2ef061900560f5808700022c0a009c0151492050c18b400b8b6203fa004c873097621b2000c1ab034606b4004873103f6012c0008017019a097c13482d70026002c01580d30cde0112005c1fb027e0e94094846f00be05f400540138002005c12f804b0356068c0d680090e620b5c066831103f6000c0df82f31a7e069c143801b027e3494009401b835607ec0ce81a3005619bc036401780020c440d581a3035a002439881fb0096009c01580d3009a02ec05c87a3003602cc24580b70092007400b81090c5a004a00ec45303f60eb42ce80a1025205f40ae801d024d01260008311034600240d581fb00561e8c00d80bb01a606b4398804b00ca03f40508bc9008b05f43dc8c62804f000418881ab034606b4004873103f60674025802700c210d406a809f0f46006c05383a2804f06ac0d181ad00121cc40fd804b075604fc00bc0031a4a318c002c0050f71004e04280448003000400481ab03f6005c02581a3035a1cc421d80f702f900060d581fb0096068c0d680090e62005c21d844301ee019c05a802b0086004c000831301960bbc0058d0917762a145f8897519da10dc28e80830462009c243886c802f004c0d1819d0002002422981ab03f6012c0a2830503b2058c189816b05f605bc17c813d017202cc00b803503b604ea00bc03511fe1ffc1ae886c8027068c0ce800103560024229804b1b4e11dc00981d903f60c4c0b9816b05f605bc09e80490172005c1038292802f05844ba81188027002423b8da7034600040d581ad0e6207ec02580b5088603dc21d802b00ce0e9414740098096379c004400b92ea2eec65a8a851a0634240a58d01006603ea004c1a30096028c7078043002600041898d73001601cc001800901e601ec04e8062801706ac02581fb035a002a009c1ab0096004c0fd81ad002e002c0394017835607ec00b805e80e706b406f80351a0501a601980c280bb14bc0a9405181560372026c1a3019d008e14c802280930e0c0ef401d826606a41548900801729d40af800a800b024c188830500220124456801d0196004444d8011000a22ac2f680110f560f2432f401d802222c415880cb0022175c44d88ab0ebe0a243ad801d100e0cc42f68cb1051a1a8c29c86f70b5a19dc1bb80d6809300440028160804b0d9c403401d8022201c44d80cb1156007445640059b7203c40498025002207b402483830006001c0268079000a) (q (ReplayFast.packedGroup 3 0x204000889b1b9e084400482b11c1224dc07288a2801300540038011100e006400980cb0002226c184817902ca000c002807509b61c0c0f3875b0ebe005c4498009001a002a000c011002a004c0018807019601fc42080d90032136c37b868712320c44677889300021c02002c011002a004c0018807019601fc4208019000e00141448919112500660088013116212ec45040178022005c420801300060054065807f100d005e00880171126004c48c80cb1162009444d4017802e114c0e3401780260054003801109aa1bf43878003013216ea00ac0111159004e45580118b3a004404c8c6c801b00dc028400b8666) (ReplayFast.packedGroup 0 0x15000e004400980030032136c37b86c7100e032c007807f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20574 : (runProg 6 (evenMask 217) (s20574,get4 s20574 0) p20574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h86 h88 h90 h96 h102 h104 h108 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s20574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4928 u76 76) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z886 u26 26),(R (R Z6655 u44 44) u108 108),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z7406 u44 44) u88 88) u108 108),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,(R u63 Z3140 63)⟩,⟨⟨Z159,(R (R Z5281 u102 102) u112 112),Z159,Z159⟩,⟨(R Z1071 u86 86),Z6853,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2188 u108 108),Z7648,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3519⟩,⟨⟨Z353,(R (R (R Z5530 u26 26) u90 90) u124 124),Z353,Z353⟩,⟨(R (R Z1392 u95 95) u123 123),Z6989,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u113 Z2534 113),(R (R (R Z7818 u44 44) u104 104) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3763⟩,⟨⟨(R u15 Z634 15),(R Z5853 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,Z7186,Z1817,Z1817⟩,Z2763,(R (R Z4610 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z963,(R (R Z6726 u44 44) u108 108),Z963,Z963⟩,⟨Z2045,(R (R Z7448 u44 44) u108 108),Z2045,Z2045⟩,Z3322⟩,⟨⟨Z190,(R (R (R (R Z5331 u26 26) u86 86) u90 90) u102 102),Z190,Z190⟩,⟨Z1090,Z6893,Z1090,Z1090⟩,⟨Z2339,Z7687,Z2339,Z2339⟩,Z3593⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z5564 u26 26) u90 90) u124 124),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z7030 u44 44) u108 108),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u113 Z2568 113),Z3811⟩,⟨⟨Z705,Z6079,Z705,Z705⟩,⟨Z1860,(R (R Z7233 u44 44) u108 108),Z1860,Z1860⟩,(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R Z4775 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5194 u26 26) u86 86) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z981,(R (R Z6759 u44 44) u108 108),Z981,Z981⟩,⟨Z2109,(R Z7510 u88 88),Z2109,Z2109⟩,Z3380⟩,⟨⟨(R u65 Z237 65),(R (R Z5380 u86 86) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z6921,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2365,(R (R Z7726 u44 44) u108 108),Z2365,Z2365⟩,Z3661⟩,⟨⟨(R u65 Z452 65),(R (R Z5650 u120 120) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7113 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2624 113),Z3861⟩,⟨⟨(R u15 Z732 15),Z6199,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,(R Z7276 u104 104),Z1911,Z1911⟩,(R u49 Z2920 49),(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5222 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,(R (R (R Z6801 u44 44) u88 88) u108 108),Z1006,Z1006⟩,⟨Z2153,(R Z7544 u88 88),Z2153,Z2153⟩,Z3452⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z5415 u86 86) u120 120) u124 124),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1260 u26 26),(R (R Z6952 u88 88) u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2510 49),Z7758,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3704⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5792 u102 102) u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1762,(R Z7157 u104 104),Z1762,Z1762⟩,(R Z2696 u120 120),(R (R (R Z4260 u26 26) u86 86) u90 90)⟩,⟨⟨(R u15 Z762 15),(R (R Z6475 u44 44) u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1937,Z7341,Z1937,Z1937⟩,(R Z2991 u26 26),(R (R Z4872 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4942 u76 76) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z6679 u44 44) u108 108),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2032,Z7424,Z2032,Z2032⟩,(R Z3201 u64 64)⟩,⟨⟨Z164,(R Z5289 u120 120),Z164,Z164⟩,⟨Z1077,(R Z6867 u104 104),Z1077,Z1077⟩,⟨(R Z2214 u44 44),(R (R Z7662 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3543⟩,⟨⟨Z368,(R (R (R Z5547 u26 26) u90 90) u112 112),Z368,Z368⟩,⟨Z1404,(R (R Z6996 u44 44) u108 108),Z1404,Z1404⟩,⟨(R u113 Z2540 113),(R (R (R Z7826 u44 44) u104 104) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3769⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5869 u112 112) u120 120) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1822,(R (R Z7197 u44 44) u108 108),Z1822,Z1822⟩,Z2769,(R (R Z4710 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z6733,Z969,Z969⟩,⟨Z2049,(R (R (R Z7469 u44 44) u104 104) u108 108),Z2049,Z2049⟩,Z3327⟩,⟨⟨Z194,(R (R (R Z5335 u26 26) u86 86) u90 90),Z194,Z194⟩,⟨Z1094,Z6901,Z1094,Z1094⟩,⟨(R (R Z2347 u111 111) u125 125),Z7695,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3633⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5571 u26 26) u90 90) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1520,Z7044,Z1520,Z1520⟩,(R u113 Z2572 113),Z3826⟩,⟨⟨Z711,Z6103,Z711,Z711⟩,⟨(R Z1868 u108 108),(R (R Z7243 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u63 Z2815 63),(R Z4784 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5200 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,(R Z6772 u104 104),Z985,Z985⟩,⟨Z2115,(R Z7522 u88 88),Z2115,Z2115⟩,Z3395⟩,⟨⟨Z256,(R (R (R Z5386 u86 86) u102 102) u112 112),Z256,Z256⟩,⟨Z1188,Z6930,Z1188,Z1188⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z7734 u104 104),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,Z3682⟩,⟨⟨Z472,(R Z5755 u102 102),Z472,Z472⟩,⟨Z1712,Z7133,Z1712,Z1712⟩,Z2655,Z3873⟩,⟨⟨(R u15 Z739 15),Z6223,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1922 u102 102),(R (R Z7286 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u49 Z2930 49),(R (R Z4816 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5227 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1016,Z6826,Z1016,Z1016⟩,⟨Z2167,(R (R Z7551 u88 88) u104 104),Z2167,Z2167⟩,Z3488⟩,⟨⟨(R u15 Z318 15),(R Z5470 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1285 u90 90),Z6959,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2521 49),Z7765,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3733⟩,⟨⟨(R u15 Z525 15),(R (R Z5801 u102 102) u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1786,(R (R Z7164 u44 44) u108 108),Z1786,Z1786⟩,Z2700,(R (R (R Z4386 u26 26) u90 90) u102 102)⟩,⟨⟨(R u79 Z786 79),(R (R Z6551 u44 44) u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1941,(R Z7355 u104 104),Z1941,Z1941⟩,(R (R (R Z3017 u90 90) u124 124) u126 126),(R Z4880 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4951 u76 76) u86 86) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z6695,Z917,Z917⟩,⟨Z2036,Z7433,Z2036,Z2036⟩,(R u63 Z3239 63)⟩,⟨⟨Z173,(R (R Z5311 u120 120) u126 126),Z173,Z173⟩,⟨Z1081,(R (R Z6877 u44 44) u108 108),Z1081,Z1081⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z7671 u104 104),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,Z3557⟩,⟨⟨Z374,(R (R (R Z5551 u26 26) u90 90) u102 102),Z374,Z374⟩,⟨(R u96 Z1425 96),(R (R Z7011 u44 44) u108 108),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u49 Z2544 49),(R (R Z7836 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3791⟩,⟨⟨(R u79 Z659 79),(R Z5973 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1830,(R Z7205 u88 88),Z1830,Z1830⟩,Z2777,(R (R Z4748 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5099 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R (R Z6743 u44 44) u108 108),Z973,Z973⟩,⟨Z2053,(R (R Z7480 u44 44) u108 108),Z2053,Z2053⟩,Z3351⟩,⟨⟨(R u1 Z213 1),(R (R (R (R Z5339 u26 26) u86 86) u90 90) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,Z6906,Z1129,Z1129⟩,⟨Z2351,Z7708,Z2351,Z2351⟩,Z3641⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5579 u26 26) u90 90) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7051,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2576 113),Z3832⟩,⟨⟨Z717,Z6123,Z717,Z717⟩,⟨Z1873,(R (R Z7252 u44 44) u108 108),Z1873,Z1873⟩,Z2872,(R Z4791 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5205 u86 86) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z6782,Z989,Z989⟩,⟨Z2134,(R Z7528 u88 88),Z2134,Z2134⟩,Z3408⟩,⟨⟨Z272,(R (R Z5393 u86 86) u112 112),Z272,Z272⟩,⟨Z1195,Z6936,Z1195,Z1195⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7743 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3691⟩,⟨⟨(R Z485 u26 26),(R (R Z5760 u102 102) u126 126),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1737,Z7143,Z1737,Z1737⟩,Z2666,Z3881⟩,⟨⟨(R u79 Z744 79),Z6343,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1928,(R Z7308 u88 88),Z1928,Z1928⟩,(R u113 Z2958 113),(R (R (R Z4823 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5233 u26 26) u90 90) u124 124),Z139,Z139⟩,⟨(R Z1021 u88 88),Z6836,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2179,(R Z7564 u88 88),Z2179,Z2179⟩,Z3495⟩,⟨⟨(R u79 Z334 79),(R (R Z5478 u102 102) u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,Z6979,Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R (R Z7788 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3745⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5811 u102 102) u112 112) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1796,Z7170,Z1796,Z1796⟩,(R u49 Z2719 49),(R (R (R Z4406 u26 26) u90 90) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6583 u44 44) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R (R (R Z7378 u44 44) u104 104) u108 108),Z1977,Z1977⟩,Z3086,(R Z4894 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z948,Z6719,Z948,Z948⟩,⟨Z2041,Z7441,Z2041,Z2041⟩,(R (R u63 Z3247 63) u64 64)⟩,⟨⟨Z183,(R (R Z5324 u86 86) u120 120),Z183,Z183⟩,⟨Z1086,(R Z6887 u88 88),Z1086,Z1086⟩,⟨Z2319,(R (R Z7680 u44 44) u108 108),Z2319,Z2319⟩,Z3579⟩,⟨⟨Z390,(R (R (R (R Z5557 u26 26) u90 90) u102 102) u124 124),Z390,Z390⟩,⟨Z1471,(R Z7020 u104 104),Z1471,Z1471⟩,⟨(R u49 Z2548 49),(R (R Z7847 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3795⟩,⟨⟨Z694,Z6015,Z694,Z694⟩,⟨(R Z1843 u44 44),(R Z7212 u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R (R (R Z2801 u86 86) u120 120) u126 126),Z4769⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5169 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,Z6748,Z977,Z977⟩,⟨Z2096,(R Z7502 u88 88),Z2096,Z2096⟩,Z3359⟩,⟨⟨(R u65 Z226 65),(R (R Z5373 u86 86) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z6914,Z1167,Z1167⟩,⟨Z2360,(R Z7715 u104 104),Z2360,Z2360⟩,Z3647⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5583 u26 26) u90 90) u112 112) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7080,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2598 49),Z3849⟩,⟨⟨Z722,(R (R Z6151 u44 44) u108 108),Z722,Z722⟩,⟨Z1892,(R (R Z7267 u44 44) u108 108),Z1892,Z1892⟩,(R Z2881 u64 64),(R (R Z4799 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5209,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,(R Z6795 u88 88),Z999,Z999⟩,⟨Z2143,(R Z7536 u88 88),Z2143,Z2143⟩,Z3420⟩,⟨⟨(R Z295 u102 102),(R (R Z5402 u86 86) u126 126),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1204 u32 32),(R Z6947 u88 88),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7751 u104 104),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3697⟩,⟨⟨(R Z507 u76 76),(R Z5775 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1758,(R (R (R Z7153 u44 44) u104 104) u108 108),Z1758,Z1758⟩,Z2683,(R (R Z4198 u26 26) u90 90)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z6391 u88 88),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1932,(R Z7317 u88 88),Z1932,Z1932⟩,Z2977,Z4860⟩⟩,⟨⟨⟨Z148,(R Z5268 u102 102),Z148,Z148⟩,⟨Z1046,(R (R Z6843 u44 44) u108 108),Z1046,Z1046⟩,⟨(R Z2183 u108 108),(R (R Z7638 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3501⟩,⟨⟨(R u79 Z343 79),(R (R Z5506 u120 120) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,Z6983,Z1370,Z1370⟩,⟨(R u113 Z2530 113),(R Z7801 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3759⟩,⟨⟨(R Z588 u44 44),(R (R Z5833 u112 112) u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1812,Z7178,Z1812,Z1812⟩,Z2753,(R (R (R Z4415 u26 26) u90 90) u124 124)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6611 u44 44) u108 108),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2002,(R (R Z7390 u44 44) u108 108),Z2002,Z2002⟩,(R u63 Z3125 63),(R (R Z4902 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4934 u76 76) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,Z6663,Z887,Z887⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R Z7408 u88 88),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,Z3194⟩,⟨⟨Z160,(R (R Z5282 u102 102) u120 120),Z160,Z160⟩,⟨(R Z1072 u86 86),Z6854,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2189,Z7650,Z2189,Z2189⟩,Z3521⟩,⟨⟨Z360,(R (R (R Z5542 u26 26) u90 90) u102 102),Z360,Z360⟩,⟨(R (R Z1393 u95 95) u123 123),Z6990,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u113 Z2535 113),(R (R (R Z7823 u44 44) u104 104) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3764⟩,⟨⟨(R u79 Z645 79),(R (R Z5857 u112 112) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1818,(R Z7188 u88 88),Z1818,Z1818⟩,Z2765,(R (R Z4619 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5028 u76 76) u102 102) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z964,Z6727,Z964,Z964⟩,⟨Z2046,Z7450,Z2046,Z2046⟩,Z3324⟩,⟨⟨(R Z191 u76 76),(R (R (R Z5332 u26 26) u86 86) u90 90),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1091,(R (R Z6896 u44 44) u108 108),Z1091,Z1091⟩,⟨(R Z2343 u111 111),Z7689,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3613⟩,⟨⟨Z406,(R (R Z5567 u26 26) u90 90),Z406,Z406⟩,⟨(R (R Z1499 u95 95) u125 125),Z7034,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u113 Z2569 113),Z3813⟩,⟨⟨Z708,(R (R Z6083 u44 44) u108 108),Z708,Z708⟩,⟨(R (R Z1865 u104 104) u108 108),Z7235,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u63 Z2808 63),Z4776⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5195 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z6761,Z982,Z982⟩,⟨Z2110,(R (R (R Z7517 u44 44) u88 88) u108 108),Z2110,Z2110⟩,Z3392⟩,⟨⟨(R u65 Z239 65),(R (R Z5381 u86 86) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1183,Z6922,Z1183,Z1183⟩,⟨Z2369,Z7728,Z2369,Z2369⟩,Z3663⟩,⟨⟨Z455,(R Z5673 u102 102),Z455,Z455⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7130 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2636 113),Z3863⟩,⟨⟨(R u15 Z734 15),Z6203,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1912,(R (R Z7278 u44 44) u108 108),Z1912,Z1912⟩,(R u49 Z2921 49),(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5223 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1010,(R Z6803 u88 88),Z1010,Z1010⟩,⟨Z2154,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),Z2154,Z2154⟩,Z3454⟩,⟨⟨(R u15 Z308 15),(R (R Z5418 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1273,(R (R (R Z6954 u44 44) u88 88) u108 108),Z1273,Z1273⟩,⟨(R u49 Z2514 49),(R (R Z7760 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3706⟩,⟨⟨Z512,(R (R Z5793 u102 102) u120 120),Z512,Z512⟩,⟨(R Z1763 u102 102),(R (R Z7158 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2697 u124 124),(R (R Z4302 u86 86) u120 120)⟩,⟨⟨(R u15 Z763 15),(R (R Z6515 u44 44) u108 108),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1938,(R Z7346 u104 104),Z1938,Z1938⟩,(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z4873 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z6683 u44 44) u108 108),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2033,Z7425,Z2033,Z2033⟩,(R Z3203 u64 64)⟩,⟨⟨Z165,(R Z5300 u120 120),Z165,Z165⟩,⟨Z1078,(R (R Z6874 u44 44) u108 108),Z1078,Z1078⟩,⟨Z2230,(R (R (R Z7668 u44 44) u104 104) u108 108),Z2230,Z2230⟩,Z3546⟩,⟨⟨Z369,(R (R (R Z5548 u26 26) u90 90) u120 120),Z369,Z369⟩,⟨Z1414,Z6998,Z1414,Z1414⟩,⟨Z2541,(R Z7828 u104 104),Z2541,Z2541⟩,Z3771⟩,⟨⟨(R u79 Z656 79),Z5955,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1824,Z7200,Z1824,Z1824⟩,Z2773,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5055 u76 76) u120 120) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,Z6735,Z970,Z970⟩,⟨Z2050,(R Z7470 u104 104),Z2050,Z2050⟩,Z3328⟩,⟨⟨(R u1 Z199 1),(R (R (R (R Z5336 u26 26) u86 86) u90 90) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1095,Z6902,Z1095,Z1095⟩,⟨Z2348,(R Z7698 u104 104),Z2348,Z2348⟩,Z3635⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1529 96),Z7045,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u113 Z2573 113),Z3829⟩,⟨⟨Z714,Z6107,Z714,Z714⟩,⟨(R (R Z1869 u104 104) u108 108),Z7246,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u63 Z2826 63),(R (R (R Z4785 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5201 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R (R Z6774 u44 44) u108 108),Z986,Z986⟩,⟨Z2116,(R Z7523 u88 88),Z2116,Z2116⟩,Z3397⟩,⟨⟨Z261,(R (R (R Z5387 u86 86) u102 102) u120 120),Z261,Z261⟩,⟨Z1189,(R Z6932 u88 88),Z1189,Z1189⟩,⟨(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R Z7736 u44 44) u108 108),(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R (R Z2400 u102 102) u112 112) u126 126)⟩,Z3684⟩,⟨⟨(R Z482 u26 26),(R (R Z5757 u102 102) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1733,Z7136,Z1733,Z1733⟩,Z2656,Z3874⟩,⟨⟨(R u15 Z741 15),Z6227,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z7290,Z1923,Z1923⟩,(R u49 Z2932 49),(R (R (R Z4817 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5230 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1017 u88 88),Z6827,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2169,(R (R (R Z7558 u44 44) u88 88) u108 108),Z2169,Z2169⟩,Z3489⟩,⟨⟨(R u15 Z320 15),(R Z5473 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),Z6971,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2522 49),Z7766,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3735⟩,⟨⟨(R u79 Z550 79),(R (R Z5803 u102 102) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1787,(R (R Z7165 u44 44) u108 108),Z1787,Z1787⟩,(R u49 Z2705 49),(R (R Z4392 u26 26) u90 90)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6559,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1942,(R (R Z7357 u44 44) u108 108),Z1942,Z1942⟩,(R u63 Z3024 63),(R Z4881 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z6703,Z940,Z940⟩,⟨Z2038,Z7434,Z2038,Z2038⟩,(R u63 Z3241 63)⟩,⟨⟨Z174,(R (R (R Z5313 u26 26) u86 86) u90 90),Z174,Z174⟩,⟨Z1082,Z6881,Z1082,Z1082⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z7673 u44 44) u108 108),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3559⟩,⟨⟨Z377,(R (R (R Z5552 u26 26) u90 90) u102 102),Z377,Z377⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z7014,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2545 49),Z7839,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3792⟩,⟨⟨(R u79 Z660 79),Z5999,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1831,(R Z7207 u88 88),Z1831,Z1831⟩,Z2778,Z4753⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5113 u26 26) u90 90) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,Z6744,Z974,Z974⟩,⟨Z2054,(R (R Z7481 u44 44) u108 108),Z2054,Z2054⟩,Z3352⟩,⟨⟨Z218,(R Z5342 u86 86),Z218,Z218⟩,⟨Z1130,Z6907,Z1130,Z1130⟩,⟨Z2354,Z7710,Z2354,Z2354⟩,Z3642⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5580 u26 26) u90 90) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7052,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2577 113),Z3842⟩,⟨⟨Z718,Z6135,Z718,Z718⟩,⟨Z1885,Z7254,Z1885,Z1885⟩,Z2875,(R (R Z4795 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5206 u86 86) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,Z6791,Z990,Z990⟩,⟨Z2136,(R Z7529 u88 88),Z2136,Z2136⟩,Z3412⟩,⟨⟨Z275,(R (R Z5394 u86 86) u120 120),Z275,Z275⟩,⟨Z1198,(R (R Z6941 u44 44) u108 108),Z1198,Z1198⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7745,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3692⟩,⟨⟨Z492,(R Z5764 u112 112),Z492,Z492⟩,⟨Z1752,(R (R Z7147 u44 44) u108 108),Z1752,Z1752⟩,Z2667,Z3886⟩,⟨⟨(R u79 Z747 79),(R (R Z6375 u88 88) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,(R Z7312 u88 88),Z1929,Z1929⟩,Z2965,(R (R (R Z4824 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5234 u26 26) u90 90) u126 126),Z141,Z141⟩,⟨(R Z1022 u88 88),Z6837,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2180,(R (R Z7573 u44 44) u108 108),Z2180,Z2180⟩,Z3496⟩,⟨⟨(R u79 Z335 79),(R Z5484 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,Z6980,Z1366,Z1366⟩,⟨(R u113 Z2527 113),Z7794,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3746⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5812 u102 102) u112 112) u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1797,Z7172,Z1797,Z1797⟩,(R u113 Z2732 113),(R (R (R Z4410 u26 26) u90 90) u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6587,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,(R Z7380 u104 104),Z1978,Z1978⟩,(R (R Z3094 u44 44) u64 64),(R (R Z4898 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z949,Z6720,Z949,Z949⟩,⟨Z2042,Z7442,Z2042,Z2042⟩,Z3317⟩,⟨⟨Z186,(R (R (R Z5327 u26 26) u86 86) u90 90),Z186,Z186⟩,⟨Z1087,Z6888,Z1087,Z1087⟩,⟨Z2326,(R (R Z7681 u44 44) u108 108),Z2326,Z2326⟩,Z3581⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z5558 u26 26) u90 90) u102 102) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1478,(R (R Z7027 u44 44) u108 108),Z1478,Z1478⟩,⟨(R u49 Z2549 49),(R (R Z7848 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3799⟩,⟨⟨Z695,Z6023,Z695,Z695⟩,⟨Z1847,(R Z7213 u88 88),Z1847,Z1847⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5179 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z978,(R Z6750 u88 88),Z978,Z978⟩,⟨Z2104,(R Z7506 u88 88),Z2104,Z2104⟩,Z3365⟩,⟨⟨(R u65 Z227 65),(R Z5374 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6915,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2362,(R Z7716 u104 104),Z2362,Z2362⟩,Z3649⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5584 u26 26) u90 90) u120 120) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7083 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2610 49),Z3854⟩,⟨⟨Z723,Z6159,Z723,Z723⟩,⟨Z1893,(R (R (R Z7273 u44 44) u104 104) u108 108),Z1893,Z1893⟩,(R Z2883 u64 64),(R Z4804 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5212,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1000,(R Z6796 u88 88),Z1000,Z1000⟩,⟨Z2144,(R Z7537 u88 88),Z2144,Z2144⟩,Z3432⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5405 u86 86) u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1205,(R Z6948 u88 88),Z1205,Z1205⟩,⟨(R Z2478 u64 64),(R Z7752 u104 104),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3699⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5779 u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1759 u102 102),(R Z7154 u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2689,(R (R (R Z4257 u26 26) u86 86) u90 90)⟩,⟨⟨Z758,(R Z6395 u88 88),Z758,Z758⟩,⟨Z1934,(R Z7318 u88 88),Z1934,Z1934⟩,Z2986,(R Z4864 u112 112)⟩⟩,⟨⟨⟨Z150,(R Z5273 u112 112),Z150,Z150⟩,⟨Z1048,Z6845,Z1048,Z1048⟩,⟨(R Z2184 u108 108),Z7641,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3505⟩,⟨⟨(R u79 Z344 79),(R (R Z5507 u120 120) u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,Z6984,Z1375,Z1375⟩,⟨(R u113 Z2531 113),(R (R Z7810 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3760⟩,⟨⟨(R Z590 u44 44),(R (R Z5835 u120 120) u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1813,(R Z7181 u104 104),Z1813,Z1813⟩,Z2756,(R (R (R Z4420 u26 26) u90 90) u126 126)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6619,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,Z7395,Z2016,Z2016⟩,(R u63 Z3126 63),(R (R Z4921 u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4937 u76 76) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u26 26),Z6667,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7409 u88 88),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3195⟩,⟨⟨Z161,(R (R Z5283 u102 102) u124 124),Z161,Z161⟩,⟨(R Z1074 u86 86),(R (R (R Z6864 u44 44) u104 104) u108 108),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2211 u44 44),(R (R Z7655 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3527⟩,⟨⟨Z365,(R (R Z5543 u26 26) u90 90),Z365,Z365⟩,⟨Z1394,Z6993,Z1394,Z1394⟩,⟨(R u113 Z2536 113),(R (R (R Z7824 u44 44) u104 104) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3765⟩,⟨⟨(R u79 Z646 79),(R (R Z5859 u112 112) u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1819,Z7192,Z1819,Z1819⟩,Z2767,(R Z4678 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5033 u76 76) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z966,Z6729,Z966,Z966⟩,⟨Z2047,Z7451,Z2047,Z2047⟩,Z3325⟩,⟨⟨(R Z192 u76 76),(R (R (R Z5333 u26 26) u86 86) u90 90),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1092,Z6899,Z1092,Z1092⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7690 u104 104),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3620⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1500,Z7036,Z1500,Z1500⟩,(R u113 Z2570 113),Z3817⟩,⟨⟨Z709,Z6091,Z709,Z709⟩,⟨(R (R Z1866 u104 104) u108 108),Z7236,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u63 Z2811 63),(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5198 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z983,Z6763,Z983,Z983⟩,⟨Z2112,(R Z7519 u88 88),Z2112,Z2112⟩,Z3393⟩,⟨⟨Z247,(R (R Z5382 u86 86) u102 102),Z247,Z247⟩,⟨Z1185,(R (R Z6927 u44 44) u108 108),Z1185,Z1185⟩,⟨Z2381,Z7730,Z2381,Z2381⟩,Z3665⟩,⟨⟨Z459,(R Z5753 u102 102),Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7131,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2647,Z3866⟩,⟨⟨(R u15 Z735 15),Z6211,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),(R (R Z7284 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u49 Z2927 49),(R Z4812 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5225 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1011,(R Z6804 u88 88),Z1011,Z1011⟩,⟨Z2155,(R (R Z7549 u88 88) u104 104),Z2155,Z2155⟩,Z3460⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),(R Z6956 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2515 49),(R (R Z7761 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3716⟩,⟨⟨(R u15 Z518 15),(R (R Z5794 u102 102) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1765,Z7159,Z1765,Z1765⟩,(R (R Z2698 u120 120) u124 124),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨(R u15 Z765 15),Z6527,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1939,Z7351,Z1939,Z1939⟩,(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R Z4874 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4949 u76 76) u86 86) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z914 u90 90),(R (R Z6687 u44 44) u108 108),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2034,(R (R Z7429 u44 44) u108 108),Z2034,Z2034⟩,(R u63 Z3237 63)⟩,⟨⟨Z166,(R (R Z5307 u112 112) u120 120),Z166,Z166⟩,⟨Z1079,(R (R Z6875 u44 44) u108 108),Z1079,Z1079⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z7669 u104 104),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,Z3547⟩,⟨⟨Z372,(R (R (R Z5549 u26 26) u90 90) u124 124),Z372,Z372⟩,⟨(R (R Z1415 u26 26) u32 32),Z6999,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u49 Z2542 49),(R Z7829 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3773⟩,⟨⟨(R u79 Z657 79),Z5959,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1825,(R Z7203 u88 88),Z1825,Z1825⟩,Z2775,(R (R (R Z4737 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z5059 u26 26) u90 90),Z35,Z35⟩,⟨Z971,Z6737,Z971,Z971⟩,⟨Z2051,(R Z7471 u104 104),Z2051,Z2051⟩,Z3333⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z5337 u26 26) u86 86) u90 90) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,(R Z6903 u88 88),Z1096,Z1096⟩,⟨Z2349,Z7702,Z2349,Z2349⟩,Z3637⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R Z7046 u104 104),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,(R u113 Z2574 113),Z3830⟩,⟨⟨Z715,(R Z6115 u88 88),Z715,Z715⟩,⟨(R (R Z1870 u104 104) u108 108),Z7249,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2866,(R Z4789 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5202 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z987,Z6776,Z987,Z987⟩,⟨Z2121,(R (R Z7524 u88 88) u104 104),Z2121,Z2121⟩,Z3399⟩,⟨⟨Z262,(R (R (R Z5388 u86 86) u102 102) u124 124),Z262,Z262⟩,⟨Z1192,Z6934,Z1192,Z1192⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7738,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3689⟩,⟨⟨(R Z483 u26 26),(R (R Z5758 u102 102) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1735,Z7137,Z1735,Z1735⟩,Z2664,Z3875⟩,⟨⟨(R u79 Z742 79),Z6319,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1925,Z7296,Z1925,Z1925⟩,(R u113 Z2946 113),(R (R Z4819 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1018 u88 88),Z6830,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2170,(R (R (R Z7559 u44 44) u88 88) u108 108),Z2170,Z2170⟩,Z3491⟩,⟨⟨(R u79 Z328 79),(R Z5474 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,Z6972,Z1287,Z1287⟩,⟨(R u49 Z2524 49),(R (R (R Z7777 u44 44) u104 104) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3742⟩,⟨⟨(R u79 Z551 79),(R (R Z5804 u102 102) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1788,(R (R Z7166 u44 44) u108 108),Z1788,Z1788⟩,(R u49 Z2706 49),(R (R Z4393 u26 26) u90 90)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6571,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1943,Z7359,Z1943,Z1943⟩,(R u63 Z3025 63),(R Z4890 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4962 u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z6713,Z941,Z941⟩,⟨Z2039,(R Z7437 u104 104),Z2039,Z2039⟩,(R u63 Z3242 63)⟩,⟨⟨Z179,(R Z5317 u86 86),Z179,Z179⟩,⟨Z1083,Z6884,Z1083,Z1083⟩,⟨Z2295,(R (R Z7678 u44 44) u108 108),Z2295,Z2295⟩,Z3572⟩,⟨⟨Z378,(R (R (R (R Z5555 u26 26) u90 90) u102 102) u112 112),Z378,Z378⟩,⟨Z1447,(R (R (R Z7017 u44 44) u104 104) u108 108),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R (R Z7843 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3793⟩,⟨⟨Z671,Z6007,Z671,Z671⟩,⟨Z1834,(R (R Z7208 u88 88) u104 104),Z1834,Z1834⟩,Z2779,(R Z4765 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5124 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z975,Z6746,Z975,Z975⟩,⟨Z2055,(R (R Z7482 u44 44) u108 108),Z2055,Z2055⟩,Z3355⟩,⟨⟨(R u65 Z221 65),(R (R Z5343 u86 86) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,(R Z6910 u104 104),Z1153,Z1153⟩,⟨Z2358,(R (R (R Z7713 u44 44) u104 104) u108 108),Z2358,Z2358⟩,Z3644⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z7063 u44 44) u108 108),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,Z2593,Z3847⟩,⟨⟨Z720,Z6139,Z720,Z720⟩,⟨Z1886,Z7255,Z1886,Z1886⟩,Z2878,(R (R Z4796 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5207 u86 86) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z995,(R Z6793 u88 88),Z995,Z995⟩,⟨Z2141,(R (R Z7532 u88 88) u104 104),Z2141,Z2141⟩,Z3417⟩,⟨⟨Z284,(R Z5398 u86 86),Z284,Z284⟩,⟨Z1201,Z6943,Z1201,Z1201⟩,⟨(R (R Z2475 u44 44) u64 64),Z7746,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3694⟩,⟨⟨Z503,(R Z5765 u120 120),Z503,Z503⟩,⟨Z1753,Z7150,Z1753,Z1753⟩,Z2670,(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,(R (R Z7313 u88 88) u104 104),Z1930,Z1930⟩,Z2966,(R (R (R Z4825 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨Z146,(R Z5238 u102 102),Z146,Z146⟩,⟨Z1023,Z6839,Z1023,Z1023⟩,⟨Z2181,(R (R (R Z7613 u44 44) u104 104) u108 108),Z2181,Z2181⟩,Z3498⟩,⟨⟨(R u79 Z340 79),(R Z5495 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1367,Z6981,Z1367,Z1367⟩,⟨(R u113 Z2528 113),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3756⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5814 u102 102) u120 120) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1798,(R Z7174 u88 88),Z1798,Z1798⟩,(R u113 Z2733 113),(R (R (R Z4412 u26 26) u90 90) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6591,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1980,(R Z7381 u104 104),Z1980,Z1980⟩,(R (R Z3096 u44 44) u64 64),(R (R Z4899 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z6722,Z950,Z950⟩,⟨Z2043,Z7445,Z2043,Z2043⟩,Z3318⟩,⟨⟨(R Z188 u76 76),(R (R (R Z5328 u26 26) u86 86) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1088,Z6890,Z1088,Z1088⟩,⟨Z2328,Z7683,Z2328,Z2328⟩,Z3585⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z5562 u26 26) u90 90) u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1481,(R (R Z7028 u44 44) u108 108),Z1481,Z1481⟩,(R u49 Z2550 49),Z3800⟩,⟨⟨Z702,Z6035,Z702,Z702⟩,⟨Z1848,(R Z7220 u104 104),Z1848,Z1848⟩,(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),Z4771⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5190 u120 120) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,Z6752,Z979,Z979⟩,⟨Z2107,(R (R (R Z7507 u44 44) u88 88) u108 108),Z2107,Z2107⟩,Z3375⟩,⟨⟨(R u65 Z232 65),(R (R Z5378 u86 86) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z6917,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2363,(R (R Z7724 u44 44) u108 108),Z2363,Z2363⟩,Z3651⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5585 u26 26) u90 90) u120 120) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2619,Z3858⟩,⟨⟨(R u15 Z726 15),Z6163,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1894,(R Z7274 u104 104),Z1894,Z1894⟩,(R Z2884 u64 64),Z4805⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5218 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,(R Z6798 u88 88),Z1004,Z1004⟩,⟨Z2145,(R (R Z7539 u88 88) u104 104),Z2145,Z2145⟩,Z3434⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z5412 u86 86) u112 112) u120 120),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1208 u32 32),(R Z6949 u88 88),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7754 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3701⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5783 u112 112) u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1760 u102 102),(R Z7155 u104 104),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R Z2694 u120 120) u124 124),(R (R (R Z4258 u26 26) u86 86) u90 90)⟩,⟨⟨(R u15 Z759 15),Z6443,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1935,(R (R Z7338 u44 44) u108 108),Z1935,Z1935⟩,(R Z2989 u26 26),(R Z4865 u120 120)⟩⟩,⟨⟨⟨Z152,(R Z5274 u120 120),Z152,Z152⟩,⟨Z1063,(R Z6849 u104 104),Z1063,Z1063⟩,⟨(R Z2186 u108 108),(R Z7645 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3510⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z6985 u104 104),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u113 Z2532 113),(R (R Z7811 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3761⟩,⟨⟨(R u15 Z619 15),(R Z5839 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1814,(R (R Z7183 u44 44) u108 108),Z1814,Z1814⟩,Z2757,(R Z4574 u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6623,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z7400 u88 88),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,(R u63 Z3127 63),(R Z4922 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z889 u26 26),(R (R Z6675 u44 44) u108 108),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2031,Z7423,Z2031,Z2031⟩,Z3196⟩,⟨⟨Z163,(R Z5288 u112 112),Z163,Z163⟩,⟨Z1075,(R Z6866 u104 104),Z1075,Z1075⟩,⟨(R Z2212 u44 44),Z7658,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3536⟩,⟨⟨Z366,(R (R Z5544 u26 26) u90 90),Z366,Z366⟩,⟨Z1403,(R Z6994 u104 104),Z1403,Z1403⟩,⟨(R u113 Z2537 113),(R (R (R Z7825 u44 44) u104 104) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3767⟩,⟨⟨(R u79 Z647 79),(R (R Z5863 u112 112) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1821,(R Z7195 u104 104),Z1821,Z1821⟩,Z2768,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5044 u76 76) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,Z6731,Z967,Z967⟩,⟨Z2048,Z7452,Z2048,Z2048⟩,Z3326⟩,⟨⟨(R Z193 u76 76),(R (R (R Z5334 u26 26) u86 86) u90 90),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1093,Z6900,Z1093,Z1093⟩,⟨(R (R Z2345 u111 111) u125 125),Z7693,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3632⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1509,Z7040,Z1509,Z1509⟩,(R u113 Z2571 113),Z3823⟩,⟨⟨Z710,Z6095,Z710,Z710⟩,⟨(R Z1867 u104 104),(R Z7241 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u63 Z2814 63),(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5199 u86 86) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z984,(R Z6765 u88 88),Z984,Z984⟩,⟨Z2113,(R Z7520 u88 88),Z2113,Z2113⟩,Z3394⟩,⟨⟨Z250,(R (R Z5383 u86 86) u102 102),Z250,Z250⟩,⟨Z1186,Z6929,Z1186,Z1186⟩,⟨(R (R (R Z2398 u102 102) u112 112) u126 126),Z7732,(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R (R Z2398 u102 102) u112 112) u126 126)⟩,Z3680⟩,⟨⟨Z460,(R Z5754 u102 102),Z460,Z460⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7132 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2653,Z3868⟩,⟨⟨(R u15 Z737 15),(R (R Z6215 u44 44) u108 108),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1920 u102 102),(R (R Z7285 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u49 Z2929 49),(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1012,(R (R Z6824 u44 44) u108 108),Z1012,Z1012⟩,⟨Z2156,(R (R Z7550 u88 88) u104 104),Z2156,Z2156⟩,Z3467⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5429 u26 26) u90 90) u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1283 u90 90),(R Z6957 u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2518 49),(R (R Z7762 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3719⟩,⟨⟨(R u15 Z519 15),(R (R Z5799 u102 102) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1782,Z7162,Z1782,Z1782⟩,(R (R Z2699 u120 120) u124 124),(R Z4358 u120 120)⟩,⟨⟨(R u15 Z767 15),Z6535,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1940,Z7354,Z1940,Z1940⟩,(R (R Z3015 u90 90) u124 124),(R Z4879 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4950 u76 76) u86 86) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z6691,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2035,Z7431,Z2035,Z2035⟩,(R u63 Z3238 63)⟩,⟨⟨Z167,(R (R Z5310 u120 120) u124 124),Z167,Z167⟩,⟨Z1080,(R (R Z6876 u44 44) u108 108),Z1080,Z1080⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z7670 u104 104),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,Z3553⟩,⟨⟨Z373,(R (R (R Z5550 u26 26) u90 90) u126 126),Z373,Z373⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z7009 u104 104),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u49 Z2543 49),(R Z7830 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3787⟩,⟨⟨(R u79 Z658 79),Z5963,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1828,(R Z7204 u88 88),Z1828,Z1828⟩,Z2776,(R (R Z4747 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z972,Z6740,Z972,Z972⟩,⟨Z2052,(R Z7472 u104 104),Z2052,Z2052⟩,Z3341⟩,⟨⟨(R u1 Z201 1),(R (R (R (R Z5338 u26 26) u86 86) u90 90) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1097,Z6905,Z1097,Z1097⟩,⟨Z2350,Z7703,Z2350,Z2350⟩,Z3639⟩,⟨⟨Z429,(R (R (R Z5577 u26 26) u90 90) u112 112),Z429,Z429⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7048 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2575 113),Z3831⟩,⟨⟨Z716,Z6119,Z716,Z716⟩,⟨Z1871,(R Z7250 u104 104),Z1871,Z1871⟩,Z2871,(R (R Z4790 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5204 u86 86) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,Z6781,Z988,Z988⟩,⟨Z2133,(R (R (R Z7526 u44 44) u88 88) u108 108),Z2133,Z2133⟩,Z3405⟩,⟨⟨Z270,(R Z5390 u86 86),Z270,Z270⟩,⟨Z1194,Z6935,Z1194,Z1194⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7741 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3690⟩,⟨⟨(R Z484 u26 26),(R (R Z5759 u102 102) u124 124),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1736,(R (R Z7140 u44 44) u108 108),Z1736,Z1736⟩,Z2665,Z3880⟩,⟨⟨(R u79 Z743 79),Z6339,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1927,Z7305,Z1927,Z1927⟩,(R u113 Z2947 113),(R (R (R Z4822 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1019 u88 88),(R Z6832 u104 104),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2171,(R (R (R Z7560 u44 44) u88 88) u108 108),Z2171,Z2171⟩,Z3493⟩,⟨⟨(R u79 Z331 79),(R (R Z5477 u102 102) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R (R Z6977 u44 44) u108 108),Z1341,Z1341⟩,⟨(R u113 Z2525 113),(R Z7780 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3743⟩,⟨⟨(R u79 Z555 79),(R (R Z5807 u102 102) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1789,Z7169,Z1789,Z1789⟩,(R u49 Z2707 49),(R (R Z4398 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6579,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1944,(R Z7363 u104 104),Z1944,Z1944⟩,(R u63 Z3037 63),(R Z4891 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4963 u76 76) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z6716,Z943,Z943⟩,⟨Z2040,(R (R Z7439 u44 44) u108 108),Z2040,Z2040⟩,(R u63 Z3244 63)⟩,⟨⟨Z180,(R (R Z5318 u86 86) u102 102),Z180,Z180⟩,⟨Z1085,Z6886,Z1085,Z1085⟩,⟨Z2300,(R (R Z7679 u44 44) u108 108),Z2300,Z2300⟩,Z3575⟩,⟨⟨Z380,(R (R (R (R Z5556 u26 26) u90 90) u102 102) u120 120),Z380,Z380⟩,⟨Z1452,(R Z7019 u104 104),Z1452,Z1452⟩,⟨(R u49 Z2547 49),(R (R Z7846 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3794⟩,⟨⟨Z676,(R (R Z6011 u44 44) u108 108),Z676,Z676⟩,⟨Z1837,(R (R (R Z7210 u44 44) u88 88) u108 108),Z1837,Z1837⟩,(R (R (R Z2800 u102 102) u120 120) u126 126),(R Z4768 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5148 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,Z6747,Z976,Z976⟩,⟨Z2083,Z7486,Z2083,Z2083⟩,Z3357⟩,⟨⟨(R u65 Z225 65),(R Z5356 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,(R (R Z6912 u44 44) u108 108),Z1154,Z1154⟩,⟨Z2359,(R Z7714 u104 104),Z2359,Z2359⟩,Z3645⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z7077 u44 44) u108 108),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,(R u49 Z2597 49),Z3848⟩,⟨⟨Z721,Z6147,Z721,Z721⟩,⟨Z1891,(R (R Z7260 u44 44) u108 108),Z1891,Z1891⟩,(R Z2880 u64 64),(R (R Z4797 u86 86) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5208 u26 26) u90 90),Z88,Z88⟩,⟨Z998,(R Z6794 u88 88),Z998,Z998⟩,⟨Z2142,(R (R (R Z7534 u44 44) u88 88) u108 108),Z2142,Z2142⟩,Z3418⟩,⟨⟨(R Z294 u86 86),(R (R Z5399 u86 86) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1203 u32 32),Z6944,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2476 u44 44),(R (R (R Z7749 u44 44) u104 104) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3696⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5772 u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1754,Z7151,Z1754,Z1754⟩,Z2671,(R (R (R Z4066 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z751 79),(R Z6387 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1931,(R (R (R Z7315 u44 44) u88 88) u108 108),Z1931,Z1931⟩,Z2976,(R Z4859 u102 102)⟩⟩,⟨⟨⟨Z147,(R Z5244 u120 120),Z147,Z147⟩,⟨Z1025,(R Z6841 u104 104),Z1025,Z1025⟩,⟨Z2182,(R Z7614 u104 104),Z2182,Z2182⟩,Z3500⟩,⟨⟨(R u79 Z341 79),(R Z5496 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,Z6982,Z1369,Z1369⟩,⟨(R u113 Z2529 113),(R Z7800 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3758⟩,⟨⟨Z579,(R (R Z5832 u112 112) u120 120),Z579,Z579⟩,⟨Z1808,Z7176,Z1808,Z1808⟩,(R u113 Z2745 113),(R (R (R Z4413 u26 26) u90 90) u124 124)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6595,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2001,(R (R Z7389 u44 44) u108 108),Z2001,Z2001⟩,(R (R Z3097 u44 44) u64 64),(R (R Z4901 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z6723,Z961,Z961⟩,⟨Z2044,(R Z7446 u104 104),Z2044,Z2044⟩,Z3320⟩,⟨⟨(R Z189 u76 76),(R (R (R Z5330 u26 26) u86 86) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1089,Z6892,Z1089,Z1089⟩,⟨Z2330,Z7685,Z2330,Z2330⟩,Z3589⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z5563 u26 26) u90 90) u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z7029 u44 44) u108 108),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u49 Z2551 49),Z3810⟩,⟨⟨Z703,Z6071,Z703,Z703⟩,⟨Z1854,(R (R Z7222 u44 44) u108 108),Z1854,Z1854⟩,(R (R (R Z2804 u86 86) u102 102) u126 126),Z4774⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5193 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R Z6757 u104 104),Z980,Z980⟩,⟨Z2108,(R Z7509 u88 88),Z2108,Z2108⟩,Z3378⟩,⟨⟨(R u65 Z233 65),(R (R Z5379 u86 86) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z6920,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2364,(R (R Z7725 u44 44) u108 108),Z2364,Z2364⟩,Z3656⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z5586 u26 26) u90 90) u124 124) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7102 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2623 113),Z3860⟩,⟨⟨(R u15 Z730 15),(R Z6179 u88 88),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1896,(R Z7275 u104 104),Z1896,Z1896⟩,(R Z2885 u64 64),(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5219 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,(R (R Z6799 u88 88) u104 104),Z1005,Z1005⟩,⟨Z2146,(R (R (R Z7541 u44 44) u88 88) u108 108),Z2146,Z2146⟩,Z3437⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5413 u86 86) u112 112) u124 124),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1257 u26 26),(R Z6951 u88 88),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u49 Z2509 49),Z7755,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3703⟩,⟨⟨(R Z510 u90 90),(R (R Z5787 u120 120) u126 126),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1761 u102 102),(R Z7156 u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2695 u120 120) u124 124),(R (R (R Z4259 u26 26) u86 86) u90 90)⟩,⟨⟨(R u15 Z760 15),(R (R Z6473 u44 44) u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1936,Z7340,Z1936,Z1936⟩,(R Z2990 u26 26),(R Z4868 u102 102)⟩⟩,⟨⟨⟨Z158,(R Z5277 u102 102),Z158,Z158⟩,⟨(R Z1070 u86 86),(R (R Z6851 u44 44) u108 108),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2187,(R (R Z7647 u44 44) u108 108),Z2187,Z2187⟩,Z3517⟩,⟨⟨Z349,(R (R (R Z5519 u26 26) u90 90) u124 124),Z349,Z349⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z6987 u44 44) u108 108),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u113 Z2533 113),Z7815,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3762⟩,⟨⟨(R u15 Z620 15),(R (R Z5847 u112 112) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1815,Z7185,Z1815,Z1815⟩,Z2762,(R (R Z4606 u102 102) u112 112)⟩,⟨⟨Z864,(R (R (R Z6635 u44 44) u104 104) u108 108),Z864,Z864⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7404 u88 88) u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u63 Z3128 63),(R (R (R Z4923 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20574 ok20574)
