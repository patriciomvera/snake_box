import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s37664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 7305793452179133595690) (lf 57349)) (node (lf 4362346513) (lf 105559559241763) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231151776) (lf 1135001672419278892) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 128108541542568) (lf 14966734898) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1812045835) (lf 3457353) (lf 127558113624156) (lf 1812045835)) (node (lf 32438747504683) (lf 8855211853688846254096) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906463885) (lf 927841584031383604) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 945864779774967878) (lf 1974385) (lf 1974385))) (node (node (lf 114908697043081) (lf 3449251) (lf 8707908141265799938108) (lf 114908697043081)) (node (lf 64325255864371) (lf 6862963500321660567580) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810643) (lf 927847084408291392) (lf 1810643) (lf 1810643)) (node (lf 66528440393785) (lf 9002839845076273135624) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698127515) (lf 92367030124579) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 783718700582027304) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450596896) (lf 1004393985764278284) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 974943) (lf 97866467393556) (lf 974943) (lf 974943)))) (node (node (node (lf 1597579) (lf 3162411) (lf 107764488110136) (lf 1597579)) (node (lf 15302230184) (lf 131954482479190) (lf 15302230184) (lf 15302230184)) (node (lf 5839118407) (lf 927836087681400876) (lf 5839118407) (lf 5839118407)) (node (lf 16040943787) (lf 14094426194) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 3424599) (lf 7305757431078695960632) (lf 15944059559941)) (node (lf 1417261) (lf 79171280076816) (lf 1417261) (lf 1417261)) (node (lf 1062970472298741900) (lf 105559559241780) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1153054011731837160) (lf 990907373118521426) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 3473791) (lf 8560199086184591867974) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 927827290380206108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482261) (lf 981897974907617358) (lf 16443482261) (lf 16443482261)) (node (lf 16980599027) (lf 8560181037701221892104) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 1135014320024813612) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860077) (lf 819747499211669544) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 1044940126306500620) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 7305739396888977145876) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 129754989428796) (lf 13221601413)) (node (lf 127005338443943) (lf 702640710196887568) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436383241) (lf 837765192095268910) (lf 5436383241) (lf 5436383241)) (node (lf 132507057873069) (lf 1004406082942500914) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95118293049477) (lf 3514795) (lf 8560235107285029503032) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 8855301925681393827856) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092566125297862) (lf 138546787385396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 8559919828922833928200) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 107212048089104) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 864776896133988380) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 9298239996915272777818) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 97865930522636) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6936696433977169445004) (lf 107215269134388) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399599773) (lf 927833890268758056) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876165) (lf 990896931314827284) (lf 1876165) (lf 1876165)) (node (lf 17248952513) (lf 8560054953404329705510) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 134153707094086) (lf 7305658333200028598407)) (node (lf 1333122668064743462) (lf 7600815242275805528080) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14698537163) (lf 864786791738638382) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 891820484734795844) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3375473) (lf 8560181066288524214332) (lf 13892706443)) (node (lf 32439284441139) (lf 9298239956233342550032) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 7600923351756606799930) (lf 16174948559) (lf 16174948559)) (node (lf 13724936101522781798452) (lf 8560054936911655288840) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1319061) (lf 878307490923020316) (lf 1319061) (lf 1319061)) (node (lf 33539064487979) (lf 6420241649148895789096) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 1004400582565707784) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 8560117989505461846028) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564833) (lf 981891933365026870) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 6715398563727063498796) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 1044957720237375526) (lf 1908841) (lf 1908841)) (node (lf 3260685) (lf 8707908129171172032550) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3522845) (lf 101167015591986) (lf 90119)) (node (lf 10805813393) (lf 105561169854499) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 8855256905078282829868) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 14966816828) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3293515) (lf 134155988795496) (lf 9597722763)) (node (lf 102816082665643) (lf 6862972500923845558288) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906611409) (lf 100063611633716) (lf 15906611409) (lf 15906611409)) (node (lf 13577312605488510992464) (lf 1044943972181205062) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 936828446616682632) (lf 3187075) (lf 8117459212916736180292) (lf 936828446616682632)) (node (lf 33538930286613) (lf 774704904257503260) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832787653) (lf 105561170034752) (lf 14832787653) (lf 14832787653)) (node (lf 13872528070710259515496) (lf 8117414143935113560072) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111115) (lf 94561490010147) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 837761893560385576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 14966423564) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 108861583835156) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3326251) (lf 115461069619256) (lf 872488965)) (node (lf 1368103) (lf 1080983770423492698) (lf 1368103) (lf 1368103)) (node (lf 126457663250626) (lf 1080958476085805100) (lf 126457663250626) (lf 126457663250626)) (node (lf 9224444023324234301610) (lf 14967079004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997285959254020) (lf 3391835) (lf 8560136028093227171896) (lf 9887652997285959254020)) (node (lf 59927477723149) (lf 7084369458605781860368) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465414) (lf 113256140750900) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153054011597586640) (lf 1098999268176199772) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7748434236364146507923) (lf 13086654499) (lf 8707854103567829532742) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 1080949679992504348) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248672278) (lf 1135020364117311566) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 8117513223126915891208) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186389) (lf 878307492130979886) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311925) (lf 837761895439482920) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258181) (lf 12819005460) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 8707691946493453205524) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 114362363281476) (lf 2617319431)) (node (lf 127005875364007) (lf 7600761199080276983824) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477224662940811272) (lf 95665565106222) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16175177957) (lf 990896933328093234) (lf 16175177957) (lf 16175177957))) (node (node (lf 6346382602072256233604) (lf 3260771) (lf 9003002001051137835064) (lf 6346382602072256233604)) (node (lf 11142328850567594852366) (lf 927820694518611984) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 7084387493895012302902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 7305577260705321746440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175955) (lf 107212048367632) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023605) (lf 864776898415689756) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 138546787582048) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 108861046964236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414155484147122316) (lf 13087014964) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472877) (lf 1134999473396301864) (lf 139101174472877) (lf 139101174472877)) (node (lf 7986798631) (lf 1044916484390510612) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 107763280150566) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2751602697) (lf 3506497) (lf 127556905664586) (lf 2751602697)) (node (lf 12416524455) (lf 8855193839290336739344) (lf 12416524455) (lf 12416524455)) (node (lf 15772246155) (lf 864786794020339758) (lf 15772246155) (lf 15772246155)) (node (lf 7449927727) (lf 936856481008582724) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 8707773033276978577468) (lf 7600842263877932630150)) (node (lf 92487031319405306755432466) (lf 756690502795198492) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131955422773392) (lf 8855301948771138011194) (lf 131955422773392) (lf 131955422773392)) (node (lf 138554908754148) (lf 107761266884616) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1319049) (lf 107212853477404) (lf 1319049) (lf 1319049)) (node (lf 94902964506261946789871642) (lf 7084324435803647606824) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353181) (lf 882780300131205128) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 8560136003903971360780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564827) (lf 1135014320695902262) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 8855220876281263800364) (lf 1564855) (lf 1564855)) (node (lf 7584161893) (lf 12819185706) (lf 7584161893) (lf 7584161893)) (node (lf 3408145) (lf 108863060230186) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 111062620389426) (lf 1106053)) (node (lf 12953329809) (lf 113262784593998) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 837764095133827116) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 13289119814) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3457359) (lf 7231970451485188653106) (lf 11476787339)) (node (lf 129205167038635) (lf 8855220860888101011472) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832672909) (lf 981886979388424244) (lf 14832672909) (lf 14832672909)) (node (lf 132507192107241) (lf 936859779543466058) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 3416479) (lf 8560199085085080240196) (lf 1204243)) (node (lf 11363716799950966136882) (lf 783712100559470620) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1810629) (lf 9298140903429819285568) (lf 1810629) (lf 1810629)) (node (lf 13872528070710259417144) (lf 7305793433487435923464) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 33537051025421) (lf 878304193461829676) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026805) (lf 981877083783725096) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 846753702135431180) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 120956211920916) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 134152767569976) (lf 4630618117)) (node (lf 56628540203047) (lf 13087211616) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 9298140892434703007788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930605) (lf 15571083368) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049483) (lf 3277149) (lf 8560172056890246201400) (lf 95118293049483)) (node (lf 11611234445) (lf 819734305072136208) (lf 11611234445) (lf 11611234445)) (node (lf 114912858300615) (lf 8053768244) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986896979) (lf 1099008066416705644) (lf 7986896979) (lf 7986896979))) (node (node (lf 1243008891726479364) (lf 878294295977984016) (lf 8560226109981379395658) (lf 1243008891726479364)) (node (lf 7010591510958326464662) (lf 819740900531290140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072694859) (lf 1135026961187029078) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 81373255860236) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 95663954616366) (lf 121508719730843) (lf 121508719730843)) (node (lf 33538661785629) (lf 7600923341861002149928) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906709733) (lf 891794096455729172) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 7305793440084505690132) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 129755526299716) (lf 10134560903)) (node (lf 1035927981128999046) (lf 702640714760290320) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1663051) (lf 8855256906177794457646) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 1004411580903374904) (lf 16175177901) (lf 16175177901))) (node (node (lf 3154255887) (lf 3260777) (lf 7674728343549600366652) (lf 3154255887)) (node (lf 131403384971407) (lf 79171280355344) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465169) (lf 864791192066850870) (lf 5436465169) (lf 5436465169)) (node (lf 68727329415221) (lf 91268592222216) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237139) (lf 774704900767768604) (lf 1237139) (lf 1237139)) (node (lf 11511308769138242404392) (lf 8855419025868775440412) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725987057693) (lf 1004379691844468744) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 120955675049996) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 221207) (lf 8053489699) (lf 221207) (lf 221207)) (node (lf 1135012671898730668) (lf 9298140890235679752232) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15638257863) (lf 12819152934) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 127554489745446) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11342520455) (lf 3195205) (lf 120960238452816) (lf 11342520455)) (node (lf 128105521160359) (lf 774698304234946576) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832771275) (lf 1080959575597514798) (lf 14832771275) (lf 14832771275)) (node (lf 16175194319) (lf 1004423676336767044) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389073414974177288) (lf 3195253) (lf 8707800054874742849596) (lf 10035389073414974177288)) (node (lf 133603213598867) (lf 8043537106642709839900) (lf 133603213598867) (lf 133603213598867)) (node (lf 12470404365078690807826) (lf 8855419042361449857082) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 115457848393736) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 8855211866882985787432) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778327) (lf 1004417075240370184) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 9002893890470824935436) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 981891933633462330) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268288241696) (lf 837764092583641132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584161833) (lf 882810541734133802) (lf 7584161833) (lf 7584161833)) (node (lf 3522833) (lf 120957688315946) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 127555295051826) (lf 1138823)) (node (lf 11611218053) (lf 113262784872526) (lf 11611218053) (lf 11611218053)) (node (lf 1459221259480481796) (lf 864785692898099244) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 14966931530) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3277139) (lf 8117459203021131530290) (lf 13624500363)) (node (lf 1053944579064430763) (lf 837748699420852240) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 990906280788394124) (lf 1135009369000722484) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 132507057856721) (lf 1062960569982378058) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 3539325) (lf 8707854102468317904964) (lf 10134659219)) (node (lf 65424767508519) (lf 783712105122873372) (lf 65424767508519) (lf 65424767508519)) (node (lf 1613973) (lf 1080969471739166784) (lf 1613973) (lf 1613973)) (node (lf 8389615707) (lf 8707745983091911983112) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 981891932693938220) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504365) (lf 1134999473396023336) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990887) (lf 909804096918732812) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 6936777493816350752788) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1122437) (lf 3162419) (lf 114361826410556) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 138551552344184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094343) (lf 1080958476622889004) (lf 7047094343) (lf 7047094343)) (node (lf 13429788191944845590572) (lf 16375513151) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731940485) (lf 3408225) (lf 9002902921859335503928) (lf 9731940485)) (node (lf 130303739125901) (lf 9297996761853464100880) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858267791) (lf 119854821228596) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 6936606350433440595976) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243022086335799300) (lf 878301992559493136) (lf 9003074085033454960744) (lf 1243022086335799300)) (node (lf 1515577) (lf 8855274910680699322396) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 1080983764853325914) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889492573) (lf 91268860657676) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682637) (lf 107214597963828) (lf 121506840682637) (lf 121506840682637)) (node (lf 95509714816837451367415836) (lf 8855301938875533361192) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16443613413) (lf 936830092729516052) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 8117504222524730900500) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 115462009143366) (lf 13355835527)) (node (lf 57728185999399) (lf 756683905725431824) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175256455500754599946) (lf 837765194645454894) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9298240007368016167084) (lf 1004410481660166204) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956871) (lf 3260781) (lf 9002893916859104002108) (lf 9731956871)) (node (lf 1071961176664260750) (lf 1080943082923098128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7584096337) (lf 100063611977782) (lf 7584096337) (lf 7584096337)) (node (lf 13724936103172250681444) (lf 93467615510536) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 85766403686428) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 1134992876326617116) (lf 12416639145) (lf 12416639145)) (node (lf 1810651) (lf 1004396184519131144) (lf 1810651) (lf 1810651)) (node (lf 141304224653501) (lf 6936804511016068513804) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86441664369572614215221262) (lf 138551552344116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135012671898615964) (lf 1080956277599633448) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16577781959) (lf 1004417077253636134) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 7231970444888118886438) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11342585993) (lf 3342661) (lf 120960372670546) (lf 11342585993)) (node (lf 15637749897) (lf 7600833256674315042832) (lf 15637749897) (lf 15637749897)) (node (lf 15906463941) (lf 9298239972726016966702) (lf 15906463941) (lf 15906463941)) (node (lf 16040911055) (lf 1098986074036666436) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724190736521) (lf 3252619) (lf 8707809062073997606972) (lf 79724190736521)) (node (lf 133053390676114) (lf 9297915703657241051164) (lf 133053390676114) (lf 133053390676114)) (node (lf 14698569875) (lf 9298239979323086733370) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 134149546344456) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 107213658423336) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 6862972514117985091624) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695248) (lf 1062924286098661384) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007735) (lf 8707908114877520871436) (lf 1007735) (lf 1007735))) (node (node (lf 1318945) (lf 1135014320964337722) (lf 1318945) (lf 1318945)) (node (lf 141300197728441) (lf 981879282806980652) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789388457) (lf 945860936517435434) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277077) (lf 7305739408983605051434) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 8560172049193664806954) (lf 90117)) (node (lf 6509830161) (lf 105559559266368) (lf 6509830161) (lf 6509830161)) (node (lf 1153027620231119008) (lf 6863008545114027376684) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131957033582760) (lf 12819300408) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 2885787659) (lf 3162443) (lf 129757136912476) (lf 2885787659)) (node (lf 58827831894059) (lf 774698308798349328) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832771269) (lf 981884780365135924) (lf 14832771269) (lf 14832771269)) (node (lf 62129856946281) (lf 1004418178912763974) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114909770817673) (lf 3473785) (lf 9003056046445689634876) (lf 114909770817673)) (node (lf 33538661834773) (lf 7084324429206577840156) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728709) (lf 9298086860234290741312) (lf 1728709) (lf 1728709)) (node (lf 66528440295481) (lf 7231970428395444469768) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627475) (lf 92367030345768) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109979) (lf 783718702192640040) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 765688908842614796) (lf 876645) (lf 876645)) (node (lf 909407) (lf 101165002326036) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3195179) (lf 108863999754296) (lf 1597587)) (node (lf 125355869667460) (lf 13087211606) (lf 125355869667460) (lf 125355869667460)) (node (lf 6912860231) (lf 927836089292013612) (lf 6912860231) (lf 6912860231)) (node (lf 16846250187) (lf 14966997074) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957921293) (lf 3473751) (lf 7453331383668640809016) (lf 24740957921293)) (node (lf 33538124898317) (lf 1080943082922737680) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 1080969471201902644) (lf 1695823) (lf 1695823)) (node (lf 1085498367919587536) (lf 1004423677276291154) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013756563) (lf 3506559) (lf 8560226107782356140102) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 85767678754844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443285653) (lf 9298140911126400680014) (lf 16443285653) (lf 16443285653)) (node (lf 16980599019) (lf 8707754990291166740488) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 107214061076526) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 9297978760649094119464) (lf 68723570860061) (lf 68723570860061)) (node (lf 1089999768121016514) (lf 1044912086343999500) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1827007) (lf 7674674278363839266836) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1220741) (lf 3391797) (lf 134153036005436) (lf 1220741)) (node (lf 100616656707719) (lf 6715317483540607893520) (lf 100616656707719) (lf 100616656707719)) (node (lf 7046995977) (lf 864786790262145070) (lf 7046995977) (lf 7046995977)) (node (lf 16980484331) (lf 882810542271004722) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246853) (lf 3539297) (lf 8707809059874974351416) (lf 10537246853)) (node (lf 1433647) (lf 864770301345923088) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 131949449314356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 81372987424776) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286293) (lf 981891930814890000) (lf 1286293) (lf 1286293)) (node (lf 66524816023607) (lf 8043645193033766928412) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 1135026961187274842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 101164465455116) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117288054694580748428) (lf 113262784528436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021037) (lf 9298086847040151207976) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 990873288258060308) (lf 1892455) (lf 1892455)) (node (lf 141304157569216) (lf 97867675353126) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1122313) (lf 3408193) (lf 114362765934666) (lf 1122313)) (node (lf 1333122667058085896) (lf 756683908007133200) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 15772278987) (lf 8043645202929371578414) (lf 15772278987) (lf 15772278987)) (node (lf 7584210991) (lf 1004411581708681284) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3408241) (lf 9002902924058358759484) (lf 11745222791)) (node (lf 32439150206995) (lf 1134986279257047056) (lf 32439150206995) (lf 32439150206995)) (node (lf 14027448465) (lf 864793388808405050) (lf 14027448465) (lf 14027448465)) (node (lf 13724936103172250566708) (lf 97865662087176) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12416360585) (lf 927848736091652124) (lf 12416360585) (lf 12416360585)) (node (lf 33539064422427) (lf 774711498374479912) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 1004403881100640264) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104127525053) (lf 8707691942095406694412) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826977) (lf 107214598307894) (lf 1826977) (lf 1826977)) (node (lf 516143) (lf 6862972516317008347180) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 1062940778773078054) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293453) (lf 101166478721066) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 103366038880306) (lf 155659)) (node (lf 12953329821) (lf 105561169879104) (lf 12953329821) (lf 12953329821)) (node (lf 614467) (lf 819749698234925100) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 13154902084) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403029131) (lf 3359055) (lf 134156257230956) (lf 10403029131)) (node (lf 96218878664843) (lf 7084333429808762830864) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832771213) (lf 1135007169977434164) (lf 14832771213) (lf 14832771213)) (node (lf 13577380161132323242064) (lf 1062958370959122502) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 936836693155233932) (lf 3219847) (lf 8560181070686570725444) (lf 936836693155233932)) (node (lf 64325524332597) (lf 8855211860285916020764) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443400389) (lf 1135012667535835200) (lf 16443400389) (lf 16443400389)) (node (lf 113643749955258445950943288) (lf 8560136001704948105224) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698373275) (lf 94562496708652) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 864783491727261736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 801717705861644300) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 111060607123476) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 120958627840056) (lf 1409359877)) (node (lf 30239724216359) (lf 119859854639194) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263053914246) (lf 1135001672419557420) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941613) (lf 15570108479) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997286160605188) (lf 3490139) (lf 8707709980683172020280) (lf 9887652997286160605188)) (node (lf 1351112876580225036) (lf 819734302790434832) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 100948774286038799349235726) (lf 113257751363636) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 1062977062656868447) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 107214597963811) (lf 8707908146763358076998) (lf 1220629)) (node (lf 101717107859607) (lf 85769960456220) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248573974) (lf 1080977168320561230) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 8560280116893024223240) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230805) (lf 107214061355054) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221912093) (lf 837761896110571560) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852630117) (lf 9932890132) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 7674692292762348781588) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764803079) (lf 3473719) (lf 115461874925636) (lf 4764803079)) (node (lf 819750800968704134) (lf 8043483056850111528976) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12101532530699875680264) (lf 1135002771930906670) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 132507057823917) (lf 1044940128856637490) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 3309923) (lf 9003056044246666379320) (lf 1171471)) (node (lf 11142328850567594819598) (lf 8855364976076177129488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1712209) (lf 837769594302578742) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 8117233999950018412552) (lf 2007157) (lf 2007157))) (node (node (lf 5838659603) (lf 1134986279256612880) (lf 5838659603) (lf 5838659603)) (node (lf 66524279119913) (lf 9298023790048298139676) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057755) (lf 1135039055815180400) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 111060070252556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615890572) (lf 131948911951907) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 981877084186689576) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 1062930883168428052) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 108862791794726) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740061023700435124228) (lf 3522881) (lf 129755928952906) (lf 9740061023700435124228)) (node (lf 11342766217) (lf 756683910288834576) (lf 11342766217) (lf 11342766217)) (node (lf 129207314768011) (lf 9298023799943902789678) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 1004417079266902084) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3506545) (lf 7748569363040101335100) (lf 18143082815497)) (node (lf 102816619585683) (lf 6715371533333206204444) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 864793391090106426) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 108860778528776) (lf 2023543) (lf 2023543))) (node (node (lf 1515681) (lf 1080971123422527516) (lf 1515681) (lf 1515681)) (node (lf 94905178124558541550665770) (lf 7600833269868454576168) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353181) (lf 1004410478170505224) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 8707709956493916209164) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1826971) (lf 878307492936286266) (lf 1826971) (lf 1826971)) (node (lf 1564847) (lf 783720901215895596) (lf 1564847) (lf 1564847)) (node (lf 62129454227497) (lf 11409285162) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440913) (lf 111062083518506) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 114361155321906) (lf 1138821)) (node (lf 319523) (lf 981897981551394894) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 8855274919476792344620) (lf 1663171) (lf 1663171)) (node (lf 8255266891) (lf 14966898758) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624270987) (lf 3490127) (lf 8560136024794692288562) (lf 13624270987)) (node (lf 102816082649227) (lf 783705508053106704) (lf 102816082649227) (lf 102816082649227)) (node (lf 15906414733) (lf 102261024309300) (lf 15906414733) (lf 15906414733)) (node (lf 132507192107217) (lf 945866978798223434) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3422724115) (lf 3441021) (lf 8560226106682844512324) (lf 3422724115)) (node (lf 1499191) (lf 7084333436405832597532) (lf 1499191) (lf 1499191)) (node (lf 2007261) (lf 1080969471202164800) (lf 2007261) (lf 2007261)) (node (lf 13872528070710125199416) (lf 7674728314962298044424) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 18143888187405) (lf 878307491996762156) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026797) (lf 92365419610152) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 882810539720867852) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 127553281785876) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 107764756545596) (lf 4630683653)) (node (lf 56628540137479) (lf 138551552344160) (lf 56628540137479) (lf 56628540137479)) (node (lf 5436399685) (lf 1080958476085887020) (lf 5436399685) (lf 5436399685)) (node (lf 13429788193594314408036) (lf 15839256684) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3293533) (lf 8707746009480191049784) (lf 10537246859)) (node (lf 15906218155) (lf 9297978747454954586128) (lf 15906218155) (lf 15906218155)) (node (lf 131405666967755) (lf 138546787303476) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986896947) (lf 6124949611188743929864) (lf 7986896947) (lf 7986896947))) (node (node (lf 1243022086335799314) (lf 878296495001272336) (lf 9003056054142271029322) (lf 1243022086335799314)) (node (lf 9076653869361651925142) (lf 819740902141902876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 131948912312406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 6789068428839538032652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88521223348365) (lf 107214061436974) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810925) (lf 864783493203755048) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443580645) (lf 1004411578487455764) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 8560172037099036901396) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 134153572876356) (lf 11208302727)) (node (lf 1035927981531652230) (lf 9297861653864642740240) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979639883) (lf 819750797746552878) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 990893079467360312) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301739535) (lf 3178861) (lf 8117450201319434911804) (lf 5301739535)) (node (lf 131403384938639) (lf 981863890047156240) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 9298023804341949300790) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867109) (lf 6936723444023752441864) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237127) (lf 774704902311346204) (lf 1237127) (lf 1237127)) (node (lf 11511308769138242388008) (lf 981870488727535644) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1567320846489067610) (lf 666607518017028104) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067049149) (lf 127552744914956) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221199) (lf 8053612596) (lf 221199) (lf 221199)) (node (lf 1135012671898730652) (lf 1080956277062631464) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257831) (lf 14966636582) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 129753513033766) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9731907717) (lf 3227973) (lf 127557308317776) (lf 9731907717)) (node (lf 128104447402121) (lf 6715389541134645952528) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906513099) (lf 95665565466670) (lf 15906513099) (lf 15906513099)) (node (lf 16175194287) (lf 1044942872669577284) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389081661512728588) (lf 3228021) (lf 9002947960054632546364) (lf 10035389081661512728588)) (node (lf 102266796662930) (lf 756690505747988508) (lf 102266796662930) (lf 102266796662930)) (node (lf 12470512451469747699730) (lf 981886981401952314) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 120955406614536) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378259) (lf 878296496611885096) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648939) (lf 774711502937882664) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 1004418174752014344) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 8560181039900245147660) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 107214866743354) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705601568) (lf 864785690750517292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8121032745) (lf 1004410480452206634) (lf 8121032745) (lf 8121032745)) (node (lf 3178773) (lf 127554758180906) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 129754318340146) (lf 1204359)) (node (lf 15369347241) (lf 1135020368882270286) (lf 15369347241) (lf 15369347241)) (node (lf 1876165) (lf 8855301941074556616748) (lf 1876165) (lf 1876165)) (node (lf 15906726091) (lf 13960208464) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3293523) (lf 8117477217419641045042) (lf 7453250302387237781643)) (node (lf 1053937981860438154) (lf 864770297587728400) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1062963874826322060) (lf 927847081589604404) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 141303419347153) (lf 1099000918181838922) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403094675) (lf 3359103) (lf 8707908145663846449220) (lf 10403094675)) (node (lf 65424767508503) (lf 819740897712701468) (lf 65424767508503) (lf 65424767508503)) (node (lf 2007189) (lf 9298239982621621616704) (lf 2007189) (lf 2007189)) (node (lf 8389615675) (lf 7453376393276635529224) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 107213927219244) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504349) (lf 7084369471799921393704) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 936825694683004940) (lf 1892547) (lf 1892547)) (node (lf 2023647) (lf 8560090972305744085012) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221568645) (lf 3195187) (lf 115461338054716) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 6198808649475800924176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436399625) (lf 9298239971626505338924) (lf 5436399625) (lf 5436399625)) (node (lf 13429788193594314358828) (lf 16376127604) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95118293082253) (lf 3440993) (lf 7748569360841078079544) (lf 95118293082253)) (node (lf 12684992653) (lf 7600923328666862616592) (lf 12684992653) (lf 12684992653)) (node (lf 131405666967695) (lf 1135026961187029044) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662547) (lf 7231754255613330292744) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312403) (lf 878304191582781456) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 837755300651417628) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 119854821277786) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 6789149493632830849036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386137229) (lf 107214866432052) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187757) (lf 864783495485456424) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676933) (lf 1004417076045676564) (lf 15906676933) (lf 15906676933)) (node (lf 8657838145) (lf 8560226080294565445652) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 120959567364166) (lf 11208417415)) (node (lf 57727112241161) (lf 6715371526736136437776) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328513094792527882) (lf 8855274920576303972398) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 1004411581171810364) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3309933) (lf 7453376421863937851452) (lf 11745239183)) (node (lf 1071961176664227982) (lf 79172891050000) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223377) (lf 1135007169977778230) (lf 6510223377) (lf 6510223377)) (node (lf 112434676557187077582389300) (lf 6789167505832317108232) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237141) (lf 107212853116956) (lf 1237141) (lf 1237141)) (node (lf 12953526441) (lf 1080949680529866780) (lf 12953526441) (lf 12953526441)) (node (lf 16980353243) (lf 9127321608) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 7453313345080875483148) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319067) (lf 878304194132918326) (lf 1319067) (lf 1319067)) (node (lf 1564735) (lf 9298239969427482083368) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 1004418176765280294) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 8117414160427787976742) (lf 3178765) (lf 3178765)))) (node (node (node (lf 756683911430455428) (lf 3162439) (lf 127557442535506) (lf 756683911430455428)) (node (lf 128105521160329) (lf 774698306516647952) (lf 128105521160329) (lf 128105521160329)) (node (lf 13624713357) (lf 1135002771931463726) (lf 13624713357) (lf 13624713357)) (node (lf 16040911023) (lf 1099000917779185732) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059469) (lf 3375481) (lf 8560280145480326545468) (lf 114908697059469)) (node (lf 1089973376620322962) (lf 6420241642551826022428) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16309182611) (lf 1135009369001230394) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 6936804508817045258248) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 878307491728326696) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 7084333443002902364200) (lf 138001394393259) (lf 138001394393259)) (node (lf 12986944728738600452128) (lf 1062972116733624328) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1007727) (lf 91269397528596) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 927848738507571264) (lf 2214830097) (lf 2214830097)) (node (lf 869299194305118368) (lf 94564442865708) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131957033582820) (lf 1044928579018416170) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293461) (lf 7453313361573549899818) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 8560181056392919564330) (lf 155653)) (node (lf 6510092321) (lf 107215269396544) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 7084369473998944649260) (lf 1597507) (lf 1597507)) (node (lf 131957033566376) (lf 14966784056) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 5033271307) (lf 3244363) (lf 134155183489116) (lf 5033271307)) (node (lf 90068884478223274941366282) (lf 9297933711458680799248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513093) (lf 100062001020980) (lf 15906513093) (lf 15906513093)) (node (lf 62129722695761) (lf 990900776048754758) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720655664502898824) (lf 3506553) (lf 7453376426261984362564) (lf 720655664502898824)) (node (lf 64325524299827) (lf 774704903586414620) (lf 64325524299827) (lf 64325524299827)) (node (lf 2007251) (lf 105559559422016) (lf 2007251) (lf 2007251)) (node (lf 70926621122617) (lf 7305757404690416893960) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14698111123) (lf 107213658980392) (lf 14698111123) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 9297942731852075089960) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 12818939916) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 103364025614356) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 873778601320824964) (lf 3244331) (lf 111063023042616) (lf 873778601320824964)) (node (lf 15302197380) (lf 138551552344150) (lf 15302197380) (lf 15302197380)) (node (lf 98531217821735768159698950) (lf 9298086849239174463532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 14765514844) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 7674692312553558081592) (lf 9887652990688889487364)) (node (lf 59927477723179) (lf 79172890689552) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139655) (lf 105561169854516) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837136) (lf 1099000918718709842) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161240211) (lf 3539327) (lf 9002947965552190685254) (lf 14161240211)) (node (lf 101717107957927) (lf 981870486713958428) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269451923604) (lf 1080977167783559246) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980599003) (lf 8117477194329896861704) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 878301994572759086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977645) (lf 7084387486198430908456) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315726437) (lf 1062926485121916940) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 8117396136133673811988) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1613957) (lf 3424565) (lf 108864805060676) (lf 1613957)) (node (lf 127005875314855) (lf 6862891436130552741904) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094281) (lf 95663954493486) (lf 7047094281) (lf 7047094281)) (node (lf 15906726061) (lf 1004411580500721714) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988677) (lf 3162467) (lf 8560280143281303289912) (lf 11610988677)) (node (lf 25841409253391) (lf 9298023783451228373008) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 1135039055815114804) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 6936642379230459625480) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220741) (lf 107212048171024) (lf 1220741) (lf 1220741)) (node (lf 66524279136297) (lf 864776896805077020) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 131949449314400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 103363488743436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939732) (lf 13086933044) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 1080956277062549544) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 1004423673115541524) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 101166210285606) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1140924423) (lf 3440961) (lf 115462277578826) (lf 1140924423)) (node (lf 10920940896786378440712) (lf 8043537100045640073232) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13893197963) (lf 864786792409727022) (lf 13893197963) (lf 13893197963)) (node (lf 7449960527) (lf 909834883244310596) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706439) (lf 3441009) (lf 8117477222917199183932) (lf 13892706439)) (node (lf 63225878470707) (lf 6346436651858344083484) (lf 63225878470707) (lf 63225878470707)) (node (lf 132505178595473) (lf 8043645209526441345082) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549875) (lf 101164197019656) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220745) (lf 107212853395484) (lf 1220745) (lf 1220745)) (node (lf 67624059232299) (lf 6715389554328785485864) (lf 67624059232299) (lf 67624059232299)) (node (lf 2072797) (lf 860290892048072712) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 7674692288364302270476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269911) (lf 1080971125167358006) (lf 1269911) (lf 1269911)) (node (lf 1581247) (lf 7084333445201925619756) (lf 1581247) (lf 1581247)) (node (lf 7584161895) (lf 1062972118746890278) (lf 7584161895) (lf 7584161895)) (node (lf 3326221) (lf 103365502009386) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3473695) (lf 107764085456946) (lf 286739)) (node (lf 1319057) (lf 107215269593152) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 9297978762848117375020) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 13154115652) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3408207) (lf 6936804531906789441586) (lf 11476770955)) (node (lf 129204361732267) (lf 8043564121643404345360) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906513037) (lf 864793387331960884) (lf 15906513037) (lf 15906513037)) (node (lf 13577380161132323209296) (lf 1062972120894373958) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 936836693155233928) (lf 3375485) (lf 8707755023276515573828) (lf 936836693155233928)) (node (lf 64325255864341) (lf 774704905868115996) (lf 64325255864341) (lf 64325255864341)) (node (lf 14161584277) (lf 981890278326222912) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710259515448) (lf 8707709954294892953608) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8043618171440365453450) (lf 107213926858796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 927833887449972776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1004400582834143244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105567) (lf 114359142055956) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 127555697705016) (lf 4630585349)) (node (lf 56628003282983) (lf 1135026965952036954) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035941177349128326) (lf 981879283209945132) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930667) (lf 15570821224) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321394720907) (lf 3178845) (lf 9002857885863061717048) (lf 86321394720907)) (node (lf 1351139265865949196) (lf 819734303461523472) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 100949364644900102929465358) (lf 1135020364117164084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 1099005865245966440) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465171) (lf 13087211555) (lf 9003056051943247773766) (lf 29139004465171)) (node (lf 135802102669479) (lf 1134992876326256668) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 9298239990318203011150) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 9003001974662858768392) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186381) (lf 981891932828155950) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311917) (lf 8855274917277769089064) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693637) (lf 14966489108) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 8560136008302017871892) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 120959433146436) (lf 4765048839)) (node (lf 1035927981531660455) (lf 702640713149677584) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1477237857751449608) (lf 7084369475098456277038) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16980517101) (lf 1099000916571226162) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973579) (lf 3342691) (lf 9003074058645175894072) (lf 1140973579)) (node (lf 96218744414351) (lf 927820696129224720) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223439) (lf 864791190456238134) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867123) (lf 8559955857719852957704) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 1135014318145765392) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 927827291588378652) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555816989) (lf 1564767) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 114358605185036) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 131948912074804) (lf 270359) (lf 270359)) (node (lf 139100905906333) (lf 8855419032465845207080) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040927463) (lf 1062972117538930708) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 114360350015526) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907719) (lf 3547567) (lf 134153975529546) (lf 9731907719)) (node (lf 15637749927) (lf 9297915697060171284496) (lf 15637749927) (lf 15637749927)) (node (lf 8634058124478159274122) (lf 95663954772014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1004418178778546244) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361882121) (lf 3539313) (lf 8117504244514963456060) (lf 44531361882121)) (node (lf 133603213631667) (lf 6862945485923151052828) (lf 133603213631667) (lf 133603213631667)) (node (lf 63228026216531) (lf 9298023806540972556346) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 111059801817096) (lf 8121147507) (lf 8121147507))) (node (node (lf 1515657) (lf 85769960316956) (lf 1515657) (lf 1515657)) (node (lf 94905178124558541550665754) (lf 774711500656181288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1004411577682149384) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 7305793435686459179020) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237135) (lf 927848738104918074) (lf 1237135) (lf 1237135)) (node (lf 1581121) (lf 9297942734051098345516) (lf 1581121) (lf 1581121)) (node (lf 8121098345) (lf 14966669354) (lf 8121098345) (lf 8121098345)) (node (lf 3457297) (lf 114360618450986) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 115460666966066) (lf 1204357)) (node (lf 352291) (lf 113262784675918) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 9297996777246626889772) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 13557555274) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3162451) (lf 9002857882564526833714) (lf 11476885643)) (node (lf 129205167055019) (lf 9297942718657935556624) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906611341) (lf 1080966172666970164) (lf 15906611341) (lf 15906611341)) (node (lf 132507192074449) (lf 1004418179181199434) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570207763) (lf 3473789) (lf 9002947964452679057476) (lf 5570207763)) (node (lf 31339772796967) (lf 783712103512260636) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810581) (lf 105561170116672) (lf 1810581) (lf 1810581)) (node (lf 2056315) (lf 8117450172732132589576) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477261) (lf 927848737165393964) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026781) (lf 1080956277062271016) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 882782499154460684) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 129752305074196) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 108864268189756) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 131954482544752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047012421) (lf 94566053838892) (lf 7047012421) (lf 7047012421)) (node (lf 13429734148749317144620) (lf 15838576735) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11610988683) (lf 3318163) (lf 9002893914660080746552) (lf 11610988683)) (node (lf 103915460059277) (lf 7084387473004291375120) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 119853210615860) (lf 114912858300559) (lf 114912858300559)) (node (lf 7718199347) (lf 76974940848136) (lf 7718199347) (lf 7718199347))) (node (node (lf 1243022085866012676) (lf 79169333919760) (lf 8560235120479169036368) (lf 1243022085866012676)) (node (lf 9076653869361651826838) (lf 7084387479601361141788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 8053850198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 7674512144379207122956) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638229) (lf 107214061633582) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810909) (lf 8043645199630836695080) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241477) (lf 909808494965243924) (lf 15638241477) (lf 15638241477)) (node (lf 8658034753) (lf 8560181044298291658772) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 111063962566726) (lf 13355786375)) (node (lf 1384489) (lf 6346436645261274316816) (lf 1384489) (lf 1384489)) (node (lf 50033081278475) (lf 9297978763947629002798) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906676909) (lf 1062950674377728056) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301985295) (lf 3195245) (lf 8560172059089269456956) (lf 5301985295)) (node (lf 855780147877691534) (lf 981863891657768976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412305) (lf 927841585239539766) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867061) (lf 8117315064743311228936) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1499287) (lf 878296495806578716) (lf 1499287) (lf 1499287)) (node (lf 106115288719529) (lf 1080949679992864796) (lf 106115288719529) (lf 106115288719529)) (node (lf 1567305453124927516) (lf 1004384089891045384) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141304224719085) (lf 129751768203276) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778267) (lf 13087211572) (lf 778267) (lf 778267)) (node (lf 9298023808194401632412) (lf 92367030583336) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16040911047) (lf 1004410480183771174) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 134151559610406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454789) (lf 3260741) (lf 129756331606096) (lf 92918464454789)) (node (lf 12416524425) (lf 6862963493724590800912) (lf 12416524425) (lf 12416524425)) (node (lf 14027415693) (lf 1135002771931267118) (lf 14027415693) (lf 14027415693)) (node (lf 16040943823) (lf 1062957277017636932) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512728584) (lf 3277173) (lf 8117513251714218213436) (lf 10035389081661512728584)) (node (lf 133053390700723) (lf 8855193845887406506012) (lf 133053390700723) (lf 133053390700723)) (node (lf 12470512453668770955282) (lf 1135009369001033786) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896951) (lf 127552476479496) (lf 7986896951) (lf 7986896951))) (node (node (lf 3959660571) (lf 783718697226534947) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 9297933724652820332584) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 990866691188293640) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 8560199054298754662412) (lf 1056879) (lf 1056879))) (node (node (lf 1826959) (lf 1080971125435793466) (lf 1826959) (lf 1826959)) (node (lf 11806492703664705568800) (lf 927836086473228332) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108807751488355205487820840) (lf 1004411579963850794) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195157) (lf 129753781469226) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 134152364916786) (lf 1597575)) (node (lf 15369314437) (lf 119859854393430) (lf 15369314437) (lf 15369314437)) (node (lf 1613957) (lf 864785694508711980) (lf 1613957) (lf 1613957)) (node (lf 15906726059) (lf 13959422032) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3342675) (lf 8560226096787239862322) (lf 1155085)) (node (lf 1053944578930204810) (lf 79170608988176) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1062970472298791052) (lf 105558888153140) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 141303419314385) (lf 945870277333106768) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013707411) (lf 3383707) (lf 9003056050843736145988) (lf 12013707411)) (node (lf 65424633258023) (lf 837755296490618908) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443482309) (lf 1135012667536113728) (lf 16443482309) (lf 16443482309)) (node (lf 8255332411) (lf 7674737322161552801800) (lf 8255332411) (lf 8255332411))) (node (node (lf 51131384569869) (lf 1080971124496269356) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860085) (lf 819747497601056808) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 945832893937762316) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 6936804515414115024916) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 120958896275516) (lf 10000375941)) (node (lf 100617059377319) (lf 6346382602065745772560) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047012361) (lf 1135001672419835948) (lf 7047012361) (lf 7047012361)) (node (lf 139104396091627) (lf 16375513183) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537279629) (lf 3473761) (lf 8707800052675719594040) (lf 10537279629)) (node (lf 15906349229) (lf 8043645186436697161744) (lf 15906349229) (lf 15906349229)) (node (lf 113813078204559) (lf 131948912312372) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 7305541231908302716936) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220755) (lf 878307490117713936) (lf 1220755) (lf 1220755)) (node (lf 31339772813353) (lf 9297996768450533867548) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407790235) (lf 1135026961187078234) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 8560036924712169029644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572181645) (lf 105557411659811) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 9298023796645367906344) (lf 106115557187741) (lf 106115557187741)) (node (lf 1941733) (lf 945837291984273428) (lf 1941733) (lf 1941733)) (node (lf 17249050865) (lf 8707908119275567382548) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355901063) (lf 3326269) (lf 127556637229126) (lf 13355901063)) (node (lf 57728185999369) (lf 6862945479326081286160) (lf 57728185999369) (lf 57728185999369)) (node (lf 12175328519691862294538) (lf 837765196256067630) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211051) (lf 909830485197799484) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3342701) (lf 7674737350748855124028) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 1134986279256850448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 1080963974181027894) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250681396) (lf 7231889363602151653384) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1237129) (lf 878301993364799516) (lf 1237129) (lf 1237129)) (node (lf 105565532897448) (lf 9298239962830412316700) (lf 105565532897448) (lf 105565532897448)) (node (lf 14832853149) (lf 12818907144) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 7674674273965792755724) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319063) (lf 927848737836482614) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 1134999473396580392) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 990883183862710310) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 8560136018197622521894) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138699) (lf 3375433) (lf 129756465823826) (lf 1138699)) (node (lf 1044936279962468488) (lf 8043555114444149587984) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906611403) (lf 837769590141796404) (lf 15906611403) (lf 15906611403)) (node (lf 16040714415) (lf 1004413780866187334) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697059465) (lf 3408249) (lf 8707854098070271393852) (lf 114908697059465)) (node (lf 33538930286643) (lf 774704901304713244) (lf 33538930286643) (lf 33538930286643)) (node (lf 133605361344659) (lf 927847082797678656) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 7453313342881852227592) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 107213658701864) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393243) (lf 7600842277067709333544) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695200) (lf 1099000913752653832) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 8560036929110215540756) (lf 1007711) (lf 1007711))) (node (node (lf 4362346525) (lf 107215269314624) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151800) (lf 1080958476085526572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1080992019110461608) (lf 1062942977796333610) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326229) (lf 8707691958588081111082) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 8560199070791429079082) (lf 286725)) (node (lf 1319069) (lf 1080971125838446656) (lf 1319069) (lf 1319069)) (node (lf 565315) (lf 819749696624312364) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 12819333180) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3260747) (lf 129757942218856) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 783705503489703952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14027366541) (lf 1080963973643681844) (lf 14027366541) (lf 14027366541)) (node (lf 111225898279995991999184976) (lf 1004423676470984774) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 7674737355146901635140) (lf 7674566190327676371080)) (node (lf 64324987412501) (lf 8043555121041219354652) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728661) (lf 1080969471202082880) (lf 1728661) (lf 1728661)) (node (lf 66528306077753) (lf 7674692286165279014920) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 1135014319756378152) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 819747494782468136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 9396019212) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 107762072190996) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3309867) (lf 114361557975096) (lf 1089541)) (node (lf 15302230148) (lf 119859854442586) (lf 15302230148) (lf 15302230148)) (node (lf 127007486173319) (lf 94564443144236) (lf 127007486173319) (lf 127007486173319)) (node (lf 15772246187) (lf 14764728412) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997286160605194) (lf 3359067) (lf 8117414170323392626744) (lf 9887652997286160605194)) (node (lf 59926403964941) (lf 1134986279256490000) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556295) (lf 1135012667535654964) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731804368) (lf 1062970465587028060) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161436819) (lf 107213926793251) (lf 8560280150977884684358) (lf 14161436819)) (node (lf 101717107957911) (lf 85768349843484) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672326) (lf 113257751511118) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980598971) (lf 8560226073697495678984) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 878304193596047406) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221977629) (lf 7600896320263237877800) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 1098983321835044876) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 8560117993903508357140) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3359031) (lf 111063828348996) (lf 1105927)) (node (lf 100617059360903) (lf 7084252365015470014480) (lf 100617059360903) (lf 100617059360903)) (node (lf 1477237857751449668) (lf 1080959575597154350) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 139104396091621) (lf 1004418177570586674) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11611119757) (lf 3228003) (lf 8707854095871248138296) (lf 11611119757)) (node (lf 61026049810471) (lf 8043708236831480463376) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125265038) (lf 138546787582004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 7231790284410349322248) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 1080971122617221136) (lf 10537312389) (lf 10537312389)) (node (lf 35737953542185) (lf 8855301932278463594524) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956382669815962) (lf 1135039055815114848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 107761535320076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 119859854393396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557073053) (lf 92367030501416) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047274535) (lf 1044940126843371540) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 103365233573926) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1140924421) (lf 3473729) (lf 120959835799626) (lf 1140924421)) (node (lf 1333122668064743432) (lf 756683908678221840) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 14698504331) (lf 8855301942174068244526) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 1004413780731969604) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892968591) (lf 3457393) (lf 8560199080687033729084) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 6420223628153316507676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16174948497) (lf 864793389479493690) (lf 16174948497) (lf 16174948497)) (node (lf 16980549861) (lf 103363220307976) (lf 16980549861) (lf 16980549861))) (node (node (lf 1515669) (lf 981891931620196380) (lf 1515669) (lf 1515669)) (node (lf 67623924949035) (lf 6862963506918730334248) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810589) (lf 1004406080123928584) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131196) (lf 8117414146134136815628) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269903) (lf 107214598504502) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 783720899605282860) (lf 1564859) (lf 1564859)) (node (lf 62129454243881) (lf 1099000915765919782) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375377) (lf 107763548586026) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 108863597101106) (lf 77978150488493595035746308)) (node (lf 1581217) (lf 1135014321366990912) (lf 1581217) (lf 1581217)) (node (lf 1614019) (lf 7084387488397454164012) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 14966882372) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3440975) (lf 8560118010396182773810) (lf 13624254603)) (node (lf 102815948431499) (lf 783705506442493968) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906611397) (lf 927843783054671924) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132188991568) (lf 1099000917913403462) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 936836693155217544) (lf 3391869) (lf 9002902928456405270596) (lf 936836693155217544)) (node (lf 64325524299797) (lf 9297933718055750565916) (lf 64325524299797) (lf 64325524299797)) (node (lf 16443400341) (lf 981890279936835648) (lf 16443400341) (lf 16443400341)) (node (lf 13872496543863466164280) (lf 9002857859474782650376) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1286173) (lf 878301994438541356) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 92364748521512) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 860288693293219852) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 115458653700116) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 129754720993336) (lf 1409392645)) (node (lf 30239724199943) (lf 131954482479200) (lf 30239724199943) (lf 30239724199943)) (node (lf 126457193447558) (lf 8855419034664868462636) (lf 126457193447558) (lf 126457193447558)) (node (lf 68727060930661) (lf 15570108511) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940491) (lf 3244381) (lf 7674728341350577111096) (lf 9731940491)) (node (lf 12684992683) (lf 8855256889685120040976) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929432590) (lf 6443155508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 1099008064269221996) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182836931262867980292) (lf 878287698908119056) (lf 7748569370736682729546) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 7084369465202851627036) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 119853210615894) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 8707908112678497615880) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 95663954444323) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 837761897721184296) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 1004410478975811604) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 9002857866071852417044) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 127556503011396) (lf 9597689991)) (node (lf 1035923583082487942) (lf 8855139796094808195088) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1477237857751433224) (lf 819750796135940142) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 139104396091565) (lf 860290895269298232) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1140973575) (lf 3211625) (lf 7305793462074738245692) (lf 1140973575)) (node (lf 131403384971431) (lf 9298086833846011674640) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965263) (lf 8855301946572114755638) (lf 7583965263) (lf 7583965263)) (node (lf 66528306159669) (lf 6272640657369000624136) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10256777044238822162438) (lf 878294296783290396) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11511308765289750364200) (lf 8855364982673246896156) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725718605853) (lf 860264503768612872) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 115458116829196) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270351) (lf 131954482479156) (lf 270351) (lf 270351)) (node (lf 864795044787617948) (lf 981877085797302312) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16577798375) (lf 1099000914557960212) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 120957419880486) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454791) (lf 3178821) (lf 115462680232016) (lf 92918464454791)) (node (lf 101716168335497) (lf 6420241635954756255760) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027415749) (lf 9298140893534214635566) (lf 14027415749) (lf 14027415749)) (node (lf 16175194343) (lf 990899676537126980) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907356971112272592904) (lf 3178869) (lf 8560226102284798001212) (lf 82209907356971112272592904)) (node (lf 133602945163411) (lf 7084306414808068325404) (lf 133602945163411) (lf 133602945163411)) (node (lf 12470512453668972421186) (lf 102261024538682) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147495) (lf 114358336749576) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302433935496) (lf 107212853674012) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 94905178124558541550600218) (lf 774711501327269928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 1004413776705437704) (lf 778331) (lf 778331)) (node (lf 9445872510601273245884) (lf 8560172032700990390284) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564823) (lf 107214866661434) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601592) (lf 819749693805723692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642281) (lf 860290894329774122) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490065) (lf 115460130095146) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 120958225186866) (lf 1597573)) (node (lf 417827) (lf 1080977173353726030) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 864785692227010604) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 13556768842) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3227987) (lf 8560172053591711318066) (lf 13624369291)) (node (lf 837765199746654346) (lf 819734300642934800) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1062970472298791108) (lf 102262634922036) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 141303419347177) (lf 990902975072010314) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570453523) (lf 3506557) (lf 8560280149878373056580) (lf 5570453523)) (node (lf 31339772698647) (lf 8855220867485170778140) (lf 31339772698647) (lf 31339772698647)) (node (lf 2007237) (lf 1135012667535917120) (lf 2007237) (lf 2007237)) (node (lf 8389615731) (lf 8560172030501967134728) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537050976269) (lf 107213927137324) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 92367030222888) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 1004411577950584844) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 134150351650836) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000343173) (lf 3522863) (lf 111063291478076) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1135039060579942512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 1135001672419639340) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314407980) (lf 15839518828) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 86321394720901) (lf 3375457) (lf 8707755016679445807160) (lf 86321394720901)) (node (lf 130304812884139) (lf 837748701971038224) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967751) (lf 1080983764853276724) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 6789032397843495747592) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931262867980292) (lf 107212047810576) (lf 9003056057440805912656) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 837755299040804892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 138546787385430) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732019293) (lf 8559955859918876213260) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914654638221) (lf 100060054863924) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570745373) (lf 864783493874843688) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908965) (lf 1004413777510744084) (lf 1908965) (lf 1908965)) (node (lf 8657969249) (lf 8560199058696801173524) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 114362497499206) (lf 11208351879)) (node (lf 31338833174537) (lf 6420223621556246741008) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328519692063694914) (lf 7084387489496965791790) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484269) (lf 1099000916973879352) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956875) (lf 3244397) (lf 8707746011679214305340) (lf 9731956875)) (node (lf 1071961176664260774) (lf 9298140877041540218896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434513) (lf 1080963973644025910) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306044981) (lf 8707610875103090622472) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12282159251) (lf 878297595318222876) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 85769960816668) (lf 12953526455) (lf 12953526455)) (node (lf 1567320846489067548) (lf 1004393985495842824) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141304224719037) (lf 134149814779916) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 188431) (lf 138546787147828) (lf 188431) (lf 188431)) (node (lf 1135011022429847708) (lf 1134999473396383784) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040911015) (lf 1004413778718703654) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 8707691956389057855526) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11342520453) (lf 3293509) (lf 134154378182736) (lf 11342520453)) (node (lf 15637881001) (lf 7084324422609508073488) (lf 15637881001) (lf 15637881001)) (node (lf 14832722117) (lf 1080959576134516782) (lf 14832722117) (lf 14832722117)) (node (lf 16040943791) (lf 1062957271447494724) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512712200) (lf 3309941) (lf 8560235109484052758588) (lf 10035389081661512712200)) (node (lf 133053122240658) (lf 756690507358601244) (lf 133053122240658) (lf 133053122240658)) (node (lf 16309248211) (lf 1080966173204283450) (lf 16309248211) (lf 16309248211)) (node (lf 7986798647) (lf 129751499767816) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107144219) (lf 783718698635870248) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 783718697629237288) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 1044909887320743944) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 8117504218126684389388) (lf 1056863) (lf 1056863))) (node (node (lf 8191210140627507527822) (lf 107214866939962) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 106115557171361) (lf 94563771777068) (lf 106115557171361) (lf 106115557171361)) (node (lf 132506789404841) (lf 1004413778987139114) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227925) (lf 134151828045866) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204363) (lf 3506473) (lf 103366441533496) (lf 1204363)) (node (lf 11544100996) (lf 13087014998) (lf 11544100996) (lf 11544100996)) (node (lf 1630279) (lf 9298023798844391161900) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 14966980688) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3359063) (lf 7231970454783723536440) (lf 15944059559947)) (node (lf 1053944579064422538) (lf 981863889644191760) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1062970471896088716) (lf 981890277923356724) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9445818464107210014928) (lf 990906273606893648) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 3408255) (lf 9003074065242245660740) (lf 12013723795)) (node (lf 65424633159703) (lf 864776894657495068) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832672917) (lf 113256140816462) (lf 14832672917) (lf 14832672917)) (node (lf 8255135803) (lf 8117459179931387346952) (lf 8255135803) (lf 8255135803))) (node (node (lf 85835946946058649289785356) (lf 107213927415852) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064438813) (lf 8855256902879259574312) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 990868890211549196) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 7231952420594004721684) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1155205) (lf 3326259) (lf 127555966140476) (lf 1155205)) (node (lf 96218610196615) (lf 6420169578360718196752) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047094341) (lf 819750793317351470) (lf 7047094341) (lf 7047094341)) (node (lf 16175177963) (lf 16376389748) (lf 16175177963) (lf 16175177963))) (node (node (lf 11611021453) (lf 3490145) (lf 9002947957855609290808) (lf 11611021453)) (node (lf 15906218125) (lf 864770299735310352) (lf 15906218125) (lf 15906218125)) (node (lf 131405532684431) (lf 8053850164) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 8117197971152999383048) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 927848735286345744) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136309) (lf 7600923335263932383260) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 1080983765390327898) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 93467883945996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730829) (lf 105557613084724) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 927833888658145320) (lf 139101174472891) (lf 139101174472891)) (node (lf 2007269) (lf 1004418175557320724) (lf 2007269) (lf 2007269)) (node (lf 17249050817) (lf 93469628776486) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 129755660517446) (lf 13356032135)) (node (lf 1333096278779019272) (lf 7084306408210998558736) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 99740291233317385788735498) (lf 9297996778346138517550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 1044940129527726140) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3285391) (lf 8117459208518689669180) (lf 11745222795)) (node (lf 1466419) (lf 1080943083460100112) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 1135007169977974838) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724918087124272316468) (lf 7305676339897124077576) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1515671) (lf 878304192388087836) (lf 1515671) (lf 1515671)) (node (lf 1531963) (lf 1134992876326813724) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 14966390792) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527037) (lf 8117396131735627300876) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319055) (lf 107214598225974) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 783720896652492844) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 1004423674323501094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 8560172046994641551398) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006739467) (lf 3424585) (lf 134154512400466) (lf 1006739467)) (node (lf 1400875) (lf 774698307187736592) (lf 1400875) (lf 1400875)) (node (lf 14832722061) (lf 864791188308672564) (lf 14832722061) (lf 14832722061)) (node (lf 8855513644349823500462) (lf 1004417079401119814) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520417976457) (lf 3424633) (lf 9003002003250161090620) (lf 88520417976457)) (node (lf 31339638579221) (lf 6715389547731715719196) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089990970752647314) (lf 8855365002464456196160) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 135805928259766) (lf 8707691939896383438856) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12550643867) (lf 107213658783784) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 8043564134837543878696) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 666609717040283660) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 93468420816916) (lf 974959) (lf 974959))) (node (node (lf 6509830173) (lf 981891934036115520) (lf 6509830173) (lf 6509830173)) (node (lf 9445602264933595545760) (lf 94566053478444) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1080992019110461608) (lf 12819251250) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326231) (lf 7453331375972059414570) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p37664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9a95cc0bd24194ade0868057049d067e0e9819ea56b07d43d247fb916a1fec09a52b38b321ba240dc9011035229646088a49093240442452b180ae07da957ccc3255b19cc35052ab85120e12954c20d02194a9e0bf81c0a54b092c12692a38022163c11252a190ee23da94fc20b08014a761078400a537486447b529980ae4a5c12746478c7a191c2d142d38f4a0b4c0fb443180be1774218529781c6037c0125295802e165411152938b36007412752918ada1eec2be528f9f2240f40cb8f50a297061c8a5528d87d6036c8c8528b82ea068a944c18901ae07da943c1ff1186068c404c86d101149be102926ea50b08340b752838e4e0e1a2c0c56d0b014a062e98600a4ff19bc33685a2a4fb0fa40aa8330a4f71c2493cc8bb11ff240447f5277817607228adc5c122b549d63c487910ec949ce0be80b1038149c63de864f0ecd49be2b687bb0afa47741f9526d8826189c2d1526b807e0afc11152698b360074128438987ce0e22933c1db03ca05ba932c60f0106163414288cd1053217c414526383c607c40b75261a4ae497e10381e5038949760298250a4b7176c2eb87a4a4b30a241c342e7842e0b9a92bc20702dd49563938388a3ab1ef48ea52538f7e0ffa928c1550669493e20885d1085949362e9824ca2ff1a34417d17f105d1f5606882ca863b1724359831d0b1a08e43ea88cca49708241e2856b248d0e2e1f3838aa4930f9c393838aa48f05fc0e352458c4e026414e52438f521b543a35241841202ec08542db87d60b6a91fc3e504160fea91ec5bf044d48ee9179234a4733cfc7a282a51ea948de16b867b8cf619dc2d15235842a020c1434821854e2082919c2690666094a918c60f042a020c8e08287245f45f43ed522d9dca03b47a1522b8f561d1a914cfc904b6413a8bbc40b0c2a45dc91152278062487a912c3e70d721af41c35223842a021c14352218576485290fc5ad083120862d6860f080e08540418031050e208420c4877916a21da90ec5c1008a089290dc5bf0dd1486645a87faa42f00fc10f5215807e089a909c4070332469c8e6921190f21ff642f87fca2b7011411148258bba456a3f6c7bf0ed5052626f82030f6e15b433183e301a20d7c45b88bd123a23a4405882f12361fb4473920f059603cc07a868b0d1a09fc2e38049010600a430785a5050e209c41288b511f21f3c4638817001e163411c81490dea07643c281710e2a0e2a907c66307c60344164520d81b6042a905c3cb24131efc20052078cc618c434552058f5e0fc2901c56d0f6e137c2bf5201842210028ffcf47057640ca8e0c0832381233e2d588ce9073021c142410f921220e2084c10f03be04228fec043044947ee09384fe86430f8419051f98b6e088a8edc3dd23b50bbe012916505de0cca8fbc03f044547d643091f3923a20ba8f8c56d0afe06848f7c8b923db244440151eb8f6e15b433084af0d1a45fc44547218e461c842d1440387ca100a8f4c211021d479e0bb8534a3cb198c34651e38cc608ac16544c58aee039c26251e18e5213dc2a151df8ada08148ed857f23bb21a445fc8c1117d476e10283f4a3b31c7c0bc836ca3af0f9c39791d58cda1e928e9c57507ce1cc43d251d18d8e049c17b51cf81b6072e1088104839307240ed81caa37716348dd8638a39b0c1c8e5c113026d1f6648587d8a39319cc35251c78e4e1e928e2c7bd0ec9470e39d8638a38300a407680a4a37f16542c7842ca37b16348ddc8d3121223128dcc73b0dc146de3068634a36b183c15386348ff31cf42c147cd90ea1f343fc8130a3670de40fb51b18c7246be43988d791f2235a8d6c1b701fe03228d4c73d0dc120868d48820a3571f3447a86e09107220c8d4c90910dd469e2d7803308314696362873105f1468e08a8136a3431034356811509e9467e07a890f12221fa28cec8df0ff1466e44189090fb546660cc80aaa32f13848cac6710d49464e0ef81dd05b61e6419a51918ce60b6a8c7c847123a23ea8c6c7250a85462e2db8220a313023406446a98ba609c431dc32b0c6f016c12845838c76160c31b46a38d461e2c35451878c1a18e28c2c72f070d046608d811903ed460e41c890911dd131633e84c485b30fac16c476f8aee19f4264476d8eda1e1c3b748198aee13123eac7d5103146063c2868d123645fe48e88e090f723bc3e3c9091105001e3e3887a8003001c00085c7046d45f64848820a2f3183c8bc48cf8e7a18e244cc7cd11311f263e488cea2f71704113517991a618e28bbc45b22eb1f4441351738c7245c6441890911a52226819848720712056485881485ab0fac16a47d18fa22222411c8151216208a409c909102545be4098909109d45b647c8824a2d703dc8b4c8bd22cf23a43f6516582b2055c012516382a60544012440187ca10028b0c7250302150a8afc0d101e9457635285b10d4d456e02f8250a2b315d427084610989455e1de820b08010fce1ee83f280eb047417b406f80de01d401251558f1e1e2c14582d897372e6c1a4833b068e2e825cdcb9b19a20cf45dd4b9b867e0d2c5cd5153823a454635e82f6a29f169c38386d8a29b077c0f381c6a2971e3c3c3828f071545263c7878702fe0e228a3d0410d0a40fa8a2d01b0d0a40628a1c78f0f1a450602b805b03ed44fe3c687870316150a89ec2a9054a3cfa89dc20507e1) (ReplayFast.packedGroup 6 0x4c663dd83f323ba15fa98bc0d309594c5606992d2a62713642668cc3195603748ac53118996139c2718cc3195617c43db866107ee1a32987c66f0eca4c362d98600a617239c34653099986465c655530788c232aa982c661084212ba981d2d101e54c0643588eca5ff00e496543f7a5ea160212fc25f0a920fdc6638cbf0a9632e40c082070286070c063921684bf097c652838f24de32fa976c42108994abe0e9836e84bf331c65f87ad07ee0ef464b871b040e2e5c1c7840306720d5c64492ed154a136c03482030afe22ec45c881b11ea097c1338749045617842f8862b255e3122976c3f7040e100c1ab83bd078e4bb47df92fd80e6087a976c3c7242d3efe6448c9717fe2e5c8e781051892036406b82810456092c14b8fbea5d7014403d43f7998e2cac9758b2b198e0fdc65283d90f5e07f41c792ed07e54bee65585f125f3198434643f787ee4afa97bc57f25eb22fc47547f18fe203d2979c88b0fcd4bc633982d8a5df19f416c43f79656331c1fb8ca507b24bac1c781fd0672331c3d783f125db21a445f8cbf25d315fc26592e887ef2cac66383f725d7154465f43f786ae32241fb83391656331c5cb8cbf0f5a07fc971816d0afa22ec45b88bd103647cc8b392eb154a136c03480f51dde099c06985f11956138466152eba39e041462480cb01ba08ac655866b05954ba626c84cd198632ac3289194a5cf16d4972c5d10c014b8e15d9216a5c303d43f8868ca5bf459c40252dd87760be296dccb908a223e296cc74925af23d445c52d5a4064b4e8b480f4a5a3034c65552598ce2456492c8818a59f21dc40648299052203a966c043259716dc11252c9a05e3f8c81088211e854b1e46388b6a58b060465c52c38416100a028c04f00a207da960c7cf10194afe1078402a2d7137c8b59202a573076446452ab81e61a2c3f8c7f111d94a2633884c6a4cb02cc01252599972114438c88f8a4a3034c07a52378072087a919c7ad0aa215f2918ceb51dee0a9c76c521f9ea6421c1538ff2a42719448e452078ce60b5a902c36f10b7216c46151f1824e1b1c17c51eb8e8e16ac3a4414987ce0522169c3eb05a5479e10a9264a3bf48cc12742ef87d20bba8eac3e924a10c76109831ca39b0fac91b51c383fe47c28e0c7ab240d46660179198a37316ac8dc51ad8b56470a8c9c3dd23bd45de26991eaa277082c95c492587ce4aaa491c575251124861539230923f1c8c8ea491d810e45da3eac3e30fa9246e1f5925892230f74902490f880e487a485c033242520e630a883892130a9c8e049018f821a9247cc56f23cd23a60f09192918300d48d648b5806647321fac3dd07e90b261f182c8850f08541434285842a0a1222fc40b08bd22ae100915e8aff15b42bf432387c20c8a11cc213047108de1098236846b084c11a423b842608ea165c3e30595116e205845a86d70f7c1b542e9842e0ba2436c3dd22750fc61ee83f087df0f741f74419880e1062279c40d09e51096204842489df103427744f1881a13c229ac56f0a6912b62b984ac8fff21b43ff486b90da21aa42dc86d10b520de43688368fe321b43f841d991820762403c8c1100d224e460889290bf230445547ef91821fba0a7c85f029d003e42f800e90bb217c42e47e590be1f9241fc85f107d1f3e45a87ce916722d445947e3916a1f8a44dc8b51135239e47488e6912323a4448488191d22202419c8e9106520b6474882c903b23a440e484592022112450c901114121fe480887e91eb244448748a9922222a242ac91110a9210e48888429057244441548c7923a231a3e9c91d0fa5229e48e88a6913f247444f488b923a222a429c91d10a5211e48e884691bf237c47a48b191be22c2457c8f9115d221647c88848fbf23e43ef485192162142408c90910211f1648487c4912b242444a478592421e12466c9250f09232e48f87849193248c3c248c792361e122c6c8c90b192316463858c902323142c6480f919a1632406c8cb0b19076640781d8901720340ec47ff902207623e9c80b03b1053e3ff814e801f1f4c00747cf8f9e003a3e5c7cb001d1f163e2800e900707fc2b6857f1172244440181750346243c38d8747116e2474429830706d94a4623684b109410dc61ef837086d30f7c1b4436d87be0db21b7c3df06dd14ce2b785328a4f15c429345298ae214a2295c5710a5512ae2b984aa895315cc25444af8ae612ba22cc40b08b11176205845c88af102c22b44f5881a13d22bec56d0af915e62b685788af715b42bd5283840a4a4292ac3e7250546362ba918ca4a70f94929524b87ce4952911c0bd2495480e1019202a3b71eec8ed520d8c2a488a8fdc2112419478636391faa34f101c8d351bf80aa46fa8ecc3df23b146462ba91e0a30b0fac8c8516187ce46122b1c56322c10b5e1f582d685bb0fac16e44c98aee132229fc5750a7d11b6209846c898715dc26144c18aee1302263c577098d0cd61f48334866f0fa419b438d87ce0e321c3c3e7070d0e161f3838489ff105427f442f882210ba198c3e906610cce1f48332a2ab037c8aa515787ce455a216c411085910a620884288857104421543fd87ca0ff21ffc3e507fd0fee1f283faa2b319c48ac45478aea151a2a1c5750a8515062ba85408a8b15d42a24431882210c2935c5bd24d54af62df91fca417082c90552bb8ce6)) (q (ReplayFast.packedGroup 6 0x4e9e9ce8fbea7434e8465f53a5a2ca0cd29d1c33902dd4e8666184d916560d4c1e48cc3194a0e3c9cfc7b903fa4cb49cec869117e16029cdc0d5095d4e661c79318a72f137c2c053958aa24e2a9c7c1fd0aa247a21a9ccc71656097c65f835317fe0f649c78cc327271f0499f53918e62151a99fc20f267d4e3e26c838f25cf154431887ad03fe4b9c2bf538d82e6068a9c5c1ff09be028c9019325117a074c974d16701e50d4e1a98cc325d24e1e2739386a713192c2d1538784be02fc9c2c07902114ba61a98b2b198e32fc2a881ff154a4ba4652838f09b64c629c1c42127031be40a6852aa5d3330c15085510f5a07fc1c789d313a21f041dd8c970cd24ba29bfc6510d4519a638d817507be15443d681ff0ada22dc45c885323da23d41b7836d034606943a4874723d6020c30786af022618d4469917d021e204414282e70dee19a446343539656331c65f855103fe0d4c26c838f263232929becc4926f7036c9bcc07926eb083408251e989be4c621a9c25f0776325c1a99375154a02fc03c91e8a6eb0eec64b871b02ea0f7c2a887ad03fe15b41c789d313a2480c45b88b910a647b447a836f06da068c3a4922b23d6183c357811326ea23bc36f43538e3605d41ef83ed0aa21eb40ff856d04be09541c789d313a2132c2bf88b71172214c8f688f506de0db40d18749245647ac30786af02260d6c9ba884f10de469c1a9902b090640829bbc15506654dd6087881105ce1bdc32f88c6a62f198498b53738b260bda9b8c0d126df0fcc99480f2a6db1cac0c182f107194dae14482d8a6d311849b3c18b0a894d8e236849aa67f0d6c201480990122462254c1790e3e0dba131c1a525be03ca12fc4a904c61ef412f532f8a921b943b24263a6c6098c65f932f194a081466384a9172e0e3c4ea8fbf263221a42a4854b0fde32e42ba8181267e2a949b28e1b040e050c0e1809d018602cc0799163019607da9b2c4e1195601a4928533f817a082499f536384c632fc9978ca5040a331c1c78b2b26c3154498c535f82f214d2131ccbf04c64d5c2658209017a042c06e9352a6bb0bac198535b81b64902131d32f07b232fc9ab838f197e32941028b971f7e219440d84cb0952194405f86a302121784031825f0f12098a644c0cb01ba0b243358caa84c7098c133822906720d048ea8c88a6b3014c127535789b62a929aac4610a814d4e2668caaa68b19c406e91970216120440c5339a5b215fa997c4a90f82097a995c5d3049d238e2e884c089532e5c1c78cc304be1e9c65f9345095232943e1820507e60f141e6886910c2219c64b8bff0fde214c47388e3265e2a92471c4a9197e097c9a287c3078a325c1e680bd04124caa254d345197e097c3c387a719862e5c1c787bf078e0ef46638bff192e18c438d93390be21a2447588e3112623d43a485490a9632e40c0854508a211846588cab0842198425453518b7a08829a7c1810a894d1665f825f0f4e330c1c78b2b03fe4d14652932d10d222fc26c8580a69b19842565345997e2cac0ff825f0f161e9c6618b970f7e331c2a885f109b215fc45e934522ce239c31891e517fe312415782d90196036c552934b80d203d29a4c1770a9e4d1e38c8534a68b0e3c973534388c21512992c1ff26494c1e98380c72683081c99fc14303854c1e66387ab17fe0f4431887310d1615143309306a67b119404d533b88c21312957c71b2382198c14088e123e6214c95782c8a673082c26584df09a62a9465580dd017a042a99bc16d08054cd6230933383164cc639885448d1f02fc08546898d1e1dd4344532d83fa20b2973c8b9117a23d447387490ef61a2a416c7b907e5097e5cb838f04be20b41e58ca50ad632fc3dd820507e621a43f7932d154a4cc432684db00d203dc07a88ab013a032c0698c49195619cc27084c70d3e4b9c2505331a65a2a9412f882d079632941c78b97079a2ffc65f82050f760fcc43388e710c2214c43487ef078a325c661932f89be01a42f880f701ea1a3434782a703a61dec1b7532d84be20b41e583cd0ad632fc1e28c97041202f4995864d09ce4874250532b994a0e3c1028b9717fe1eec1f9886711ce21848f98cc32656042c97dc4cb09c64bea995c0cb01b63124331828105914ca63f78868a64f036c16c4fbf8f760fca416cb9704be3efc552882d0a922cac65f854d19721c94987857513aa4c9c32687650dca49fc350860100d2173c3d293111ab94c9e5cb825f1f7e2a944168549165632fc2a68cb90e4a4c3c661860500d217c477a931180720892987c6530dce1d927dfc25f165632fc416854d19721c942a48fbf0c9a139c352930f0d453efe7df825f105a2cac65f854d19721c940ff8b97198617c49939311231641ca993c5490cae02fc3b286e70c0a3d4c95e931383323e4a7dfcb2b197e20b42a69313197120b65958cbf04be3efc4168aa4a64b480c984d1ef034920b60ff838f26424c6465283c9077e2ffc64b80a302ea069440291ed22ce20b445c80f3055a480c069862b26114c8626a84df26413efe12f8b2b041a32fc0ff838f26464c6465283c9077e100c19c83571f7e330c32684e723161a8a7dfcc9702ea07fc98c8ca5172e17c43db857f117622e440d91ed04ce0694031809d1f7d4c8e26c84cd2643330c655931f8c9a465a98ec57f117e20d298dc0db25e1) (q (ReplayFast.packedGroup 6 0x5fc49293bb03820474021929686e32a949838cbf06e24f6c5ff825f27da32943dd93cf274e0e4c1d68cc7192e1c9c3de825f27e24fce326876aa7b74c1c06393daa7e315242b59319075a331a256c66b09594fbe395838927d71b043d253dba7b64faa9f6c20b26614fae12f93d9260d4f6e12f83710ca20b0413f8aa509c232ac0698cbf279e4c1c2a4856b198e1eb42bf88b723e6081c8e08c4913a63294998c7c10801470633582c886e332fc661837123822ffc983825f2662331c2b593db018612349f4d23d0ed94e9e9e793a6a7b74c1c5ff9331198e482c652856b04be3d141c98c97040e491a998c25f0c624f6c2458475091a420c820854b074232e464b818126614f6e12f8f451eaa0eb41d08489194a325c9e9c20b248d47068e08cc7260e097c06393daa3830dc465f8aa5279e470498380c727ae329410592c50ace3d421b8d30704be02741b893d3198e15ac0e493e70ca6051c11353e78eda4f96021923ca7c72ffc3db8393274d4f86153868aa7bf010c11353d386e22ffc04e8cbf154a4f3c98393df194a0eb49e953df86e22ffc6618631154a027465f930704be082c91f92c5240622f447386890be24f761ad8b9686e3027465f8aa5279e4704983825f06e232949eb8cc727b715ac9ecc14303914f5e12f89d3229a4eec64b839727a74e6498c53bb82fe4eea4e9c25f0a92122498c82c1072e27461448c9686e3027466187b7154a4f3c8e0930704be274c4e8820b247e482c2008cc70f164efc9628c9724061c6c45b88b9117a214c45388f511ce159c0e381c9229a05c40c082d905b632e413f85330a6a0dc435a808527a61a2c3a186890cba198432f85a708b64f563e8880ca7a740f439e8269257a42129e8c03101514f3e1018cbea383470462453cda48e0e4c64b53cb8c4a0a7a8fac72f071547066618aa501a24c1c65f87b72382329447680f3278e4dc43f391f3241e0a945ff80c7279523b68e08ca50f6e198c04e93cb17fe47d434588e111da47cc435920f05463efa8fac2a9054e3efc8fa920ea7971edc12f93c90b0147063db920b198e470404e93c70c62031c5ff51c1a416331c10587b704be4b1490188bd2792239c8e08bfea58b097c2a4854b258a071a9e4c663116e22f48f988e7241e1a2c13f862b05814f1e068866325554e160ba839503494d961d787af07e519a61d18668a64303440795307997e2cac9838aa503f6097c990936522ce22f49be8cc70f7a19349e1857f0f764f14652537d8aa24da63d6857ea6cb4d945cb5321997e2cac9838b97154a07ec12f8cc30f6e4e1466393c5194a4df41d5839517fe325c9de872718920344331938f240615240ce854d01e632e43f3818b26d21514445932119554f163df929ca70b1edc5cb81fb04be15449b0857f194a22dc8f98853270a40f41db83a317fe325c9c78c4927834a749dfc2890f0e1e2c1c581e726d54e3e45e88e722ce22dc8f980d10cc647943ea825b01e94d861d7938ea60f32fc5529307194a1eec12a81fb04be4d8466393bf0f7a19349e1857f2782325c39385650ed54f0e12f85490a9a1dac3928cb8a7830e540fd88c310d63efa9dfccbf154a07ec12f89d313a2330c9be83ab072a2ffc64b93bd189203440a49203033a15340798cb90fce062c8f9924904fe483a9dec7270cae0a2492482c103ce122c9b5878b0ed54df65528cc3197e1eec0fd937ca6c307ec1d79360a60f083c98353bb85124dac9d7c79307154e1612f848b09124e141db83a317fe325c160828904fe483c624538584be4e545ff82c104fe483c6248289192e05d49abc71b06dd4c1e12f835b07f50d4e30e829884bf4c1c1a9935704be02f49c25307a60e139c9abccbf26ae4eba9dcc8f510c54ede44088bca76b050409d8024a75f2a9465f8203071e4ebc65293b38f764e9a98fc7bd263d4ebe983939304bd4ea6450852aa60f330c65f87b709b20d4c98383cb194a08141c7937da73a20b2991c18126854c1e6638cbf19864c1c1a980bd26464df49ccc5490a9632e49c3c18126814df6652820527314c8e1a983c717fe0ef464b825f017a0e3c957937c87ef0fdc3455307998e330c65f8353071e2a941019323194a47a42a4854b105a32e4433818111ce4c1a991c35304be0e3c4ea83c7077a082c5ff8c970c621c6c9578c49264615242a58cb903024cbc99f87870f1615142a1924509f24a5c16c532f8186051c0e153238f6e4b64901532188a212b2968c0a3275d0d4e65f835325a24c8466187bd26454c8626c92d186a64e1c9d483cf0e4e32949908cc30f7a2cac0ff92d104be0e3c4ea864d09ce1a8c35285f924fe4cbc98c53a986a64c8466192d1270e0efc64b87bd17fe193427386a5239219b4624829905023fb29d0c2d505b619dc14e532196560e3c9d493a0a5a332fc552835325a2330c3de9321154a0d4c9688cc30f7a19348cb8cab01a60d4c9688cc30f7a2cac9c38bff014607ec12f838f01e6459c4338fbf267e3292968cb2b270e2ffc05181fb06a60e3c26f938b0f6e15242a68cb90e4a4ecc65283cf26de4da496853b389be4ea69d4933f04bd4ec68b48580a75f034414080f3241e4eb68f987e6a7530d4c595838f0f7e4e869cf8ca4a70f4ea4552938727414eae0f6816ea75332fc1a993a10f7a4c841a983c9194a1eec59581fd071e) (ReplayFast.packedGroup 6 0x97c4ea8e1f1c3640e44928bff227632941d68393198e325c0bf8727071249244e880ad016e4c7414d80db021a07dc028811f004927460bf82090212042c02880d713a144ee4928bff04be0dc481c84530d1e08249ff91530802331c6618787074218c464b907502fe0e2c30e80bd22760a6c06b810a924b097c347845301760dc492089d501b2035c4e881088d1f24943478bfea73316fc110536785360a5c31393669913164414d468f8d1e2cac229837104be4ffc81c83ab194924963478453017e4e62347ccc716560dc412f8c89124a079c0ed83710d1e114a9dec5b7242947ee01c8c498b7a089a492cb2b23f6312449251fb83fe32fa624c45306e2097c05f8c88924b2cac492937d197d2496229837104be22dc46191f310d64d9465291fb18922494644cbff076e40e2492c45304220dc412f868f240240e46448787074609fc492539f914222ea454c8a91171478e1f981a50cef201c434464781a603ca229caa506e2097c4ea91e3194a114c5ff8e1f1c3640e41d583ad07262cac6638c9702fe1c9c924924b0cee023498e829b273e19cc3de91c90d4e1e9436085cf0c8d4e7e22991e3194a2a94661825f17fe0dc481c83ab16560e4c64b817f075a331c9248677011a4c7414d809d197e1eec9e793f101864fa43158481098a32ac9bdc66101a64aaa98ec591242919de1b88bff04be40e41d58b2b075a331c65f93cf1e9a0aa483a93f10ca64f7c0e44453a3c62a9433b8452924b0e2c64b4677818e32fc1b8825f207232944ea86771892249464b8397198e0dc412f86570ad623b60e484a10a461db233bcca50f760dc47a693cf04be03444768cc30cee1ef432786a50582196c3c9827f0ed60b242a4931c8cef0dc47a693cf11da330c12f9039198e194483a874126f5114e59582a123c6329455293cf06e2097c81c83af072a331c64b9399013a4e7c62482891fda49240f3818b030e0b6465c865b0ce619dc33e8cc308da32ac3dc906301a6114c90680f3255645f43f788d311d618e42d2868ca73f2a9459591e3194a097c1b89039075e331c9cc809d279e4c848b388bd197e097c1b89039072a325c1d78cc70f7615fc2a4854d033632e47c6865703164634287876ca733097c1b8903916563d340ce856520e1478e552837104be32fc8f1820b24164fb42008cc719861e1c9cf8bff273218c481c8c4920ea0e8464b817f07160a542de8658a73f082c9058cbf018e331c962837126f7159c83851e3a3c6097c66193578f824a7293bc5b704ee47f28f1cb2b04be2a941b891e317fe40e41db9276a6071e4c9b552fb83be100293bd3c5198d478e59591e3189232fc97d91e3189232fc9818551198e195c93b5303813a4f3c1b8920320e222f423f9167098a4c0a97dc25f06e240e43db8b2b279e3d340ce9203116e22f444588a722ce239c97d8cab0cc2034c257868d087a03d297dc4c50cfa039c228846126d632e464b871f11f1478e12f8cbf0f6e4f3c1b880d123c6027407993c722ce18ac45e920326fa331c93bc7bf2785478e81c87b71e9a4f240ce920293a30824039802502f604ec0e0437186e2139c4e851778b6e18028a9c7c1240145360bf92470e4e07dc1c481c5015a02dc8a9876893a705d44e9513f8cc6478c658c82f0d152e5e0bd817d0049274665f8cc313a2073c0ff8205165632941b884e31956097c91f835b172e17c48bb8421196127464e88cbe93a70e8c9ab49d186e2138c6558cc313a6032c06a8c4913a22cac1b880bd0412097c89f8ca5229a2ffc9f8924727c6325a8a6cca506e202f412f93d7198e15ac32b876d24ee4dec95e513f86e202f410481050f6e097c91f920b0802331c3c592c505b615fc13788bd172e239c97d49d186e2138c65589d301aa31240658cc3227e32944e8939f17fd274666189d301960dc42718cab01aa312489f8ca504be02fc4e893fd198e195c9de876d192e16fc9bd83950c0a2e5c2f8903e93a30dc405f825f0a92122498c82c1072a274289fc3710f6e097c10893ff07f61004663878b26fa0b6c45e88e725f609a45cb49d3998644fc1b880bd04124fe43db825f27ba32947df89d317fe4fc49e649d386e202f4104825f13aa274c93b914d038e04140bd817d006e4fee036802493a70dc405e84e31956097c2a4856b091215fc66382c1116e274c13f91f3238231229eec371017a08243db825f247e482c66392c527ba15fa9fcc7b7273944fe66193f916560dc412f913f17fe4fec66393ff194a4e7e1d5939ea7ff084490453fb8aa20edc81e513f99864fe4595837104be02fc9fd8ca527fa331c32b876d27fe3d147a883950a9a4f0c0cd8c9719723cc4287913ea7ff097c1b880bf0cae16fc160827f194a138c6558cc30f6e4ffc8e08c49277a325c1ca937b26322e5c95e8605033217c47d653ff906a47cc45f88610afe06747df53fd8aa20ebc81e53fb86e22cac3db825f240208443df83fb198e4df49eec8bd11ce4bec9ee53f986e2138c65586610f6e1524241857f116e22f444588e7095e1a3497d8435087a2e5c03c8ee8911b22a444652e18be201a497053f782fe49228a9d16522a54fd60bd813f03894e663db820327c2480c3189399013a4f1a9f0c66301a222dc45e91f322ce239c90793e101e54f6e3c487910ed54e9e31c93078fca2372492d3bb03be)))) (q (q (ReplayFast.packedGroup 6 0x16ac6c9948f1ce9369e1f383e91c8616b4a488da7291e3aba31ac60f0c6953360c78130a99710648d78634a99321dc8d354c787ce0fa4a4854c58c1e18e41d1920ca3531ab48d454c38a56107c2634e4385be390aa60c3e707d24fbaa55c7070dbd46b630791aca8e70214297845ca49b021422d4e119c16124c7194dd1a49a38b46e894732956384421e8d5ca97f4c1c8c34827904e1f8ca44524d87d237441f5826d249952f62ce829ea9771854414920ca9330acca4c547384d651caa5cc707015939e62ce86e89c870f9c1f48e792922390aa5bc083014952d63138099053d52ce3078810a963486409b54af8c2a116aa56c57301aa0762a55c3e907d6177402f82528cef19dc0d154a980aa10baa53c0870c2a1172a52c0850151528e009829ea9430f9c1f481270d8e0beaa4fc4e502195276353848d0d41526e1f383eb290952661f383eb06a551fe357811328fe0d14a4bc13525361b7aa4ac4e702154e8e0f781e12745524e0f781e102dd524635e82f4a91f16f415f9214a91b0e5464c548ba60e02a2a44c0830151521e58f8b1d072e2cb2a42c08d052d520e2e8842ea9031cd40c783d2a8ff0b9c3fd883ca8fb0f9c1f482f505e6164c00a8224a8f71abc36f5479a2d2512aa3bc03928eb16fc112547387d20fac029824aa8e3198c345528989ca4a22a37c3a9122151b61ef871b118d51ae3dc936f84024dba9f5c6c527d51d2638d8748997f009494b8cbea8d31bc438454678cc61374346546583be2062a31c7c527c71fcc09a44ad81aa12b2451c7890f321a82448c54b0e321eb40ff937d076a4f8a3bac0d31146227c44888b7095e1dd4a255461841e0feaa2fc18b0e62150a9f4c7ad27d1517606b80d900494fee03993faa8b74ca41fa545982ea1c6c1b6545787864922a2ac65707861daaa29c6fd066d51463d6854b0afd513e3dd944aa2871e2c8a182daa89b080c26a8646a897080c26d8580a8931be40a68322a88f0b6c9d0878b22ad51162a881a4a88721544655441a0ba10dc827543fa5ae1d2aa1ec8bb117a23fc47387110efe1a1a5a7c4d9099a2d3a984c1ff02ee1534984857c986317b45e94b07960e30c42a68b0e960f152c2a88b06a87717b45ee52f98bde4be2a1cc3a3267150de38c9338a86b1bc43865433824a04840fb54318be21132678c71b0e3233c2a17c78b080550b61f3817f03ed34ae0bf838a95bf1e1c395872f22ba168a566cacd1a8a2b7c26a8d2a959b2b3426f84d71a4d2b3656d84d3159950ae33e80e7098d4cf60be80e126794ea60a693a8a853119424c5427836a0462a12c08d2847187414d53f7878a4fda7dfc2051f7d4d7e38f935ea843508456d84d11a4d508626d84cd15992ac619d8ab08c0b119c0c593670715180e301858f0c09507e2c885bd00265076236849ea837034c0fd84d528334df4a0bd16901e54dee3db820326f550560a686f903b22134190541381c6091c16d5411827a0514012540f806a0322a06c5b90dd1502e0248238a78719f49e1540983da0cdaa03c6250539501638c8748a807224445e5247818e0f0492353fd8ace05ec09f93fd038a031c1e8540186621bec17c53fd82f604fc0e153f985c247629f8c2e106d94fbe08e82f2a7d315f49f1d2d70e8d4f760a181c4a6731eb499c53d9a52e0b6a9ebc415082615029e7c567078e4f3606393d8a7930b8480553c381ce0b6a418c281241e20c41b753c182fe0712932c56703ca054c0a89341265e49929d4c6f90641119e233938d831215129c2c46125dd4d1e9d4888ea633053437c92b8a5df1e1c3c592c58a8a49060f3881899e71c6c38c8cf2994b0d5420187890f1632928acc809034945362ac9334906321544184cc78092171c9604cc3807a0322401c551100532fe14582d89973079c2a24c97847a0b5c16a8799192d32ae3c580e708c20b6c2648241047e10ba652c23d05b6325e0f6833497ff48644134b2b8bba017c2174aa587764f024eac2891203039c97748718fca21e23e7c28700921f3c413468f825a4e32229c8850f950dc63e4887084bf018c11485e104f902b605684cb04be27543478b2b1986114c1b88aa50412454c98c8ca5195615dc06e924117fe0eb41c98cc7192e1ef41f3914c91db19444804453815a132c3478b2b1986097c2298cb9198e02f432688ec9973114c98c8cab01ba02b42658cc30ce22064228868f165632fc12f9153194a08147df886910be082405e9159038e4b1465c8171268d4c6605684cd197d330e6619319197d4b6e3978291071549661f393ee806f00dc02880249657159c3474925a5ae15f2347ccbf2792331c92c84531656249465281fd04be1a3c04e80bf17fe0eac7df8869100e4c6466187bd0c9a1dac9e18727270a325a347d3c9198e24946529259165602b412f92db07560e545ff8c970cae1c9c3b587bd0d1d4b6e9e48cc724b22cac4928ca503fa02b4265825f1f7e21a442f931919861ef4326876b093a4f0c38a872525b54f264928ca524b22cac12f93fca6a7079c08652598aca49629a1c5d9085d49665958925194a07f4663936510d2217c2a48453015a32fc98c8cc326a602b426580dd24b14c6626c80aca2771c949a149d18c9e1a92492ccbf015a114c12f91530d1f13646614453954a0dc605684db197d02de1029318815b114c347820906e2) (q (ReplayFast.packedGroup 6 0x5142ab2c1ff034955863d99434aabf1abc1734d8f822a363aaadc1150226391aa77c5750d7613fa984c6bd0dd1379e6ed85171c1d379615782d89bbf1ecc9844ddb886a374a6eac26b00f536066e98d811ba9376615082269baf14bca7794729b03556c6ed8ea50a2e14446f38ddf0b4e1ab46ec84871b0211bc2428dd71bca5576306800c9bb3374c21c8dd8aab7374c2818dd5886a3752aacc28928ad4b3e2c982249c270c3c9674dd38aee384c2188dd2aaa70f143b455518aee5572a5cc30d297154761359476a967006c17b4ea58b8a170c75252cf83361cfcaa1516b84d24872752ce130aee10a2751c26f24b93a5639a8659091a1a9a6f6c08d053536de73f8e311b6e37b4248848b1b7e36ba468c6df11a217d273fc5151bd936de6db8d889c03080c8b54df3842a1694a594ded9b6e1e543c68df31bda1d943b585bf244236226f6cdad1be636dc6f68d891c021e3415d81bb25c64cfc1ec4e019c6e38243a08e289bdb36b46f98db71c621e7c3c686a11d2a0a842ba8d891c6e38a415d82b10b4a38246f68e011c3211d40638e7f1c3d38063079187010e234c8be87c7241a11741b0852f1c02547c7114e95808638c42ba923d1d2a38a471f8e050e0e35246a1854d02862d7a74ac04327be087c2e082751c1e357e2218d5e9d0f1c1c5af4e7f8d0a35066a08b5c9be736dca478d889b6f36dc6f9847908e638c46df8e0e9c9b0a8c0ce80a89be736b471b8db70a2a1464a978e4d1be654bc71884352a3a37d2736c73b0db1393628c8e0f1c6214642838e6d1cfe169473886ab0a363a9435a88211c9a0d7caa74e7f9c62171c2e2851b2ab539c6203860f042a39c2736c60f042a169473684071cfa3a1c75186ad1ce34b3c9134e6d8c1e0a9c10a85a51cda557c738840d0e761ab48dd4d6d82ca35b273ec407235a46bc9134df78d5a1b7a6a0cd410a9a351a6e7c2a129f5373624486a690e3106443880a89b6f36dc28a8dac9b8b187414e4dbf888610d421f8e7f2a6e35c26ddc2050f760fd48ee92829b6f38c4aa98df71b8a36dc6dd8daf1b7e36cca9b84431aa936fe21a8dae9b77373c71885a70a0636fc3568dbb1cfa36cc2e28dcc9cfb15dc21485c31b9b0034242860d1b9936ee6dd84391b6654dc2228d549bef14647149553013a38c42838e0f080e16a401895612aa23a5474d86ad083221bc73e8811042a37dcaac849e9cfb15dc2e385c51bae10c473e55519c6216a42839550aac3383c718956102ca110c6b7556389aa034c10193b1a76203d2ab0c1651c1e38c430a860d08863564aac8d7a801b14bc2059473110e1f4444c880d001a13d2aafc5770b8e1714aaecdd50862398aaadc5771bce10c474755598b7a0acc9ef4e878aee171c2e28ddf08623a1aaabc61d0cb1555697a868aaaa7146c6d655518062106443787c728e6388aaa7c11d05f1553613a9310aa9716fcaa4c039044d551e153948910e2243aaa2c56b0389550e356929b23451f2e3e5888529b9550693c8710aa7f220c487553d8576548aa9dc591053954e6306852f08ad54de2bb94f8a35746ac43a55358b320bdaa99c2bd044d46b615391acaa63167427f4da19b4221e2a97c5750aee54b604c862708d954ae35e82f8aa5300bc08a840d0f9a489aa93c01901915496a7e948f0385548e2df9214aa430dcc1e8551f8aea4782a8ec5750aee10a42158597003211b2a8dc13525374a6c37051c181aa4702a8cc64d09d1545e19a82f49a631534698551583fe544ea86857eaa231934350530ba6160fd2a87c7b709be480ca86d2f50d19510e38f944327f1542e0e68580aa131ee41f755078ca21a82985d30b10cd4ee610287bb0e32152c1d4946f27721d1a468c8df11a154162de91fca3c310548f055038b7a4c42a80c2bd26a153fe17f8134a9fb0af4a7dc5bd27bd53e602a842aa9ef1cc40c5838aa9eb1834a65c5ad299553ce93c870ca38f1ef48e354f186b20cd2a77c58b09e953b68ce87e0a9d71ff409854e9861e065c8d154e78e4a14faa72c0ed0155538e04280a4a9c305ac0af81f6a9bf06042a354dd810a536e306845aa3530c3c8d4819711ee48648d152358c1e0a9c91a54d9864a0942a6bc5c72815535619282f6a9a7368444e5173810a18348b9845aa9a30a3c0c38384a3c707f48f154cf80fa0a7aa64c00b05d152c63078638a8fb0e5c5f953a390d6241a757c8df11b120fe174883f101d39d63da83f49cbf0ebc60a4df987a61cd431c4df1860e369a6f7c137233a21d420c4da78b5e00cc6d388790831369e0898da18ffa04d26c9c3e707d20f9463e8c7f072a2c6a6c7c52f09e935962e894a89a9f04ac9d145898b120b9a4ebc7c50fe51b6ea6488db0c7108c6a638e3b07ce0fa417a8593046248846c24231a982531c6d383e907ce0bd42ce83eb05e6007c14f8d4f1b521aac088862b1b2652843cb878f0ece08c46f88df91cea37ba118c30d0c1e08c439e8e068463374410983e907d60f946258ca71916275c1188343102223bc36d4d4fa98236a41f383e905e60bd42c9811128fa369ca638d932942382c6a792211aca38826a7cd8f04ea09dc6a784431b41359631587970f1e1d9c73a8e4f04ea09dc6b284431cbd39d601983e707ca0c3c39e91a91932329c47b83952961369e6d38e329c870ac4a4d4da7a91e36126c9cda70b5e) (ReplayFast.packedGroup 6 0x500c9cd567389b629e29a3c0d5099a4d1ab17c1fd074e0fc2887d10f2c5d59c610184d50b0158861a49620acdf16642ce867e9013068c4049242acdb15acb3651f7a3ee088c01c8108acdb1934ab74b0196022bf41ca8bf096030e9c1c88b00acd7061c14d566983da0432b33c1db080159963268764ac971ea40ff964aacc713dc230853eacc3159c0e4565f8c4237b2b2ec5650ed1592e1da85510daa592c2be565ba8da1c6c1d1890d0e8d59662e685fa8ceb19e433a5657876a2c0ab2ac4f72b21589e19d9626a24317b43b94ca5882a1b1c2d148e986aa329411e88e8a20b267c2d1499b9336168a3b9c34301551c4e2f685f316e11c3e38987730e1d3c6e78d912108864412b23c6492c8d593636a87b32c99594e0ff8a46ac9f157c2a2484385c21bcc188884310820744b27484386222104421885311fa0db43b8870aaca31bcc05582e12b9e23ec0e6964f908e0c82b26d64b0af129e62668a78ac9722ec45c88ff11ea1c343bc9242ac6f58dc2bd564981220a6ab23c4e70d45591606a9347829a4d1ab21c71902ee1d1c40481a2a1c7438c881843521b10dae38d836a924b24943a4563591fe23d436a9634a68f108437c9346ac830ea4b115125875e2c22887d125223a10e488752b7a6b24adab1fc7b30b0158f600f801b01d150fe3d986d5287d14a60a68528a87f154499183b5287d510e1f09442a50f4a1c2bf563ba3de15f2b1cc7b317b158de8f79564ac6b1d143bc870cac670154261445588aa4b029a3d347095d58c62a883af2bb158be8929114ac5b0e94aeb562b8f6e1602b14c7b70af1589e1d395d6ac4b075c25755e9abd207dab11c4cd2bad1a1e3db86870b0143263a0873d219158861d395d8884b172c212561f8d5a46e2b0ec4d914fd586e26d87b32c3544ae797911b086e44aab0dc2030b0258668b480ee8647211c19155f9824657e2b0bc1fd075e2442b0ac567268145660bb9159280957f6afe854490071eb44015613885a038c16a561195520cfc54d55f3811657cab07c08d077a4622b06c275246d582e37996098f66573ab03c55f0ec958160c5838cac07017c127560187e24e8c38855ff9946575c65e54f38daa53cc2c055e983ce57a416a55fd831606041eb55fb80ba10baafcc37505f157de1708320abeb1ea436a870caa4f0044a9355e5abca302c19d8c1cabe706b406455f186b6180aaf7d1af121d57b69db8580abd71c444408902abd30de404a93a0abcf0de414e55e5867e0d2460255e3840a573aaf0c1ff2b9d577e210852aabbb0efc17c55d7840a575aaedc1ed0209443621e84432219576694191dd10d9575e3dd939d10d957561088402a58f1c7c96355d3803e0322ae8d43309fd573eaa08580ab9b08f4a1255cb832e54a240bc7df102d02ae3798710814f02ac00180a6a4f349e42c055c991fe2392ae3c48b0209571606d82d48d0f22f44738686982b57141d4839118295716607839d183d56deadb8b70ab87076c0f38104ab83047c17b55bf8d5e56f608982e8ab7712dc79355b9977a0edc57755b78bda2dcaadac043043d56ce089955eab630c94a5994d8ab5f006414d55ad82f604a2a5dc40b297551fe186947ea82b15c4a0a4adf8f262b7a8f3c2a723cd0bbe2d082eea957169ca554e4d81063932736c5ab1cd939c62d68e70ab5700cc20c51a98b5646a2a72c02929c950de2a594368eeb13443ba537b89ae4deaa22c1ff288918163988604a4cb077493252af87424aba9b8c20126e1200e1ce8802ab13048cac4558183fe5602abac2032ae955ae2a6956aa38f0f9c8e354e9805e53a2ad4c0310831569e2d69186a95b0f8ca56514381c6450a9ddc3c127754cbe2b3932ea61f1594987559d84024c829cac3b727294c162679304a3d3080c8f454f1854e5672a6bc7c108053c760ac8f1ca8b3096ca6b542582aa53c29bec3a328b14d960fe9364a64707fc9be513b8abe44ea944c5612645489e20392269073085441c486d8f7621b28fcc03923f10ae615c94249cff04ac73f4de181ba4a222b1c5750ac536066c08de0ab4b076c0f3810aab470f44ad0c3d902fe0e32acfc5c124415676041860f0509566e23280e1098556662e685cf0f490c863798320ab2f16dc13e5595851253daac9c57f280612ba8fcc27923f156460c08542958f2b1c26d84d11a412b1e56984cd158d563e3cc87930d9249faac6c59b0b2a17ea89bc05d085544b60f281dd03852b2e565912d09a21374692512d95962b242678ad8a20f187c2364acb89b613642668aca9e4f17542164f2180b207da78ec24306693c5e2688cfc99ab134466a4f1381a613542554f119e223c4c793843d1e413c4e7888f1d1e2610e478b4f119e223c9c8838f209e233c7478851079e4e11148834f219e42444a793c4411e4d44968928435086644da892d12d087e4492ac5c5c7046d3c9e221843722453c86222843b22153c767908f27086a3c72790c43f08663c8297fc27925fd56260f581e92b0f4fac17c55858aee03740fb55838822177439055818a9a15f2abfc8af112d55f61c88395164d55ee90b82772af3523c351557787924ffa33ac6750b4555d606884df282e480a8c9c7bb232555ce31887ab0d1555c606984d70cc212ba046c08d053955be3c587930ec955b6330950eaad705dcab2556983fe068aab3c20309aa))) (q (ReplayFast.packedGroup 6 0x5df61e39200a2b307ec1db80a322b15dee33084cf0d195de61e493c4aeef1e4c3c386a0aeeb15943b657158f621364b8a5773818e0722bb8d14720715dbe3da976d840a4e72bb5c7930f0e1a92bb4c155066d5d9e44988349bcf17dc2fc87208273379c71841338272001409957658ba217faa8ac7b72a295c0e0cc819d1f094c4e9898f5299c32cfc67083a31a055b26b8196c8aec71edc3d68d1aaec32d1468b854f1a195d7e69c8d470a9e2d52baecbd70a9e2bcabadd08120b610d48265759a0665d5e81f8435206946a601791a8ad9f1eccb6756c38f625b0a9cdc66b273559563949654ac071774b01483f842e20faa62c2a5298944fe1f1913ea5c313749705755a05a408421a9022ae375c6cb155753806653d2ba8c0392e8d5d3e132881b10c93c9e02a8f26ae9b17c4343574b8aa65d264578872ae8f16f411157438fca23742c15629ae860d041a68cd8aaab1edcaaa9628ae8b036c08257198bae093297bc615105220e2345c7b725ee1a2a7f0cee5205a096c7e24ecf9dc209647674eb39d8209647594f2f96d22dcc1a18b649daf3f8479782591dad3f8612e82571fc119fe2ea84b70cfd5c16b829718a6034c0441657439a2a0d146665741976e2e741a18bd4ae7f08140ff8aeeae7b40b481084431dc93af675e84351d814c06980970ca95f021ca57573bae0e306ab9ccf932032242c84052c1809a4b02b9bd16325095cd601694f4ae670d341a28c04ae6312443b2572f8d0a3bdab96c8df2e571ab43705057a0ae4124b958ee8a0af415cb9584331dd5415e82b8eeeae5710ec2209044ae5307fcb1b5725ae4a3bbc839972788864122b92d725087e111477457259dea11048275723acd24d4c08695852d215106a208ef51dd610d47745441a88210f42219044aa271edca8950efa1de3c2c781843f1e0d43be877844508864342877d0d5088243bab90c60d1fd5012e02580491f954e9e30782a701064e9c0525719ae322d1282bc43720ad5c7e8109023086e3b92b85d05120be10dc77b505dae3e5c2c827843320b95c7e8249057086a41cab8ecfe5054e410289ec2a3227a3fd2b8dc7b72a1912b6a0184acae33339c1cf8c18ac0307f4b0057178f6a1c3c1fa5707ae0e2c2c1c98b38ae2b58ac2f6950cae2717b4346556982ee1534ab457118f720fd2b87cf530e0e3d5ab86c7b90d155c2e21c843f20894bd697a8688a73b4e748ed4f73886e3dca1fbc7b707ed4ece10293b2ae0b5c1459b839316115c26980882cae0f0eac1ca8c12ae0b0eac1ca8c10acd74954b35924a8a4f1bc42935703ae060e5c1d78b36ae0733d41ca8b58ae0302fc24d56ff8e3205dc2a7853290b74c8c42d89d299f70e4467d4b3badfe0e5c1d78b3aadff2d7c1ca8cfaaac316e498454f38f6653ca93cc7b324f25582b7ec32103a20db296bd2d724851c3e9d1870eadf74e8cafa56f9958a0ed454d56f7809a08e2b73c3a92dcd5b961e687930f1615acb7256f587360e745a556f387520e7467556cf8f6a5b3a425c833109520261da8808ade31b543d48201069251bc9d19434addf329c19f8cd299cb1c6467256ed869258ba5a1c54b16855bae6358c43073a315ab74c2050b015b8e1e496e2adcf0e7467456e58cae1daab5ec48b0ed54ac63d0879f2d7a4ac412956e38cae1fb2b70c3c90cae15943f65619ac3215fab6fc7b30de2573a85ac8ff0daa1c3a780cf01086e42d2b6ec6f12db558461a48343187d314e19d8c5295632ac4b088ac295632ac41a48343152d2ac655880acac031bcc1a19600884b013421255938f5a564ab6dc2032db5578e3da95e2adb71ecc26d95ceabc31ecc26695e0adb35b641d483af14815b6652983a7154d5b2e3da96cb27465b62b69c1fd2da55a8e34896a2adb31c440558aab8de22aaab6bc4cd159d5b5630691ba9e2f3c5c55f56d3874e5802b68d0bf1f460c3c852464b8bf2192c35156cf8f52345a7cfc4351f3d24962a88924a95b52b443456cd84ea09ac19a436986de0da43bc83010e1157b6af6844cad971ed41f856c9968a339c1d18d16ad8f037426156c5ad32328c674839b168d5b0e3d987b51a255b062a68d0eac031ed4b0056bf81b20182b5ec05b2d155aee1da8d1cad7316d4b2c56b7841202ec08256b5803e0be2b59c5d50851576e0ee95daad630064008824322ca0182846d0ad1f3a0c1c84656af8f261e2c37287669a232d2c2a68d10ad5b3c7417756ab9382283436a8a0ead530e441d383a9167959a60ee9668ad4f02fc08456a585820e2414f56a38b625962b50ccc5075e2ca2b4fc6e72add5a761d383a916bd5a6e58883af18955a66b4c8b29072a3252b4cc3a707222ce2b45c7a10f261e7c3c5968aad2f0e341e951278bda3cac88bd127086e445ab40c6bd2435542e1a489c2911f1084257888f1116228445b950b2bbd57a6045808903ed0b3e3d0879f059e0b44af451b38f421e7cb40964923655a5653384cd14c15a4e091837505e55a4602c842cac4b1bc421096250a555a3e17093a8ad1b02540fb568ba4b6094ab44c011044d5a1e26689faad0b0be419b535383b64d4ab41c5590a7d4b1e2b692c72b01202638c854f02ee2022b1dc5512c765112b40c621053159fe01f9188acab1574b2a567da74621b2b3dc5490a4959e61159448aceb133421096750b0159de2e685feaceb) (q (ReplayFast.packedGroup 6 0x51828bfd17f241d1d2e1da86d50e9522a61ca932c834b05d41d181a48a6707fc2a697d9115214cac12c19b290f521cb5496f516695ef61f381e103d20f9415e83cf2f7a0f42aafc73507a5364e18a82fd1b2508ce08782130d5e044c40887c50466557a6d0c0331b414cde1079336b0470f2420058218c024ab2c0fc5990b261802c0ec3c92661525606d8209017a5252c0dd3eb05f51bde1d380ac8deb214c2a8871b02ea274c1d1946d0e9247aca2286f50dee479ab41c20b2d05525e3568115292d60660c284f90a8154ce7f1900906c2407a07bc5b92a6503c607881cf01ed5f063d8886510ce23fc47397c10e2159463db84d92ca11d0e369862f0e85478e3d781770a9e478aa35c0d328d514d62bf88a90a69605e3e083fcb02b135499147ed8e4e1fb2c09c3c92fb555eeabd8108b0231f04aea580f8cb60b2297ac4df25ea480ac06c39d10815a3614b80912d19476e1a691daaa1b198c3db939709be54329f0c7b7272e137c9f052d183f64b42c05c5ef04c90b9e08b82e68c37126430d84a0a27316b42d485af227117f62cb85910bf960265cb81c0b00f49fc350580585fa31f2a31c2130092518ac01c02f032e02a2ac4c15507d21e9419b83832b115916335964486471ecc2f98345045602acae788fb039a0c8ab81d7031e62066c7a25801a60e5222bffc21501061f12960c21325815ff62bb97e4adfb124c35256358f3e1e3435084850d4d218e3d7834912222194b1a886289eb1ab427a4841867e0b8438d86d52dfa210418857fb8f821a82b7ec84710a65bf2bfcc55103fe4fa2bfbd39723ba5c42bfad27f0d4d5f962e88428a5df157c233418983124bba262c5710ada15cc2628d1ead070f1c9984d7784220fea697c46125891316b41856f0ada15c469784610ade15b42b88d2f098a132c2828d76ad0715c42b6856f0ab234ba9c8d3a30e154bbe0c28024a483079c2a34dfb841a5c8a65cc4c109861e4c65c4d778a7e15043c992409a43062c9c8455b8ab6539a262c5710ada132c73085731a3e1314636856f1a5e34846bb96831032130406e80e101ca2b4421784dd0b2e1744699855926664bbc677829f0d3e37ec3288281184d5a0e2b8856d0ae6347c2b78d2f143e1e4c33a84f72d051cb6394872d0b45599633888189cc315cc2b88d9d08c215b468f4e538f7a59926dec5af2b5136762b8856f0ada34ba6b4d6590bf617442634d219b7a14446b48e3d1a4214642818dc31d421ab4277889511de52ac2228e5302da35d2690ce3d1a421a1439d97e91162236474085829ad3398471e8d21087e1a142d38e6f0e765f9473284451b3a35a2740c2a122f53986bfa8e3d1a4210fc21c8e611d0a55fc74057f5887e10e42888e60afe700fc06457f19106117a6dec43f1c19348621f8d211c1936762b785710ada53e42308d2e9a4338d4249848f08f238f4265856f0ada14642818d21112e13bc6ce8ea11d2636f474497ef8332221c6bfc8b10aa934862b9856f0ada221445797ef1b3e36646bf855508b2117c0cd807d1b06364415b94231b8a13149998d20afdf22bc442856f0ada3a2474b97e11b695fb644d88f688bf15cc2b780870c2a117abf5c5710ada33bc61383a11a6d52ae18694aaafcb1834bf391710c655f76bf397dd2fd13a062818e809aef106c6bb47f985521fe2744c5730ade5f92739cd9d0a0e35fa713d7e91c4d13be2b785710d5a13ba6bbc58f0b6e39cc220843f086635dca548e889ce716dc2c78e730872111473094a91ad155fe2b785710d5a5fa4abf84eeafd315bc2b697e8916722cc2a957e98e76154abf3c5730ade183422b57e5810a1162bf1c19909e255fc2aa57e183321552278c56f0ae2045427857df88b25f763e388ac85cf1ad4173577f8ad65dfabedc7bf07f91176306845ca2f701148bd539fac564e7c29557d98f6e15fa9c4d3110b1e4d6297bc21525ed375601c80531ba9450611482daa00719049c450018f725ee2129d14104a53b768009003087a3b72bebc1992a85501e1bd9406afa319cc8c297d105ad5f562cb85910c015f4e9f582f48d871b0c35f87a4afa3037c14e57cf855e5f3613b918a8d73174c12846b78d721adc3d257cb84e24a02be4c1fb076e028c0d256638e52598a0a3c727071904fe09f8147252d5f1e100839307e55f162d885faa73b1ee410284d92739516e100945aab935724b89545ba8b603d29cbc7b7272d5f0e3d884df272e22ec45e88ff11ce1c24be0c77f0d194e5e1019396af7f160c98380a6af7b1d8c0e157bb89fa151a45ac5af116a1abc94d57b98cc60344970461b8c3611b2bdbc4292d665ed62ec87a4af6756642fd57b1a7ca53ec3b257af81da3d5abd6c275243942e6356800c9e033c0485c57ab886e414abd4d02b2f4f40bc39d9030af4b2cac16d867d2d655e8e0a0813b07d64a5c0fb817d27695e86012929700a60b6abcfc5ed17294c061009300af3b104c207849eaf3708041f957878bda198cbc39468905f198c165882f2e271ec4b8957998cb2127a8c7d18f27515e5e0aa816eaf2b0e94056579391265892bc8d78509815e3e2f68710abbf1bc4aef578d8b325a42bc5c58f0b2e1962bc4c07b009e0154263546b89ae51aabc3d5c90d195e162178059103151f660a8bf128fa3002bc1c05500f55e0682684431de55dfe1e686570ed9) (ReplayFast.packedGroup 6 0x4d345528226a69b0e3c49c893b108224da891d7c7129256344a385ed127e133c20884e9224610844a052b5925e61ec4a14647a232191c90592b4a64b4c9451887b714694c963d887b3145d4ad695a835b264928b62ca859f081e104c1e38a2ca56b4c94c3d83eb0b420074010859f0b364d3433987c12d06455c14e87332fa20b64128832d25694d36be39295081e104c0639864a64b082c1fd820b29ae16842ca859f081e104c20a83c70dd21494516c1bb2f310f2e10583cb24a5201695682712fa1191e88c98770042005c06493252f8e4dec516809d081e104c323934d100a4f5c32b84e9092d4f5ec488a32a69b4464c3b8021002e03249bd8a2d2f8e627c40284e920e1191ebe3989f154a4fa43235325b12a0ad49eb48058b2a166c3e086513041191e0fd8647034a27cca0d89ec8c8f07ec40291ed22ce22e49918647142928b6552809d2f8e627cc508a2d264a5de44fc5325a64622e48f69565288a55acc3f4a2daf8e627c47481fb264a4d341cd8a2d0a9a55ac40091ed10a622e49fc857f0f66279a516c413082a5de4516933f0f0e14fa9a6d34d0a9a2764a7389c6a69b4d34ab2c38f26594d360ba81fb2aca47b445c857f0f4e4cfa992c175054210149a683a32646216c4019325042a19a2c50c8e903f62a9404e89f313c65de4519934d034a2004429937d05c22722c4fc40f0826132c24b8651313a28bc26b8a14b13b135426f8a16a6f7008400b987701924dec55288e912ba257c4b7977912e260344ad537baf8e258c010801730ee03242ca840f0b36104c9bd849709d21f04c10537b813a18ac328896b26f625a2c3bd87731354f5e209841527ae14fc0f3879305b1626e2ca801704496256209841527ae14fc0ed8787080162462a68a2cb11f1fbc07a588b8042167c3c98727053a0b62169c023003a00842cf859b2fa20a740c6825125e2077c0fa81ed08060cb416954e788261054a73587f93e205c49eb5877881e104c24f987f272616542cf9876b0ff61fc4748aa531165e7432889e513ea28dc4e7980d1469623699188030cd1622e32b979cb0ff5f1c340840f08266192c3bc6592d571efc99f54058f7e0efcb33924aa69b2a949a653e9a7d2153c2a88a26a7d325a42a58966a69b23a49a6895b12be2574c06896ea69b15444f989e3139260345185119a23219ccc45488da69a223447c53398de227f2894c27f10b54466c45893d2f8e27ec2078413082a281410184d52d564ce424f809d2232264c06389612252283cc3f8551117247b40d29894a253104c20a91290a9a623288cd88b140a104c20796ab127a5f1c4fd84d52672127c01080170542032488c8a0f0f7a5f1c4fd84d5081e10540a192ad141a14942f087b32c7e1b2c45d89fd11fe51a2894c4d50406623c2bd5119b0f627fc04e97c713f6135410180d3081e10543d6987f0a961c64b0c88bd00c6459c88c989130ee4fa40dd86cb0a4944662078411225210dc88c5339840618ac328864d1326283c3d6987f117223d499c896130f627fc2a59404a673154499c587fa6465144c3f5899b0f627faa02d4050766270299cc2030f5a15fc45c91ed082610541db97c922b24ce40b889ff0e2a151ab55c5672d556246154944cad571524c4889612f8e27ec49e8a0509aa103c208989900c601a44bd94410aca283cb55827f04da0b5ab55c5a10b2a1cd442d89eb05121ba4b558ff6b133281449e82032f8e27ec26a8961262a4c8cc4bc565141d62564f58d2113fe2704c49d6ab112162464b097c713f624f450284d50406264c0518a0d0f6615fcc47c8bd22ce5132c46d4e713fd622e50397c713f624f4502983f13f9622610180f5310f459c45e93968e930e8c3a4588593fe156e20984150ab5620e2b0987aaf8f19f4be3588193d61c6469089feb0ff27fcc3d89608eeb10843ba9382af8f104420980e7099147763dd944f23ba5f1ac3ec671098161ee0c093d6b0f310f48845877881e104486990df086e3c22c3ac4e109814eb6a2693ad23811dbe073876ea293452494f5873899618ac24b41a382ea07fc3d99581117622dc45c88ff10a647b48ec81a305fe61c61839434b0df2da45b9834916c561b6103942cad530ebca43548da90e5aa4a46586b841e1f04c34c3570805619e2708430b0cb13a424c58638aca1492c30c4db30bf0d24aeb52a787824a9ac2ec5d929510c8e3798322b0b72bb457c980d15d561660ff854d250d57b62f995ec89cb0374272810aa67315440ff93388c33025c23645398a72149230bc6170c321e92c23d8470801610e3399842b0af0eac529467b8f12100a30ec67b0b46187416c58558f0e1b2273cc5911cf10fe6a0383f90f49614e3b084a0a47f0f1c91f585189be200ac27c3b519d96136157923cb09709d4a3b58498b2e11b2c16c59d3059611e0ef82dab08b1944ba858438f7a1a9aa64ca5f0686296a8bac36129920a1a41cd4af22ea20e2c20c0dd0ce2139440c583f81a64c14c1ed403272d60ee0ff854d0afd60e61a28c7ea8631364b1588bb10fe1364a18563f840658fac1bc64d306b1ef4956583387c21bcc464463782aa18da89ec38f227a48e2413c827246960c68458f57054e3fdac17c20f2f2d59462f69650b05b0a348e6582b896210c2c14c5990b2617eac13c23d05b54ca699480f0af1f1bc4bc7532d86b6))))) (q (q (q (ReplayFast.packedGroup 6 0x944ae282db0f164804aea82b502da473a253c0db267e4cb49bc878b056a4c9a169c0bb04c60b4c2ad93ff077e00842cf9577053a4c9c3cf80db27421efcaea821107d6008c2cd818d03ee4cfc31d42d3b10a02ec4b08a0503fe0b4c31597c713f6098c06d84a7099a193450386612e9a25ec24a9378894f02ec4b08a0505a65f1c4fd82630a9a07fc315840f082213342bd88bd11ce193450386610f6e1a1c25385332212179e21089fc8a6715342088443086a01e478f42d385a6264c05d8961140a07fc20784130aca5e74a738497013a27fc265854d02ee58dc1d889c0894f281c4bd85f10d190b4e131840f082602fc15bc565093d02ee13180bb05ca02ec32b82d28177098c15b82d326b6132cbe389fb141e129c5038661310627fc05d862b140a152caaa40bb84c60b4c05d85672f39129ea4a826285cb103c20980bd0ad6127a169d29504c6036c05e9378856f168401185950042167c207841524160b4c15b82e505ee14cc14e86e926364c9c3c584a7253d0b9615b82d3241616842ca80210b3e103c20a88e90dd20b941de829d2636129e516852485cb036c01082b7288e082400e859f0b3610041fd878b29b24c9c299829c856f166c91f8357056d0b4e2ca801705ca036c2d080230042167c2cd82f7056e511c299829d264e1e2caea929f1d4606fc8e742b781b65df4b5b923f0f163a8c16d4263a232129c13182b70ace0b4a299c3bd22910b4ec4d835b0c8e0b4c4b597c712c6135c4ad85490b2a005c29989713026089a299c969041e0fec4b7838f067e5932169c31305a614cc9c9894e8a671f04339859f04165a0c8ab94d72fa249a41388dcd10090b4e3e0801d0b3e166c12a8251213200742cd825504a2461432397c712c6256c4b484d512d2077c998838f29ae0ce42a4896f2c9a25c4bbc82d2856f098c88c84a70c8e152415b85330bd6179a33dc32d04a117ae2ca8017044e16840118aa505f217acb4186f50cf60d5c4f246f586ae278a33dd203117223d41ab89e913b6279c38d839d248517ae17089b88bcf48fc49f45338b2a005c4ae82e591d2089215bc7bf24162574107986884c7446425382630a662a9432397c7056e034c50d89ed05ca270cc068a18856f5f1c2998aa50c8e152415b82e58a92168401182f905c227744f389e91372276c3d486d50e360e8c3a38917117e15644f0956713c50b86107835702aa19ec19942b7af8e0b94552801d0b36104c20a831307c20b840b8817702ea27c44fc89ed0a8e1c543c38793137627dc99f929d076a1ea43799243067e1b541288913121a0b5c47f88c7056e1c2c33085e1255a27d2172c56d0ae62852170caa503f65f1c2f388c305c205344f78a2507460b9442089c3302a2722172ca31302a2862170c90707c21f4c0ec8801109a216417089f9137627dc19f86f32be90b8617089d914720cfcafb42e192320f84be382c3080a1c6c1d181a513a64df417082e5138602b43d486f30e9247ac466866723cd179e1f08aa503f65f1c3ff814d3136289450f9393313a271440189ee8a67191c0fd97c70b4216542cf859b0a6626544d0857301a6179c474898f07c2266c26a9323116e17ac3e9814d132d17ae209841502ee05d44cc8d211321179e3238533134216842ca859f0b36266c4b997c7132a034c0fd84d5264622f48b3934a8a674a549c986470146063c0108017019207ec2a497c70b2a167c32c85331eaa18c450d80d309ae03cc8b388bd240628ca299c0a3142e28dca0d8a2e84c7446425386f50c8e063c16987bf2f8e4cfc3df929d0e6a15241c783bf04c6157cc4e8533133a28a450b80a3289a4b7cab545338ada07ec20287b72716480c4938995133226444b988b701a61984ab681770e3e0f7c463868b0bd6179c44685330d625b52131c1fb0b4216542cf859b133628544f98a2f0146034c26b817504c524c63df92be85a700842cf82d329ae605c0ef83bf053a4bc2169c7bf0b42008c010859f05a623a417b9405053a2014978876325f50b4e3df80210b3e104c20a893108020efc3a9829d05a6490497849318ce60fac0ef81e3311646143d2832d24d11bd6bbc91188c8f25142a48647125e07fc37a89470f8224fc552893b1262426c89192ad0bc2484c4a6981306722504b6f8948a4271f0484d8aa51276200c49b512383fe18ac32794391299426e2659212927f005c2ca822692730efc9e246f58dea2522498c413082a1c5438d871f129a250c3df83c92cce151a37ad09b12760f7c3db85490c8e24bc0ff97c7127e134c2bf88b911ea47b445f88b70cc215cc1618405224624c447489390dea1bcc4a688c90abe1c7c4a1509b8f6e1524323892f03fe5f1c49f84d30afe22fc33085732136448c49888e9306624e2891c5ef2a29426e20a84131a42250c38c85651299191ebe3893f0ae6152420984150c8e24e41f089490f661bcc84d89470cc2134c89188b7118e1c54a6f89430e3215ac4a651238f6615e284dc7c12416455c94f934d12994266b4191572fa1191e4a4893712821bc43d988e912625f1c49f834b30d6251c26985ef2a8215e2253d1190c8e448cc35893926f625243799123128a1eccbe3893f0ae6168401184110826482ca73892f128615349ab838f2bba0efc49b893b05c2510c84c84a721354dee89187c1253a25344a48595002e) (ReplayFast.packedGroup 6 0x592c887890512ae132c369c8bf028659ec2bc46b18daa1ea41d486b12f8e26ac4d9967d28691ac63588995143e2854afa8905120e229443595df039a51ba358c3a9081e104c10295d92bae218c2a498728ccf26d451897c7003a590450c44af8b42008c19c8667136a00741a3833b130a12bc4f34667867216840118349067e007413189a50a4f0b8496e9460895724fc2d085950dd2008c05687a9138a27244c789a32f8e00744e18205099a160445d88a1270626e42558339069a12bc4bc44abaf8e270c210801d040a1ea42668581116e222c45d88a12bbe075c2559383137227942b889ef1226231c3338527118621ac47f89290542104448892792b9e1ac41cb86d30be626eca5d897905120d647fc498f938a15c44e489ef13ca1ea4489898f12b615440ff89c10afa270c45b88c70cc614cc4e749ef8826105438d8719137634844e349eb8822198c33589cf1bc2270a4f2c6f11389263e0a1840f082a263a4f1c5950b3618049c985fa93c3103c20a81670a49277633197148d0f132c26686871435276e03c9284938319acb3a494d83fe1bc420884132bc25b6cb6f8a1b129a132cb6349a9840a578cb6f86f313bd266603c84e71e2126563788a1e8c8f252450c80d10c8d264e207841108263c6a05dc411082602ea48cc0d301a224624c8c3a32515263e2b385248d631ac4366870c92f717b44f24973a416098a4b5c263041e00744da85a100462614949896b13ce05541ab83312bba494a4b5c33d2cf125862a681ff0f5a590a4aec0c7132d253e06e84c887bb0f741f1801d136524f6210939a9277289c69089f292571ee434649278cc2198c48cca152f8e26ca48bc35705ed19de33b979a92270f741f1801d134524360f587a4902b0c5440a82e688ab204c22a483b854224fa40ac83b102a1152446d72d11b121060bf8384900b5aa4a464801a34a14fa3ffc14909be4e3a3eec7dd0fb201aa3f3c7ad2c751dd605f82268ee7153ca5346f586b20bda332c6630cc22864323d7c7136918ee29794a688ab172cb7b414b8f221d9a077c343067602b2032c2030f76136c2c088bd22ce22ec47f97c70ca20194033814b255a17843b98a1908aa034c04e80ee88ab103c209849f147215ac056962712dd052e3de863a80cf019433986512f8e080c3dd8581117a459c0a580ef013a019c2f086a10f121ef4ae689e880cf1eec2c088bb10fe11340338a1925da288a033c65100cd052e33997c70196034cc1389dc80cf103c209849f0a92019c512856b138a58844b240678842542cb6f40658ca25f1c10187bb0b0222ec47f806700ca18ec3de855b255a178432385e70f7610144f389dd125627844ef82030b0222dc44588bb11fe228443f84212c4a577ca34852702963c4c22386650cce16bc27684548c8f19443de92ad0bc25f1c3dd877314321dd4511463baf8e286c2f389e90eea28922f3c5a100460d64257c23d192e49f414482f885cb15242a8854b25690b4e051932084c7098c5079885003a26a416989fb140a0b944b081ff095e132c2a6857b116e222c2f3939a85a712bc27182d285cb12bc16982e509c627ea172c263141e0b4c172922313d50b9600e89a901aa19ac1318a0f095e132c50282d309ce0b94503862b0cae1edc4c9828119620b22257ca0508220b4c20996c713f6133400e89a901aa19ac1318a0f0ab618ec4ff89610a9a07fc2bd88b71116179c257463b8ab60084207856b017a186a169ca0504c6283c37a94e713fe18ec04e801d05a6281c4d4893d01a200842cf82030c8e55d4079854d0fce25848f980c7241e0a6c4c982810ffd1bd631d809d05a6281c49e801d13521524aba8a048c77281431d86f48fff4fdc4f546f5927a191c101801d13520b4c50386632f3a18ac1fb463b84c6625a169c263141e19343de893d081e104c2b294e72f3a125c4ff809d140a132c270820313f60b4c4b081770a9a58dc1c7876b0e4e27ac1cd89c085a7027449e8263141e00744d480210b3e031c14d899327ee4eb414089ea84c7098c169863a8a67138434342d3940a0b4c4b085490a966262131c2630c56281420784130996191c49e85330935191e26584df09aa281c34389fa8c770b4c4b0856704c618ac50287ad003a26a4bce809d0a6624f4068857f8406505c2bf453385a602f44b04263940a0b4c4b08533003a26a41f182630c76191cc3d89ff0a961bd499c8a0c8e8f050c29246f58f5a15b446488bf0af118ee31d8a07140a132cb4386878822104cc3e463b8c76191e169856712c118ee3408a0505a62584c3d89ff0a9618ec323873505a62584502987b13fe152c10487ad0a6616542cf840f082602f424f8659248e27ac4e08579073a4b62323c4110826132c26996c713f518ee00e89a90cc624f42f5c20309be1a2a169c2d3140914ce20984150e366202169c263141a1ea499c801d13520f8c20984150ada07fc2a8857d116e22fc464946d3101098e00e89a90822104c32d86630cd6281cc3a89fa8177138cb63401d84c600744e08263003a5f1c4fd8a05099a098c05d82d3003a258420a84130a6634844ff8a0f31262812299c26301760b4c00e89eb141e2584be389fb0042167c2078413140a200c26584d3140e4c6c14e86512e01129e4af8971301a257200ec5a1004624fc55282f901b600742cd82e1094e)) (q (ReplayFast.packedGroup 6 0x8e191801703421014172855b143a1ecc106802306b201e4bcb812b028625944e281ff02ee15349439621071e494c131402392fa008c2028413869a5dba011c20d0b42008c00e82632aee0b8435882f88647005c0d0840505ca277c37984130a6215e420a807912fa17cc19183451356578c00e441585ca005c0d089df080a129c20985310af2103c20884151e2115e650884051282080c98a963e8a631014298441380c6005c4ef81a105ca103c20884a71e22104c298d7c713560c8c4be852b2d56098a295c3432edd129e2f089e304c60d0c4d4441380c6005c0d082e5081e104c20a894109d201a42b2864d12fa127c9c989c504c6589c19f962d12ba259220ac0170de60b942ad8a1d0342103c20884e7144256342f68565224e27142a6833f12ca578c4b943dd8be60d14b6d41a1802e287a05dc569078a15e200bc2e507ba1ef400b80bb128a06842d085950b3e166c41d899b0c9e17944e484a704c65e7404e8415071e0e443b5872713e5129e107981c882b251448c82630f6a4dba1eec4a705ca005c5178927264a02ec4a281a107ba156c51386f10ae2103c20a85ed09d21594be389b31392519cbc3918111ca1b2c38a871f11fe14944f9978f02c20d2413196e10d61129e1728017145e249c99280bb128a06841ee855b144e1bc42b88413082a56342f69131226a14c48c041a185ca068426e8a2e8343132c253401781760b9400b84cb09b613642538946802f165400b8dd90f6602ec172855b081e104c29589431266159432b849f126e0274063892f03fe05dc2a68ddf2386068418792788a571ecca2588bd11ce0b9420784130aca1a1c24f809d0a551a1e31586570c9a2674333c5ed0d1114ae1728565040602ec2ad8021002e199c06486570a55199e17286d3018e1b2c4c692790e120ce41e582628a57008400b80c904061ecca2588c310d6199c19c981304c60d24295895a8ccf1ecc93c86cb0eda0e3c1e483f104c514ae3d9944b117a459c45d88ff1142080c19c852b1bbe271c1a4981304c514ae378838f0eda03cc07886cb03ae51a421e852a81770b9420884130176132cb6384a70cce133426c8a168ccf28542678a2e817702ec333868713920d24378840f082225a4b6985e10bda17cc517899912fd1a1e1728595002e098cabb82268ccf02ec17286d30d9627244b986f10f6a0d2438689051206224c4738667145e249cb8946678826610450a8421273652544d940bb85ca1ecc05d82052dd222ec45b88a111fe222c343870912b6199c36989a30d965f1c06d946924f2270c2f983432c4a25e44dc865b304d1c263d996e9118621ac102834907e91b4e2078415028615a429246878f665ba4461886b0ab61a1cb7689c68d0f1eccb7488b7111622ec450854d2c42199c4d197c71386589433089cf09ce129a333c2050f6610444f589c113863784b8a89ce81771ecc10686f105ca156c00e82632aee1ac4333920b0176271c4ad89bb134627ac96340bb8cce1ecc37885710176259c4aa895f12ae05e438f839905020dbc42a88cb0cb619ac343896281771ecc0ff86d3034626b44e080bb1425068e1cd854d03451b4e0ff89a7138202ec4f646b18b42008c2cf83bf2cd6245c92946878822104c4a7466787be0f8c4d341a18f66560445c91ed03fe15340bb8ddf061206822f2c56505c915e63de872727e5149e3d89786895710d47c344a7881e104c3268565092d0b9617289d9147216842ca86e90956129c19c833f13d2149c41d89a0895f080c9f044a7944a1bc4207841514661ecc25384af129a1c444b886d3120912be2f985ed130e4e4c51b44ab93b2098c1a487b5144a1bc420784111466081425395d72dd249e4ae783a711760c3c18285f312e221249d48987028627a41ac8f9f1f41129e34384d9146d0b962d085950dd224fc25584af0cce0b942538a230df21d1c4f388291456152c2bc8263075249ba253c6f10de6277c20284a7118621ac29982630af30d5c293453387520d2443644058822104c26584db099a2504b638a1085cb24fc25584af0cce1eb42d085950dd2101436a86b1120a23f445f88f5094e132c29984db081e10441729283221e278c131453389961eb4207841108265b1c05f9701093218ac32885490ace1d2c5a744a78f5a103c20a96e90af24c8cb1f82630a920b9429289e1028635dc29383bb094d101625584af0cce1eb45118747080a19ac06a888e880b12ac25786670e8e16842ca86e90e1222f44739167125a24443d6856d080a286405d89490c8e080c2f28533146920a620984151a42620c4fb880312dd17968f983e30cc6483ca339471118e51b407992350c1e17a42f2871710511d1e20884130996136c3a347098f5a104420987088e8f13343a38948922324fc25584af0cce1eb42d085950dd2104420988b711f61ac4384d44b12921c2426584cd0e8f5b1c50c47098f5a103c20a8579264615243a3896e8d631b54afa870906720d2419f8263041e535c4bd85278b42008c293466787c628c450f89950f521b542b886b10cce23ecafa870906920d2c2f6826312fe4e4c51746b19462165400b8411124e19ac5178a151bc22514b78826327260892333c413082a231ca368719127512be255893f0b421654374840f0822105425786670f521b54358801d04c626ac4d989e3286a) (q (ReplayFast.packedGroup 6 0x28a42df8225144e00541ae83372d025154a954a2983961e6c0f88a291cfe28c419b835c946717b42f88af6946315242ba91e1243a1492517c5a92b5528b66d091a6945739ec75897531d35072e0e58a298b6e15242ba8577243a0894009803f0c36180cbea86992839072e90e8a2702da072a513d21d0a9215d42bb8221043e485ca0f41cb9c6207d42bb8a27039613a45658dbf1cd5072e05f81ca944f1e7c3c69506944b2b2c70f49d793ae04c2511c0d30cc218c4955461d840a1bc430e4a21abd6111a50fc01900f526d650b8cc08a732f5c36a8bd48a6f14dc29c464b8c96261c4da86a50bee26924e8c7bd13a114a637c8528943b05b4baa48ef8d5e16ac39e860f0dc223bc8be810f22e9039607080e51329286e1869496943316bc39d91ab121d285e593854f196928560519418942706045084781917a459c8af431f8f020c7a33bc20102ee19da508c0c72c29283e19f9650941b080c0794a0781a2279a404c1fb10112816a589171294d27fe43488bf272d27f68f697c893f7017479049f98a9e45624fbc349040215f24fac0a326dd082610480bd0ace27ce4d681c293e30264313829a93df081c93381c093db08a492d85d3027127ae07280248abb15740c088ca93d305dc0ff853493cf137c10192d493cb1a1481c437d86fa0f4a44dc89b11b5278e6218c9b18fe591464e49e199fa319466696451a09277e5898b2f167e59145a047f18fe25c4a4ecc3cd0391273e157917a8bab1754bda49c99026562c3e282c3299d271e1d992428c3b0d24b7d946e802f005c30e49c5802e4f624e1c01730591cb600b872c9377005cc034189802e06224dcc017301126d600b97f49367005cbd0413f802e04fa4d6c017172d26ae00b8de69353005cbd149a7802e4e924d2c0172005268e00b97369343005cb584675802e19d24cfc0172b1d267600b93fa9337005c65f4999802e51724cbc0172769265600b94109327005c56f498f802e499201bc017006d263600b9298930f005c93f4985802e4732390c0170e4125fe00b916492fb005c8b1406f802e01ba012c0170049168e00b85a292f717b4a3449798e76160a4b9c6ad235a3abc73649718dda204241fc1130d5e20fa4b7c7930d4d24360f4890c924b07fc49247e783fe1f9a38fc7af0e3d24ae331892a87bb1bcc1ee480587da20124b5d48f2f7925a61d791e292cf1ec4bc749658e4a581a4b1c2052fed24be1009000859f0b3c497495f8f765ba24aec7252c9d256e1ab982e92af0804b88495584d64e220c2c1852f75253e3dd9762929b1564b314949898a36e24a3c4c51c3925162628e689287131474f4941898a366a49fc4c51d2124ee2628e9c926f005c94b493384065862492c7ad1249210e19f8842925f18848d9492d8df65ab2494c7b52241249e15a960e92330f84a0a42ef8df60bba48bc3912de9175e2eb92b0922716b431948f981ba20622adc7b70ab50db62a688f8863f21848f9886907c6034410087d5063e0762141c36d05060dba488c1810aba4d02465c20727b9231e018948885070a0c18e488f8bde1a3242ac2d50f16077c201483b828e0f3a414c0d328b51d2e2a880b68e8f0d342f7857c8e3f0e5cbcd471182fe5852369c4db2edd1ac63d586310e890b4e169944e81571ecc0554687806616bca3f466587120e143128dec8c8f0374a4f45e99656179ec2e91d48bcb00ec03d45a1ae064a3a2cfc3a3194d166e7b290ed03323eaa2cac1ff03fa07ec55f457d8f724c2a2bcc5791e0610f486a4579886e10d4785455b8406137c9e345318cd64d1a253c7bb2ed9105634c94408823122c0e0440f899213a2202c5cb022a4b021e5c7c7295d0c8e3c9876885cb110c80242d3a2d222aa131c7ad0af9068610783570f7e0efc1ff40bb8bda5432033c86f234d01965ff81348047081c0e04021875202b200ecf151e3e10d47954017802e0b942ad8a2b14621d1c010801d04c626d410780ad00462524abb920b133e1ac44b789f703fe05dc2a683b10e3e0a04902857a80470b9401082630f7e083c00b801d136a28c40119393304628d4257899e8047005c010801d136a03441728a31040602b43a38a23130a25ac034988f1099008600b82e514621d1c2d085950b3e166c3dd96e9117a459c011910500ce252403287bd0c9e00844c2860100d24ab445589b480cb005c033894900460b9451887470f765ba445e88e722ce08145118735146a5634332983f2e1a1a3432385e901ea03cc8b98063087a264a010c01700ce25241728a310e8e1eecb7488c310d63efc1c7859f0b2a16842cd8023220a22f48b387350042193c03289b52b3a0274160829f015a02ec1d3896e80cf167c2ca85a1002e166c011910514621d1c3dd96e9117622841028a23081e10440d0898500f2019ca2089b50bf627046f08a188343005c51887bb0e8e5ba4461886b040a0fd41a380ac80cf5f1c2f380668047005c51887470f765ba4461886b040a008c1f9406794324e0c4f34023af2a005e19180170342101401189412c7e230c43582e5040622f48b382d323b625f41ac815506261cd41e58207028605bc4e28063069258b44559711132e26ac0338a208797005c0d0840500462504b1f82e50646080c45e916705a6156c50e89650a9a58844e242d3803a098c4d5835730260f2c4cb82d312c9) (ReplayFast.packedGroup 6 0x1ad635684048d3f4bfc08345759aaa383a174c6b505d112960bb985888731abc18a95b3230652aa083c107027238a428a9262820f041c13b84391abe38c221cce0f020e09dc51441f185624c746f64107820e4874707410783e2041c71881391c52122c6df41eb8562485a083c1f11c62041c2218d50820f07c40838e31087221e43fe81ea88fb1ab46f944398886489c6bd41eb83e236dc0f58115006617f409a41eb827238a42808e22820f07c46db8e31087204e4714950124d6123c6c481070a26140422181ea83eb045451641eb9ace35f46b994e903c74844517410783c607ac0e08577027238a423e8e3103ea362472c8d6b1cce065c24481071cd603b451d8a4904b61294aa844018c7e1a920f8c5b7044a0044578803f002a004c8c5921d08721e8c2008dad2a025f3c5ff85fd054215d42bb86032faa607c340846d09fe28ac0f882f72ab628b470741f1867207c43cd968506ae0d7c3b18e8d1b2e1a7c73144018f1a078c20085b7044a00fc21c81eb0f4600548c5921d0f2a07c43cd857506ba0cdc8f0981f05f20e2c1598e091b5a383c71b8d892b96388a3b1c5fd0aee1d8c3cf8c9d0842326a3cfc1391b751d8e2fe85771952108465745fd8bfa04e42b38e288d3f20846fa45fd972e33f409c8e2903ea078c2bb869f1c6205b4be68d5505420af415d81050bfa13a43408471172e10e46588e371c3253d470745fd972e09dc2db8225002633f4be682bb057a1e7c3c685750aee1a942fe93628d3f33f45cb81391c521a7c3b182bd2a0228961ad83d88d3f1e7c6b1878d0bc21a7c5cb81f503c6289cb068a24944f358c67e82bb0f3e1e342f0869f03ea078c0858a269ac735b42f08b970f3e1e34350816d1ac535b609c84891c51358e09c8e2903ea078c2bb95c709d1355609c85111c5133f667e8d55061e38225cbcb971c09358600f829c9ab309f490e4d559b5a2e5c21c8e04972f2b7c19c81f1172e35526abc011049d35566db830d19fb38fc5ffc1390a2638a256fc1390a2a38a2525cc9f1942152c65341399496145c09c8e0e94972b7c71f8a4b1b6e52e47184139827200cc5258db68273292c7188ddb149636dc73f8e310b52106443c87fd082e04e42a4822917fe1494a8f92632a6e33f421a8e4499fb04e4089813505fe0c1c72b4bff82721e6c0f88335149636dc71885a9083221e43fe8bff19fa06640cd8d551aae044c09a843505fe358ca9b8e509aaf3904a9e8d8c9aab16fc09c879b03e20cd4525879f03d615dc35e82f705ea005400d923d0856177c2d1829128ae4c2267ec1310222044c08a94ef22a2391a5ffca4b17fe36da65fc11329fd2ffe0f181f100c604e4095816e949704e40f881e3149614645a04b3f8f8e22546eb4a17942e15442a58b249497383c5ff816517fe146c59f8cbf17fe348459f8a4b086e355a525ccfd17fe146c59f85490f2a1e342bb8a4b071e1cfc3b48cb3084232b2525cb3f0b965ff452585b717fe4f7c2838b3f29fa0aec15784371ae635ec6a88d590d5a39c267ecadf17fe141c59f8cfd061635546b98d670b6e4f7c69086ad29fa0aec1578d571af635446ac85cb1ce1355621b8b3e9a4316dc13691fc99fb2ffc28d8b3f197f10dc6be4cb1996200cc0168d54996336bc0158d6a97ff04e40f88b9783c62d0697f816e967f5ff409c8e511cc62cfc28d85051b663a0c0198115168221e43fe813502620c240cc8e5b2a7a365a5a0d7fd1b6600cc09c890f1d1a498c8fc82790ca2180a59fd7fd1cc604e472885491d1e2cfc2928db32a3e0c346d38e44967f16bc2db97fd0a0e3a0c3568b3f1682106450c88751d1a237ca7e972b0e7e396a5a0d7fd005a35b259fc1391ca20c2c9ef8e5b24420abca7e8d971bea39f47464af18aee493a56fc1391c0927b624396fc8bff174c2ff4439a4ee39fa0e5d53108d904e60b681cb045227b47188dd302722b7c281843d039608a46e98ea51afa35cc2d386ad15e2354421c8d71090a11bc6bd955d1add2bc624384391ae12b7e0e5822913da38c46e9843d086a35aa4f6c1cb0f4709c42db9280827308a43d187950f1a27b409c82712619292e6b384371cb528e62a58af0946f21dc5174a278aee289a51acbf917f6152c600445d88ba002c27a461b8dc2162c46741cb839609dc13a8d810426186c5148a37146a38c245ac307116928960868577144928de73f85490a4a547c7188ea51b6e1e7c3c68d7d1ad635842d38407006628bc48583070d5e21bc43a8d511432204446f8d7b0c0e1b842de82bf1d2928a6b1a81f503c615dc5148487021a2892514c1f503c615dc0828a2789d2289230dc1cb04ee36dc6c08e3104ea289c51485172a7a16fc1098ea50a9215d42bb8a351ad635442d48a2f10de21dc3e388950a0a28dc30d84a1002603da51bcd6b080e35cc08a8dd70dd235bc355952f08e620346ac860f1af528d62218e0e9463294c525854b149928a63c681cb04ee1e7c513875f0d42078c13a81f52a7a04142a485770a2e13a42504a2783961e340f184010a9207ac13b8e7f038a36dc71882750f2a145c5138a29071228c4c128d6708863962518c5bf0a921e7c3ca878d0f3615dc372876b0cae190c11385a3002210ac2ef4a298b7e15243ca878d2d021af417b876b002a195c1134a278f3650920e5c5490f2a07c43c6879b0396)))) (q (q (ReplayFast.packedGroup 6 0x4142908cfe3205e0a9c7a152058b7a48528aec333240a1e243cc915ca40b43441995201841e535a8fbd0d126ed478ebe691f92925475e4f88498a39f473c1ae46b9812a579a1fcc3eb07f2004c00c801f0d7227128e7d409230947363d9927b2895471e37f86c38d6e1b0a8e1c17f07a146fe2b291c4a367082ca6b51ab8c52168a8d2c98f24ad468e6d9937493474a04a29472f933a266495440b9817202bc4d1438d871a1cac39751918b661adc37451838b6e4f7a8b8d597244144565a48b1f067e2cba6a0c5b12f8a5e2c3ac875117fd2d466a085510a962d42884c5b7244142de1f387630f1a4422859d18323713c9e3c891709dff42cc77f8437216d35564be8f2686f30de46aa50afa15e1c1c88a517589c246fc1134b438aa22d0a1bdc62506f545c631490d0a2cb1cc4b0251638f7a1a828acc5b91cf219628a4c6530c86434289ac6b728193db60da8f6ca2632a6c36a8ac486f70dec14c512b82d6059c0e1512799421b5468a512383c207cc082496f8f0e25ba890c2970532004c2c882269edb4f7c0d48f6ca233041c217442da232089c00880152a6a10b288cc58f0b2652cc2164c89802200646448226a21f1e441bb83369d9b1d4c7664f73a1a21d8a4d9c01913653db62c785fc9d7b3db475e84431ee53c8610f822100223c827b7c15300c13db67b68f6f087a3aea886c1df03ce5492884c72b0b4526ce00889b29cd739ac68a51058de60cfca794933ac3624cc2a58d0ea1bb167414e46c38d86149286dd3270f165752397c72f0b453ec6922849e9ee33dc43838f6e9d9b1d6c3b14ec9890e59a2763cec71f663b3421b8fb49d8f3b1c22184351d913b1e763843d1f61434637e86fb0b45433e396909b83121512311c6230ec542663b1838d14521bfa1bcc37903ed3c161f587590c86194c36185a29d5f1d443ac876288773abc21d8f0508663c0a21dc43b0882433a802c9ab0ed53c8e77d909f086e428278cc1e103e60432770c10d03e65c8a674c51109392d1e5a3839f19d13b7e94d81369dbb44ac8868f19086a3c8a172cedd1dc20b9476f4ee1886a10dc77050038926120424688f920053c1e0ad816103ed15e62bc8f07219d400e2188f10956b2ad41d08ac4a003022c0644ff98812102c86d4fab8b7a555a790c58f04a119ee2ed867a9e373c8478d4fa184523744514832f0c2e168a7cfc2291ba207dc4bf82529e4f060c0fb49b3803626ca55dcf17099a2aea0dcc1e703be07120d7c1b9035e07da790c3ad30ad3c6e52383b715893c56adc83ab075a2be2789c18b23213c1e87084431e0903fe06d80ff24ba26cc0c18dae9d630bc42d14eafa1ba3c1c21b90d09d4b25f46b14ea38eaa1ada74fc4e108513a7626d8ca09327264c1c54e9b82d205740fb4e958bee16c434b879f0b453a464d681f69d1f04740124e8d89ce47dc2db96469d071cec3a090429cff013cb194e7da47652da73dc17f038539c639087649cd70cfc6664e69abca2fbc5f98a79868602b2268c4d114f1399e841906b1eaa37d483e4e638312150a077c0ef09b62ac272dc72d0a7d39663c487990d49395e1af91f09ca3066c3a08b2c8d6b102c35a4e47866a173c2fd44d1ace613446104a7994f229fa66ad02b03323d0a35ac0850c1a16ac35a466d8812103482c40ef9e2e2ac40778cd4880350943c486fb0b4619b42004e45a96e5ffc3ed4e4197f613345fa4e3f94520bda71bd1d50b9e1802718c4cf099a351a714c4cf169914f629e8e238c4611b270fc7410b0536fe6df8a709c3b5d3c1fa4e199c3234a42688adc9c33136cb6b4e0f810a066401780a929da04ca704c72d0a8922362d5873b111a25e2702c60d081616ac35691bd236d101620484049beb04540cc802f167e1fcc09b4de78d5a363a462c02f2a8516368f8933323c111762d5860d081614bc35688c50b1a221444c845c880b1ab42d58085005e18342024de187ca1f045244ddf8ec61d941f383d28413050c1044ddb830e37660c180249ba719c4b3b4bbfad2a134426d8bbe895b12b49914dcd82ae04a26dfcbfb07ba2fba6ddc6632e2536e626c895e9b6f136c2534db383be4eaa6d7c3e902aa07da6d6d5a1070d368607080d709d1366e3d9820300d257b26cbc20d01b607da6c6c293030e4ebc16c4d898b625d926c0c37323e135f649b82dc80b7016c02b81f69af700bc0cc91a2865b0c1cad9432b87ca0cb419583f91ae702540fb4d718e360e8cbfc4d6f81a619849704d6d841605fc1de81c09ad7421c8288443086a3bdc793905e93f72e6c5c380ad06862e2a083c10713f5175608385d49acf041cbe94617820e185a6b1c10730d90fe608383f89abf041ca704d55820e5a326a8c107303533f608395889963041cac34bff820e5eca4d4c10713512e5e08395e88d87041c36146b7820e1ada578c1072f6d094e083825295bf041c9754a49820e5662515c107238d28a608393ea944f041ca13491f820e50b23d2c107286500de08380368f3f041c92c4051820e01423cdc107123d1e56083925a8f1b041c8eb4119820e04623b1c1070f4907de08381f68d3f041c36195d08bfb041c4fd842c800b002c00280a48aef041c3a687550c86496c2d145758d0a46d2083c69f020d04e615091f8820f15d47188577020e53e421a8adf1b5a17f409c8e290a26140474781f51d05) (q (ReplayFast.packedGroup 6 0x194c2bb45758b4a15d221cc30d087127d61d589f493d315344f4520582aa5a128aec30511dd26a610389a8960345745804f0ba4763c2a8aec3a5253536ee26e8dba9b37136c6cd497b8f6225ea4e1c591138530863dc8c20a2a700c4aa34b3180862cc289bc2b12cfd449e0ff9232a0070acc7d54d8d81be36326cbc3eb1b2d3ac60ab935c92d7135c98b4729a9fa25aa0c2c72903093a361b98593055e1644b5a829c9c8308a489b4dfb8ae24c62671c02b28c5313e3d8943c984b1ec497c4827854e209a3a1c7b10e85308e20592f6984317c4bbd4c0da5d63072582cb05182d0e260c18388980f1b241954baba9ee47825cec01515bd0b4e26d82d2886710cc8134b2f893611b42ac84a0943f004c50f4af395e62cbc1d483af164d2db663096df18d1268e4d1860096d75aec5a44b31a59e553a597cca1076a2d12579cb591a2e0e9c660496fa24e345a431c2af2d2d0e261c4838a84f7048c0fb40ff84f603fa3cac6a92d9109ee97f827a8e5f2d241a28b2e8e1f3f1c12c903e8d53338466989df07461eb40ff8c571382338a33dd02d087e4082323cca1190a02b4b008b268c6f18dc3238ca10736339a323d57d074e324a31bcb452afa2cda2ebcb9d17ae2e4c5ea980d1755167e5ac8b31301a2cda273cc75189e31cc622980d18b113963d486d50e1513365c98bd7076a2bca1c4c2911d620e22240c59f19190fe648b984e80df0a3c1c482f100dd0fc62ce86251e321d8a195c987235503fe27380fe84f7139c13d40ffad4e03fa13dd37f01ff09ec27380ff041a3a3403c979702aa4aa408480d7007a1cbc08e832b22b909ee07f827b302237ec734427b89ce03fc13d80792552035c06c89951b650cae31f8e5926ed09ee273827b1bf603fc990820d07e20cac5b5427ba64237ec5b78dfb26422dd45b980ff30222da413d85e10e1e2d8a13dc27b00f2139c3519205021109ee27393211bf609ec5b580ff0657409c2668b6e84f71a8c106984109021392081c10301fa07da137d1fb04f903fe27380fe84233c2c96340ff84f6083407f826f04e20d64954810926a61a8c06d85d7200503fe13d820d07f208a46e882110ba61aa4995863724d24c6c33995a501165f5407f808c842309ec10683f904221ef4c21864684234c846fd8b751bf64c8410886a30c562da45b9886316c5084613d821107f209a419543f984523744029935300b50cae10891530f8209ec323867b263619cc06d92bb06560fe2323c2291ba24adc995896f0f2909ee9908dfb251a09ec323939306ae2d845b284e71bf64e4c990820d07e22dac5b7853116d9191e273934b041a09ec1f88339264237ec5b48b6b16de2dcc266976e87e31ef49a2427ba64237ec13d939316ea37ec9c9932122a62d8c5b9835716ca60345b383bd15ca0ce4b258b6e84f7139c10683391bf64d1c9a6827b06b2191c08485e118465b3c6068c07186e2fec60c8c210de61b541d4870b120a241c452886b07e20734aef8c26981b30345f98c1f2c9602f45814c0d840a39043878c0d184a1bcc26695e29c832fbc720960aa69b4d1c2f08339264237ec5b18b7516d22dcc5b7870f8daa1c3c2995347a68e4d2e03c957aa68f1a8c31593211bf62d8c5ba8b6916e6218e5b7820510c54b7e60092df17e53c2e7859657183d24961d1892490c70ea44314c23983a02b461e83a918454b1e9638bfa8c6f18dc106805b1b2e093a934c2291ba208349a99268a683159499cc7bd0ed530ae6158c18a66309548c5532786964bb460e53258a0214546e6532184aa3a3298ac37719613c06791873d1e0110ce810843320454c2e1ec901ea5f70e8c60752ed868e0d3405652eb961a0ebc61e4e5f872a397a96fc3af15f94b762538c34a24b1e4c3b54c2ba24a30da582cb05075e30aa785c3a9074e2c3a769ced31e16095c7ee4ed384ba09647694c23983a308cb118c34a5b31ed41f752d583062672963cbf3180258c457e52c19b5e57e493e483b90760f6295fd733183a0d0460552b187ce4ac284cc377213144de6e887949fb344dc7ec478d8b2e167437f878ca233175488c4fd9ac06514c2144dfb854237ec7464f03a1aa3c0c12d8fd8a56b3f9c2218ed89aab00d46aa8024a563376c74d497f8312150204dc1e5013625fa955d23b163e0eb4596529f873e2c7a94dc39307562c72669cd0319a6342c2988c6aa533420494bcef3087a416a5cdc3e703ed27ee5cd89faa52b2bdc575834315dd355e110821f0b1e355a949c097031211b2947c0951d35286e0158a1aa4d3365c95b40ff806a03fa86bc51f09392e3e3128298967b49a459e8b3507422d2a5c6cb8f170e2ddc5c9853117193c3686b8f0d08864402945cebd05ca0a9c76e49fb93f602b41a69838a50f2e8c5de834317b94a0e2218ef6a4ff40fc77384432065493e81f8ee704b63f1a920cfe3205e0a9480f52399e8640bc154901ea27b44f4b8e92389e33173c37f4b3d87260eb459e4dfba48249fc24984e7249e3c64b928dfb20ad49fe273924105421a8c93dc5f92429490627382a1021209e4920526987560edc1cf8ceca4cb382c6ae84431c59498e7a982a31fe5496e7a98f47086a3d2292ccf530552421a6fdc5f71bf5493e27382a123f249068fd86a2a4770e941d883b3169512ae7c984ab1f11488e7f38f47054e4142909c5a90b4a) (ReplayFast.packedGroup 6 0x49c63718e952e160aa47a48f61886e3ad2762c033005a3b1274acee7206610dc81a49d18b6e089c008918b0bee2742735d3eb23212746217971e933f1c843b3464b89c25f92320c515094106aea7494ff0432192c2fb9057294e57ec3208161133e04ec4d28651035206aa4d2c10703ee17f40708024835704ec0b094a720ae0b044d281ab0941269608381f7012200924cfd20129fe539c325943501fe2ac415085e10d02269432094e929fe539c2fb864b294e415c2db86510a0e0584afd8e592ed60b044e881e7023602548c292c70a36267c364926d27f527460fb85fd097a3d82320d20129d253fca7385f70c9650d482b95fb01fe2ac415085b70bc21a049338db324ae19044d2c38f057a0abc4d284db1e9a412483a942d1fd9269632386979cd60cec1a48cd88c834614a5380ff156217dc4e892710d221a5c3278641134a3a545148af309b6541a938c0ff15620a84bb594ef05820264313926d2d4a329435e927115e6136c7a68f8d20ee41bc8d49074a9ff16dc11380112906415aa53ce0b1c3611046ae53bd840e529a4e8d0391dce110481949939e8a40e40768ee68c974ef40638993240253a4a1a93bd29ce03fc55882bf2ed60ac415d809d0d0253fc3de89d12d5e192aa7fd4ff20ea4124777802d2a164fbca83550b9fda183c1c396810a2a41dca4f9070a9ff136c57994feaa0f40e47e69013100a0bf418a8c7e932753a4a1a93bd29ce0ac415d85f724ce264c07f94bb1b66480455882bf05420274a77847f2a0e1ef48025507aa0e40e47c6982520e1541e26d96c929ff47fc2208ee6a9df03fc340966501de41d47c690492ea6418aa76c5b7044d53a68c594352402539c4fd406192fa0182a73d1d50df6173c4d28e58a9c343448ea54df802a0be2a67c0e51b655326af7858292d32e2c5cc8ae912d22e42a5ecaf309b650e2a5dc0c1016252ce4be92569ae702446b94eb38f3e3aca9f5c51320094f8600a95d297df4fac9f080ad068a2fbaa55c0c3016625f2a53c143131e05ba661c15b172e330a50dc7070b4e286aa4fc73b12253bae4d591c488ab5c2c7748eb51da23bac22a92269d3b3a7454d4ecf9dae1b741538ecea19b2edc1d48bd6882310440e250c988a21dba863d0c9219a1cfc8634b6f87022dbaa4bcded292b27c424f548d85424b8c1579432a8ff11c4a1e5467a086410439d903c84c7080c13154639ea6110c75a545da8ba244e489890ea8bb3d1c1538fe6a8ab3cc40768f8ca88f3e547bf82a71e6150d681094351dc951167a18fe30546407aa21ca5f2bae299aa1ed0211dca40bcb9a9024a8735b64b7c8a46a86b11048135433a04240bc7a18fe3285b00c47e0c60f2995026e0f6809a9d9f3b3c12e82571f8104fe0ef813f03854f9e573828115d94e269f381c8956b2ad41d69388a84f164c1135389958a0e4c55c51af861e4e22489d1af1225507e2a78d3a9473154451c541d8a261d9aa0cc1e700c1505e37286e70b4550563ea825701e9504614885a2a81313842635405807e4b2a9ffc67313894feebc297e4a7131cf4aa150b787ce42dc3c8832b14520e1a59dcb3b27114afe02197469d6f006c75b4f2fa57e3cba9fcc5f118712dbe312873296cb2dbc5b98a5516d22d94295c4db0a554fce21797a52b5d4fae5b98b65067e2d8a9f4d4c914d54c9e976932717e54f861a5833d18154f7618080ac8cd319a489351f5a45a409a86bca490b453cf633e80e705b93ace8fa85a28dbb1b74759825d04ae3cf27b0d0d709353cee3b185d50dfd3ade00c818d00b51b8e828903305523d1a36ecf611d6e096c79d45858dc6161436e49f98c621eac4fc4d2f8ab234ba368c6d110214f662a78ad2a7af1364a8a43f78cc60fda9e3c0a32ad54ed613d82f8a75f19d426053ad96ae294426f8b5aa7572f5426f8a6aa74b5b0c6a25389a71233ac1d18d1c8c47517c3114b678b3a2d9a618cc3117a94d8e2b284a0959f4d8c5678add09ae34a2567c4d309be2b3a1bac58f24b90c9e193837503ed4e2659d8b48a7071a147ca537b836e06b40fb53798f323c9a959c58f25654d8e5708d4709aa34b29aecf8520860c1c805535b9f1a0c3c83b427b823e09ea5a3d707168e5cea7dcc66f0bbd06c61ba81b107a53dde7dc8f76a6a70f1c0e446598b72185c3a68658a69b3e4c844830720314d2eafc82f906fe0b028a8d33323e12e6e8a886bd0246047c5cd82f4a68f02b42f9979ea68b4c4c8405321ae72422298dcf8320620c1c8045319a94a3e2a98bc2ff1f21188eac883d28c3f187c31152f994b22e5426f8b92a5ef0c3c84452cf8b224c42850d0a1006600c479852a9876e0eac6534fb98be64aa468c4f77a5522ee27b9c3e91ee538a68768f77032e3ee2343ce29209e42247c9868720314b1e1bf94bd05f54aee48092450edd1bf637e9358a02b1d040ce97be9c5309647e18fc91ef61a1c7ea4ba9aa5a127a5d3c1e705b113de27b8e5a96ab2ea45d389c116f12d3e5a78e2916a91b7ea3d86df0d5a40525bac1e103812d9e2c98658924b24945724a3394662d6c2f98af4924b2dbc5ba892516cd42a633a84c6a1433d1c0178f86a13f42848548435213d4aa62f885ed1775115622a886ea537138c47c528da0523d0c812902b1bea3e0a934d0d1134d48ee4d386fb0dfa26944515233a91202a40428fea8aef))) (q (ReplayFast.packedGroup 6 0x381a50ac1df038127ae49b82d893b326649ba480587ca0f9c1fc4481ad3a2daa1fcc481290e20141fc49b5ac06092cb8c8057099112064028481290d26ae26d84d914d126a62b393cc934b17b4be149a18cc623224cfc0e113d5185e30b867f0ec525860a189d886471e2c19148098f16177a3f3d76906b91b169f780750d8a34aa25dc2f31ace0bd413d84bb2cdd1e7e78490d3088643ea3cad43b17b51e362f786888e5f17bc8f2440f88e6103a375c5ef189d1b7666d85291a6d192e0a19256848f091c3254677a64e61ba325c1551352495a324c99724ad18fe5c48ae9072a2e2a2a3d20107a112b60a194bb13dd115631283811ac23542111c015003e54ec11143f18e5a151a025d3bd00950d06b778d1c83570d0494a404b8096193422a404b809609f490081ab0ca20fc20d5c72f0996012c13e9201095a03fcb9e864b0c9218fc24494e11e5e19dc375878d03564a1a33bc27d06824afc1ec85a08c97012c900973d0e5e132c13e84ad01fe228c8ea8f2f0cee1b7476b96290682192c15480a30aa24ecc562472f80965c921a0c72f069a0d0459946c38d8630aa3c6cf151e5d1bae79793e901464a52361c6c31a2e0edc5a246c3875a0eac5ac46a98406285233bc0ff2e824a549f48b65250e0edc05184db0355192e76b86dd1d9e0aa476983d506e649f4b14926f0e5e028c5548345158512b622a804b091a5c9222ac04b04fa48041f8c8a323aa27ec025973c871b183c3068ffe83574a549f497410b2a28540e987e681330224783404b8096050c04c414785fa0c2c80e4099a34a012e0d586952402051c04c83e9009649f408e869d196203fc51585f923aa434414886990f2218a423a82c107860e3c37d934b08a208649ff86eb02aa04ac2fb82a10996178434081610a0e3c1c28a89a528be12d4a19838d07e2115425693b316ae352469d87af0a9e19da256cd151a3a2d2463484ad1a011156b67834908aa2d1468b88091a19115610191cd0daa342c68189c118d50fc61f893b3195e32a44da842120b50fc66508ca7163e326c2568c42871b0e345618a5115b62b543dd84a4871b5b3c1c68349157e2b148988abd12c2291a1c6ca41153e129455040998096051c0d58a2b0bee17e490086990d2a1a7404c920708aa141c1f891710a2a146c24f838d07a626ac3b2438d87ce1e34a2f838d09c218621f8c5f70bf21a6434a869d0582192c28a900508ea42dc23584cb07e23a52235c697015a32841a18c8488ab06ac04c9207009628ac0a382a124021a64340851508aa45c4a1944558bee17e434c86950d3a0b04802864b08ea132c85b8f2315e60fc640284e10d5102660258147035628ac10c85f70bf21a6434a869d05620abc0ad813d0a2a4ffc24f862724da52d404c8f130f3e265494894188097051c0d58a2b043217e434c86951b660fc41578e370d8649f48ea89a11e4e434402584550a4a4784093846b0049115636181ab0d3228ac2fc91d5028e0fc4157869508e23c9a025c6c303561a6451585f923aa4344303814707e20abc34a927d0df60c4c71b917129260954150869d0d024644282873507860be4088970b214219b422a85831226012c4698f472ffe3f9a361c3f10356480434e86950d32051c51585f90bee1b0c1e989ab29261d8c8df86b71e311b0e157949324ce0e3684c838c87e306ac6d991852926499c51585f70bf2051c15092010d321a5434e85e101fe39ac4cf8c891c6e0fc493e91d52f2e47c437590d103f2149424582c10c4e1324361879528722cec4028af32d9e4734b758ce10616245e4e08c9c8f2b38dc74a46c38d0250f21f8ce3703561a7434a8147145617e42fb926719121a64a498e6b133e36cc8c2920109960fc436182c1296a132474a88050f291b0e24586c287e306ac34c92010d3a1a54a498a2b1cd603fc2fc85f7133e051c9338c891c6e245c6d991850b4638fc1f882c09c7f0274558899f09963a54a438b3b100a2bcc0fd963f2dd622f406892e89bdb37b418683011f3137b66f68fae922f3c8c4028eff1e0233b448b8ca69c6f192c0d54ded85fe4252644c79f28223aca582c4b90bf928ae0d592010d3216dc71b89fb1456051c340948c94574b340d586992faa051c34a8db3230a2c148bb85cf1456501496594a305812c1658285b71c6d2c160d5920113f6524c34a869d232236cc8c28699303e5f540a382a10d023c64a0292cb0582004c00a829f23a613fca3f852493a3156424f4147a77a460c4e881ab24021a6434a869d29262c141ec83cf0e4e0d7c5158a491912051c734927d0b6e089c1b990d11e4e00440138607290611c4340970b299641347a38f871fce0664413414783561a64582920107b20f3c39394930d3a2924644869514561cd44e886812142051c93e83730b6e089c86880110c0e520ca2e970a828f06ac34a8db3230a524c93392010d3a27ec2fc82270026005471f81470f1a0a6a644c699091645c498691c4960b06ac6d991852926499c4e892010d321a5434e8681191239a493e91d50f22173c6f685b72316089c8688e6b002200544cf948319623acc74a8b052e1537b607f93e124f632c4bea8ded071532260d58db3230a1a648e3913d1912520c93851c7a4f6462a822d1c70c3d2c16850860713e2127c2898b052996414c82290471e8e1cf42d5842122e5) (q (ReplayFast.packedGroup 6 0x41408480410b821dd2082c10504aa4872082c10506b64872082d17b017e145c288850322f6132c0b6815f0672083407f81052246570cba280cb01ba28ac20d841d08de12142a08999025207343b682c10f86487413b835909760e041c485c30eda16840e88af3094e277a0e8d03720823d1481d9043207a40fc30685a521710736281816d0a220ce41c792e9071e0b7c19c835904ee0abc94c81cd2bae4b1c4ef8eb719fd073632389e11a4a54244328845062207347a9908720f65f044b98ff2839b34ec2f681cd03a2336448c8d34a5d34ba45ea8bb717a64b6498ac5ed2f8133fe67f8c67199e59146834d259a4a31c466b96451a65191e056864719794ba6b9f95d717662eec7bb96dea11b17cc2f8908c9863129c61846478bda191a670c079243906c610683d303620bac4cc8dae92475284491454f967217cc3ca854f1465248e8f0820d09f2248c4ce4b07960e338296ac18725a934ee2f68d151a762d5c6398d272a1205dc0fe94aca58f5b045a44aab8de62aaa95fc1ed0252267a2a7c54f0aa22f2a955d03d210a420c80b8ced1fe14aa601f8224a53f096c8444abd957a2afc2a58ac49a232d0c688529d9db23b9c77c8ced1dc54a560f392f0a51f08f49e15287a5524aaa69fc54b1a7d3d067988f57060e3d0293dcc85270232ba108cf0b0421452e012914b019149c67ea8f7b060e3f0a917cf91202e0c1c84251e5a0da4214297907e94ff29f453f854b1509474e04480e899973ad412d8f3896672ccc66c8ccb1006337a68fc56d0ae215cc68f51cd8ab2119a8aed15d29c11e663cc82d8a37f12148d2c651039d433618a980490131e244045005a19a2e4a727d005194137661c294d11bb120161f4880513f6393a76bced720e145767d091f695d70bac575514b935a04a2511c7ab144525862b48960812b0254963513f8f0e44fa676c2a522b930566768c14939302cc99e4621877a4f4a168c62105a114f604b853c92671eb4499477984262722141c77905051ffe3db87fe9aab0f9c6aa4233860e08ca037c06f071523462d388d08fe313743f84a2389ae288a6fdca1d288120fe183883e87c30f846fd470f8e1e407a89fc793262944c6b149740a22702449474f9d979e15345ea4ce1986e30b42a78b0896a7237c2c24b3999c22d5c5af854b16a52cde1fe83fb0f165192522ca451672137c59b4f339eb206740cd8f32850b020ca44922f0509071e4d681c69c53028c5934b3587622c041cc8b349a87300457e855117f508461088f9d255533b61d28399076633b2670cce10aa215346a1459b8b3638a27ced2a904213d667ce90a703323d62869cb0316122c2c4b18a3c88ab11543b150b786b65f6a857c2f705ea048c92450999602323494f8bf285a30b44b24509586b25e5a846cd45094e3462802c20315353cd610196529e4f3cd47934fffa15e444a6f6cded21193ebe3cc8d7c9f33407c818830520113cd679a8f970612410a79ac30b061a3e12793d01f20620c3c7c14f2384f60bca240c481015924762518ff1123a419a78cc25b1ef5264e0e789932439179602985e49e033d147c29037207a37d481d4ed38f6e34624dac8250ede26d24c9c2bd04ea073c769848f2ee6195c24984851e02168468193ad297a264c82186d514a53c062d0903915523c045964f15933e19d440c4f13abf2070a784c5ed16513c0683b873f20e13bfe7618f93087a3e22575d14b0049166e575859a9daf3bcc0768f509da714640e7499b847e266a5ced693173a0bca5b5cb6b06b93b3e00a94d50b32536275bc5ed26253ace8298e95a0c210d48444e6b933e131a71fce3f1546136c65e4e3f89ba13645504d6185160b520e7c1cf19fb16f4aa6437d87a60f9c1be4c4fa0c25eac77c41cf9a16073a5b2d4631e8d073e0af81cf2e4a123410694412246570c515c1072b0a10aa127ceb7049d0df60fb837d0ec5073e15e81ce8dd7296c52e980d14d9073e0e7860304ee073a34fc90116c91336bd280e301ce10aa115c98526da0b520e7d7250912073c0b39772839f5c942468657056628ac23986450caa12242658d61054218ac19c869f2a0a313c1ab929d254a1e9c93f8e370b42073c5198ef51ea641a47c9806901d6383c57b86eb0999073e0e7822a989f13a46b087c328820d7433f84b9189e434467e8d5e8d3f0d6c34f4e37af0242026b3c19916591a7e15986571456191427484891ac21f0ca20867f097244d493f83f929ee059c0b5869f0a49358648084e91e222d965b284310b1e584a375c6eb15f1342e13b860280b301640744cdb8b624acc2fd4aeb8336067479a4ab78e9a1d545ff4a4f80224b2a030c0610049290ec2d8af6926f2b6c55b8aa08457299c56d8aa1156e2a9411546ebac9653cc3798aea839f336c49b86eb039e07fc5288a3b1486293cc06913f148a2a9451f46eb8b02342c3758a4e9a1750fc2a883b5286e40f42ac8ad48dd729443758a3a926f24dc0564cdb94da2b8c5298ae10dd6336a681cb271482137c594493794b22a8c3758a4119b62a8216ac93705a93386a0f8d4899b707fc2c04c8997ba2f542a88af6989f2d94b014ab795ba2ab4c068ab6985747c4292422b951e2ab456c8adb045617bc7e84aed87222bb25b5d0d10fcd2d964808431130a5e3416a4aa9a6b640e240bd4590052205ca444a2b900a) (ReplayFast.packedGroup 6 0x2324c0783210e3209fc16f916514c92f2607f867114c2196c351884b89962294bc94281aff6480419c80ff0ce6295c3388a6101aa4d5cbbc986b077e296452a8a5b14ba0a04b47884b301d24f635184cb2c2e21a4449893c80f7010403d4a218de210845104bc384da09e40254ba9899a1dba5d1c3072b7d2e362b581c896df005400d807a839f193c0e74b5f809e03a25aac1e7257d040e081903e966b17c46a54b33a0a63be42219088965f3c3c86c84432205290e2b5876c94671e24c2a49df8f66277a515c4d92e0928a69419050940b145428c849e8c4b189414d49df8f6e30e24edc77f2c11276626c8b0a933b124cb98499999d2126a0e6c1cd1a3a0edc5a44973a5ba30724aed059087a41ea4aac95d2f16382232cc58d0a4912ee58084bb0cb24262491c73f1d06422a431d0830e7a4212402ca2916de1d8a07dc0fb1f0d1e6697d8c1e8eeb14bc5024713805200bc76146ff8b56169484446bf8d7e0ada37ec86307b108e62e382388db7183cb9046bf92ca388c3b245d98bb21afc37f46c184d2485a323c78b0f261d9a311c3310dfa4dda2edc5d5085d0df61af955e84f73e7457b4223a04e41cc12c8fcc841b3e4c78c8ec2841310ac951842883633ddc8468c30820b1cf408041039fe6422480c8ced210d040630780d881f30bcc17a8015284d02fea6991a080bf017c01240bd84523744bcb926704a501e661985ed186901ce651926f197901b635e90ae808301e4039806d0412010203cc105017a0106106810300820fa40aa8b97017e01b4039807901f204040128d5504f6088c0b683330f3206c2111c2b1044502fe08180bf06f9175e3c48791283a4f6a27cc35724fa47543c486c125820ffa1bec103242e01040aa820d02060fa45cb80ff06b2276c4ca824304fa565c7234041820602fc081804100f2485a020c103017e0102108d29d1ded043689c810d223a16ac88d410d8b4a169c88f410b84fa2cac2bc40fb9f26110c76140d98b561b6a05ccf0b021502beadd9440808302bcada918302ce010406b827c815f02bc08180b90206485c020820d06720d6c01f82270b1e16dc06c8ee11e21036601f82270b1e16dca91948f09c65dd421482110af1035e5959440815f040c06c8103017e035c05795b481bb0cec1a48cdc815f02bc081917116560104884944081b729e464340d980f24b8a06bc0d706fa02bc05c8102815f02bca47810281af02fc08140af820602fc05780d701b22654057810301f6037406d80d7008204341ad92e2821b07cc0f383cf07b2159424b89f110764744a2f852508da441c3ab8597208902beb068103015e040c971835b079e0f9c081820d02be357c0c1810d007e089c13480250b1e5afc271842883eb612421441cba59e0a7a081c10303da188c06c80d7132a276c94280dd29f203f402080ff0c064172085d28725bd040e9ba80792a0613e407f937500f2180c039810300da4ac40ae81650c4601041068d77058251dc988859302160fa49da9113066626743c487910f4a1d9c1fc8ded268e191a085d37500f2040c27c93110b1e164c2c89477041a042c26582c10c4635dc07f860300e601b4958815d02ca01044fd925d05ea176c6cb93c303965dd428085d7268e07d22edc29f22265dd440244f9a6ea0df603c92fc867b3ebc8ea41038e260af408141b186620ccc2ed92b68207041419e862302ba365c1be81032baa1e244aa91d482070414039833d041a0df46d78999067a04140ae83e9020601cc0209363094206c4992437d867a04140ae8079008208341be83e51d36040cac280d70ee90df6082871300820df40f980d701fa037407f93632e022cbc3e185970b3a1bfc30f437d841a042c082833d1d361e5c03c8165008251dc1be84711246149423384f913390df6082833d1d361e843c7879d02ba0104106837c9247010470587970f1e03fc03c860302ba05942928765124625cc2a78dc11d5237c472449739d5a371c6f88e4a8e271c4c1f2810500f20cf4020820d02ba3a6c081958501ae5d443bad2cf165d1c4e0828079067a01040ae97510e26040c9b183d88e270f9c1e741058c4604148d145318e2656da19ed5c300f248dcad284cb2622164cafc82af0b22540c97f947725aa01cc0368623008203fc2719293056e127c1e995d521b60b843d3895502ca1404298833d268e1a1c0fad0b1219643040fa8fa6867b175c1a5833d1665175e3ba90cb1f4e0c1c84745318bae2e3452181ff16aa200c5e18ba3170a14c45e447138e264fe2311c16d0c452466a8182c0908b0ce46fd477594661dd42f885f31a9633dc4018d448eeb175c3ca88032c962eba1bec2b706f91966607839b16050eae6508bfb07562c9a16ecb2b05ba3cf4b5946479f5a4354881909321ee045c5164623841a057c89195c3145603fc02083390c46180c6fd4623841a057c89195c314560ce413b80411bf5150628084f9175114f629e8e790c4618620e5c525093e04940e5453b8f221e1c32c44bb966a42620e5c0970a76072a188c14303a21444896404199c20c4410680411d920742188c20d0082576c0e8c51902dd073697583ad07562d7a084d3b31a2101060848073008201b41044109808202f402085112b8644aa020c041028a04f41068163021226640864109890e01040b18105827a05144ec404182da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c1c71f80e509d240e208ed0410236022c0c685592eea40f47418e3f19824ecc653410ba086407c8058301043649548b091f70a2a3ab4741903c807b061c01e82bb0562084415f821b159e08c44ce838503b607941c181d12eea1f0c5ff810a807b0474108803d27de1da417c4187848e0afc15d9775023a084401e818727de0be41fc80b11259061e08e821104362b3c15882bb046200f44ce838503b607940c3838303a21f0c5ff89ed04f9091e108821b05620afc15d8147048e093c42094f724aa45848fb85151d5a285c955424f85760afcbba8968837b06f43b642479fc640bc8188ced201108460b38231007a084408e92a90b1e091c4c68f07048e084401e811d166248749668165030e27b2123c211007a047415d82b116624aa42c982f7018e53dc90e92cd02ca518495e8acf057e027419e91d5180e052ca1c851515e65cf45998e3706162d4439f854f2a1a312a108c03d2596059415d9461257a2b3c15882bf046202740b08c07028e091c954858f042225a43b6814b037a157c9bb863f049e246a4b4c0c707f1246e4fd8fe084234af48b2884124aa50e44b480690421091e0a3803d123602b40a39461048e27eca99902d171217bc64a4247a4fa4ddc123814b07f1051e0a38f98980f3b9c80f903f208609743838bd9177629ac8a387b926e251ac5c189011781246e6ec80e312352b3e0b282bf180e1a8c2438cf502ce2b3c45193770562012c67c805725e24a9267cc2510b1e4aa267ac2bf180e1a8c0b38acf05620aec06380b5090e122cc0b9777070e4ce41fc899500e2042a603cacf05620afc2db8edf14c217dc23d84870a463964bb58c06959f059c08e8231007a05940ad8161172e14640258d2113db017ca20499d807a01c405a8e8e8ed302d4496438587160e14395807484632b3c3b4809d133a08c472189ed1bfe381c6f48ced092a38ca4f6c51b1c751da604e899d046227b428d8e43159e01043c787970ed20f9c1f58e3b1bfe38946f48e070e7e0d846768cf5157233e42ad8c5e959f02744ce823105763b224cec04113da146c23d8e3b082e1e5c3d081f30f1e267424384911c22386c40c8e250e762b3a603c50d180d27b63d0878f293a27b476fc03d259527b63d0878f13da2982764d49b03d20f940dd883a9d6f431c85690a70e7642aa756c0ad19160d0c6534385870a4b6c1768ea98b46091612294e090e300c44384def83362ade0198dee8c7b16e431e8ab6982b16c4bc585fa872730547548ca718020e4c64c4ea98e6a51f41d083ad19193a8e8068f87060e414a168c20707824a9c93980c1818225f2048c09105a1392e0bf83c52a8939268db808529151b160bf86c50709388e266942a9c1307940f483789bdb183c8de86349b8f42f47ae90a5217e3e8c8d490ba9b83376c9244d979a225d826bbd21d0b6e4bfc670491ba606246a6aac4db0f6601a49d84d3b8ca234d669a917b14c134d632885b104412d4e8d3830d16a621d204dc09b26f20cd22ffc26d0bfd34962e88cff8b6617ea67bc19701e533863019281009533761868a2c99871d7c8ac427384e6014c01a807a9863014c03d4c1f82c201046614c0f890e1a8a527c26d149e4caa5e4c27725952f0e2db827725c92dd6041916d0fbe235c91a80a9074652c204bc0971d352c160db8b0526f52c3e01a95f3143e230456f4b0d961a0ed41d78b8a961b2ba41d48aee96171e243e087e696134ca44ab4b03810a569c98393d095ff32349af8c9e95fb031c57285232efd191e323916295f704ecad6414b8f12052a572c3cd17192aae0f48b7494cb0f34063977f257a2e32531c7b50e15298613b8bc294bb3c4c0e442dd85ba1dba51ec08d0d72070a4ecd7490831231e98388c685a3501c168876292a7522498394b092a31f0495646918b26163cad8463d8f7a16cc3a6863d0d223a8c86b447d881a11f249ed3b505f2007c5af490ba0563e0c7a190212012242c818492b8d9e16ac8dd478d84524f0a079cb09125603ca299d31512ad03ce0798b0b0f1a14ccc358b028f1b2bfc3c68ae5008228f41ee8b0c8f1b03cc5859393160614ce2538533161903ce58680410d0203cc58190d30a670d2457e40f38a665aac079453381e61cd45868041147a080cb1588bd11ce254c4a88ae50f1a17bcb8d97c30cba197c2d591bb0d9e2bf2079cb0d008228f4101962b118621ac58789d915fe2bf436a8533160603cc4748ae5102f17bcbe140f3808228f4101962b13b222f48b388b723e62bec49e8663241e0344a8687d5102e03ca52dc86f083127665878b0d008228f4101910515f9270635781131dbd24f68af8afa92572c244ec84db01fe28f2426c84d0f6e58e2426cbd30f622f52425c2f305ea007c86e47a9ae1224aa27ec4fd1cc51bae3c59124864311444b54281a2d203c206ac0ff14c603fc5358a670f66035453687bd05021a849568a5f0ce2295c10289c114c1035607f8a670e6a0354bfd8a5f14d6187452c40d581fe19cc52b83e30f16196c53686a30f521bac51d80d506411ea607f8a6b0ce2298432d884a8dd729ac37887a90ae22414464871b14ba455c52f8a59069257d2190c0ff14d6297c3398a570ce2298449e834914b1035607f867314ae0f8c3388a6101aa196c5368571240261ac52c833914d6296c3758aab0f5205345e48835109a) (ReplayFast.packedGroup 6 0xc7633889ed30f90bee0208aca85330f8c4d0429780e201dc6ed4147851236341c581830432009411f82d481cb051c0724235a0e6409c83b94b91f1908c677b9087211641f450d8f9483df1c1c7cb41e9810a183466341e18c2a33e20e0c199026506ae20580850f9502a60e08e03063a38b40d58e3b0b4e02a48bd82a102da35742e087970f421e3c3ce83e503c21ca491082af1c6636146f4802903d238946ef873b031e254a0f4c511015107860d5879707ce1e3c1f28e0703c259741fc41e1815207840f485190a2207120e0c1ef038236a20f7c519015107060e08e2d25fe353a0e0c3e707d207046ff9491038237fca6081ef1b51070605481c10a4638ec38393dc838336a40f781ab8a2e02a60548e0b0356110c6ae41ab835605946d441ab8382380c6e88231298e37fc17f831503560fa41f28c7f00c607047018041152e0b4c23542318382380c05481efa97238ea0e0c16d0152178493241ab9ba20fa41f5823481d7010427440a9838203ac7058dd107ce07840f483e907d638b47038de9296a3854054835329360a6414b8e331b0a167400f82a905f637fc0d583151c0649dc1ed41ab85520f9c1f483e5180630141ca8397160502a61f583e7296a38547038e0b1ba20a840d582311b0a00c404281ef031e02a43ed87e5021e2374a60831d293237fc7018e33062a0bf430688cf05ce38ec2878e2083df06ac93b8e070356374470194c11b2637fa0d5c31d03560c74a4941ab8356031c55541ab808206ac1b391371b0906ae70183e907ca09e40d541c181d60f9c0f081e907ca07bc2208e2d1c0e38cc8f182bf0382195c1fc444181d653046e883e707d238b47038dff063a0d848668e0283df09fc075862b03de08c4160913d27ca53047168e071c7637fc18e814711dd0f6e0e080f306cf2c346d441ef83de0c747164235862a0bfc61f41ef83de07845a08e2c832701c403b802481d703ac6d48e2d071e374411483e9046a01040c983671bfe0c7470192ff05fe0c546ae804b190e03b454b43679c160f9c1f294a1298e388471d81150b5e469c43a88df06ce2adca40972a86cf0c3418e8e02832708d46d48e0b0e5238cc0c98367294254a471043679bfe36a411a81931ba207bc1f4831d1c060bfc18a8b1b25fe495a18ec2770e710b8e2d682a7118e18d211ad1091b0903ae71694c11bfe01041c78e0b1ba20fa41f285b724ee47f497f8e0314c2357418a844101d631fc1ed8a9681d737441188e2d1b0a53f471985b723fa0954a608dff24ee380c18a93df055e37a497f8d5d009208d470585ad080e183c18e82a1010611040188d4d071e0c041718e3b01d61484a1683671c4908d611a94f085c739f41718e448f8b0104558473987d20f941ae43db8402321a1b3cdd1058e084c1f383db07d20f943d48cc906ce0b8c8c087c50e7245e2643c3e907d60f9461f8c7f0f52321a70dd4b7014a01fc16441cfa43a073c9a84e11818e45ea704cf5501da41d26eac30f1ba937be020803c9bc351d400a952a842301041084dd9808229626eac73f1659362604188709a5b21e4690c7fd02651bf694a86fc978734845e18277243a414421b905e9a434bfc77b4cf98816021c6634cf58b5a37ba676c2a90c1a021446793073005307ebd79076981f1a14ba194e4980f0aa430d40bf822a02fa5a8c02f16a12ffe250849f09c254b25a8c02b00663aea30dc73d0b56186a370c6e10b160362598d7251b12415a586c1971c0d2bee84486af20311b862d586e12542489a567c27722ed0b2e33182ca911f1ec444749858ba62612478d21d0a2e3e5c97f8f930b4e140c7c786ad0a223e4412a826b04ea3dec7c182130b8e1c1c4788f9508f2124c7c58f31001a18544c68f7e91e3169c356845d1cda3e2c478846f0f923e3434285f4953b01046ea4a6f8222267a411c1130d5e546a11ac823046907ce57e917a812307cc04847ed83ce382216ec0e705b913e610784f889ef166427b46258c4a4d9a0a8c15115f50efe1df87ec812b048c04a4a558f2e44fa4f9c20500823cd2499c4db12651ffe10187fe81df0104077472b82464d2a037c72b00dd0c7e3bf831e89ef164c27b49ed8ba24fea4e8c2a9202926760208a548d4f077c997899e8d4b1a9c69d86a48e6735cc14d41c7840e071a34ad7770f7a1d9437289ba8a6f267429b939324024874bfd86712d66211229bc5372ef25f34900453793da1a549c993570b6e08841dd921d0f8247f497183e523222674c0f97d50c023784399853713a127b69c9899d0f821a943379176933b4e4ca809356931b0acc8fd4969836240b2491cb0d177a2e641d38af892373ccc7ac8f5f032e3e9247cc67511f1218e7188d2d09b234a2420cef501da41ca3b4c20713e517fe54e9381152d153e23583cb89b651e450643858ace06e2188c20706210e0e0179803032e002c098433d8b6e17fa127c04114dd091e2498c0e8367128c1e541a780a609ac03d418d94c21a8a0c3c1e703be070a0acc2310286307a08ecb512ebd042e2a893d88133519c491886280b70564198403d82ce059408581b3034e00f49ef92170462565c02d8099132d042e01e8231183d039680590430602407a01ec21105764cb40b3851b018e0aec1588211030e0afc820803d0216410c80f900b06022b3c08e82bb159e08c4821901f0602)) (q (ReplayFast.packedGroup 6 0x16bc441450d961a2bec71e8485128224fc286848f128514362b7856d1d12221c44c88b10a1a5f844a4450d8a1a13bc49d4b0d88e6251a582c56f0ada5d2c6de48839d12220cad44b0395f638f41598d87128e37ac2428e0d0b5e251c5818b04961306744384b0588e6385a581d7f12b51154e2b7856d0aa52bee2468946812f024c04b4af18e36339256fc91f0f392aee0bf83bd03892ade25c8106955701dc038822c820f041c2154a49867248fa513c56b2add276e36a90ca84930924a2949c59dca40b421e9022935703cc0fe81fb14ed26867cb87071f2518f6338846109c24b12054c0a90c79266e0548b04812f02a404b493d815235ca48cc0a9223123be0548b0e918f02a449e45db8152176a193c0a9064d201605488048f9702a47914455815211523d2c0a91739185e0548616835f02a40d747a181523cea3cec0a9276914ee054853a8f3702a49bd461f8152187a3ccc0a91d5d1e5e0548ecc8f1f02a489a478581523db23b1c0a91e0d1ce60548e9a8e6702a46a045fd815217f2083c0a9020d175605485d48e5302a46af470f81523542370c0a919611b660548b968d6f02a435b46bf81522bc2129c0a904a51a460548ade8d0f02a4524461b8152289a305c0a90f4900de054803680a302a402846098152477a08cc0a90231161e054876283ef02a40fb457789be4eca2bac0a9238a1e6ca0b45219576136c78b44418aa207fc99191ef03490fc6a42949487d74b8c10f80130d7d02360468fb0870726ac53384dd17a50dfe2d0913d01e50de6054857684bb2cf412e430588c21dba12ec0f31cbe1e6212dc303060a3e5a12cd7150bda13644ed42118026084211dc26904360864115422d8152081c7484211803e3582106c0cb228107ae4cd89c48397044c17f8ab6820b16e435e95610b461d343aa8e40812b5a6c621407581520b3c16d8378800b00140b680752786001401c825500822dbc9ff821080eb095490e800504aa48dc002816504aa001401c8075057a0aec1068095044a164c39580a9008205a456f407580ea0954002803900825e0c82e407581520954002820d00720104082807502d2059404a8adf06fe246203ac255000a01040f5870f041a01d401e926b1e4e027426594610082018c063848b01321db4a1c8ca7198a4bb4584410583d65184387820d020a072c063848b0eda0fe20e5c105058209540028041143e072a111d4b508ea0b02108c04109d22b2c111407583d6095403a926b000a00e402097831146475429b89fb1bf5083612a9477000901d612a8005007201d40b29477012b095400280410d0e5e0c6fd407583d6001412a80952a0647f4451859323aa01d204ac0a9000a095401c807b009e51dc29b81eb1d36083445191d5012a5a4c38782c1227a3cbc81890211e863e0c052902e841b001412a984483d705b40024195862647420c8c11119b9053e10389b8820b0954a818004814f14dc1ae40a5861e1cf4370400584aa041490e922904ba00147a9948f25c607ac01f9217210e493c7f994750542183c1f5873d04220364106400584ba041412a82591fc248740028521210d0016116924f020a09747e880491c5638bc12a921d245200b42d682a9244e21bc43c887510e6204c3fe87e511be235c5ba8383041a47f495e859307d61cf460388cf0b060c142c3858b0c12182c80c86d900ea1ec4189823b000a03b48bf40058fca029c0028e1b014a06440ca8835106601fc0ec87850de2053a116c09d04ba3f440828255243a48a4a809087244e21bc087822d04b63fcc90f83f084b7095410f801304421644ada820d27320974746829d04b62bec9a6835f2b790fc691388790fca00b403494b6845b489c43988d710f21f94437917d0b5a01241098e2b1c5e00b420382a1055e3fcc48488210c1e53c47e094b12ffe0d7c38d82c7045a1eac088918110221acc35582f9203109760828255243a110c914425984ba095c7e841059dea095476882591fc2041477c9399243a0fc48d28ef687e33bd412a81051df251d401f8ccb27320a8401392bd041a487477485a9244e21bc43c887322fa1f9446b83f1249e0abc76c915310423f04a7894b7296215d40fd81990e3648ac068919e87e3095490e8ee9244e21e43f287fd27320a841c1410584aa3bd490e8ee9088208340828015007e332c30d8ef7244e0fc4439858b0d561abc35688d71dc63bc417c835f10423b646c0924f0552233a30dcef504aa3b4412c8fe10c2b4874290d1a526a10fc677a8441041a041401f8ccb04aa3b4490e8ee90b52101c2e38213244e21bc43a8873021e37cc40888df11ae3b643068eed07e24914110835f17463b8c746924f061e301a1f8c2a10a41041612a921d1dd2089410f85bd05423bdc1f88eb505620aec76c8105249d0fc612a8ed11dea08942de8ef7043e0a8490e8ee9080e171c913886f10ea21cc46f88d707e237cc76c8521855e493c187861a87e3095410f82250b7a3bdc90e8ee9244e21bc43a88df10e6235c1f88ef10542162c35788cf1dc6493c8f882af06be208476c44419da23bd412c81671fc10fc61508ef50b4e3b442e386ad08fa3b64157924f0e7a1b642f7858287d73be494f8fd484b73f0c771825b20310fa6134869104490f9e0f384b507e10f96b0e8a8087b702a4399436780e205ba115c2890455) (q (ReplayFast.packedGroup 6 0xa4e14982070ad602441e6821906464fd40f542938ad6063404884f12ade0a4c16b82d9047e07b406f826b0c910a4e048818d0ad60a4c278876d040e050c51e931d09c50a4e103856b02fe4fdc1e2829308ce07148a1899689e353ec2b584ef831a0244a4784e3840e070c89681e71556499a233c7272aa5005e2de801687cb0f9426d84dd18650fae3cb8eeb22c506f6a55879a831b06340de87bd012209dc1f5966d0d410fae02084e12a3106360de81f3012219340c641bd83e602440de829d84ee09d4b9241bd853a15ac0f9809104ee09d402081bd093e13a41bdc4b1288106f614e8a432efe02440f98041007e4854af9858f295609dc13a81bc853b0104905899322f6024413b82752e4a15ac020920b132645ec0a1809104d2523c5c683c51892004c88693a10ea21d640088277067237ec9a18616837b266ca204091828629948c58467037a0f14532920b01221e243c587590eb64b8c10f8221002600542c88593053a0be490f9447306252e490887e7040e355c5d381c2812315ac532821f002a06f41e282210b260be40098591053a163c008935122f60dec048912d24ea0cdc304890107d50dee5329216812329949a88a2708ce06f4532935109c61d4c392872309de024490b923722f6087c009849f25224a2a048c79106f6024416d44ef94ca3c82271ca6526a215ac3b244c588863b8a233c1bd078a0e3c5328041241619dc2338a8314ee29d496c84ef10c20b7c8f888530ac6476453e4467837a0f141c78a652416119c60c8c11186a08043da83f309de218416f91f110a6158c8ec8c2c88cf482c532867708ce06f41e284e3183a2da42b484c506ba13bc1928005182e1784b6e44ef94ca119c2b481bd078a482c33b84c506ba13bc0aa833726a2462c6ab934d306a14c2277d35124e9138e9058a650cee36da262d31b22f630aa233ca650082482c5388bfb09b602b433b8bfb2ede2fca0deca6526a2290a0ddc1bb037911665cf8bd9067e2e5222bc5c51f9509ce2db8ce083ab06b44cd408b8d3a18ac8cb97e480cf12e43944007800e019c70640078116523c003408b800e251c71a845708ea36ac4418e1681130224045873880fb02a466d40079b3a1564003894709c2347a003c94704e6105c0038459054201f499a846109c6127c2dc853b12aa119c29f81e71b8a1aec33a84c908be0a843be81d50ae215b467797eb15a234cc16e883118d9117e2dc87550c8617542d1407d88b201f46c385730ada2d3405180411591116602085710ada309c4a384e904e6105c230849f0cae001c4a6940c80fb251c6c382730062001c0c78d1f09c211642dc84730912117c0c08955054201f470b445f800e116422b8947091207243af838f0c56347c27084e30d9613143c1877d0ade1ddc2b68d3915a634f498087451a1a24549a988e72ae630b222cc56704e6105c730849e88af146c00342739b0e001c706852304e62524003856f0ada147428589432fc624ea139c0070a46120c237850b04e615bc2b68e971b6a5f8c74942739d12221c44c8dab08ae13c475041918b661a74343860080fb3a248cd94a480cf145c003c00709de01f40338da5128e38f4241846f1b3e5f746cc4067800e121c4a340078a1a019c003802d127e010401e850d00ce001c016893f0082251c03e8e3d0ade15b40c88273086e1f1c23a8941234e3a64753887508be22c46fe8555084b063c89b427380ce001c0168e3d0b5e296a0c8c07d1c7a370c4578dca80cf14344a384ef00fa019c71e40078a1a251c277807d1c7a001c033cd951cee39bcbee84751cc9001e4ec80410a1a001c033803d1b85019e03e850d1d4e251c01985531289001e4ec807d1c7a116401988af1af201f471e8033115e064475582731bc635947458425000e019a0c8c0351c7a00cc457807d086a3a2c02a815d02da05a436c8e550322009222cc9d90082251c03e8e3d16062bec01e8dcb2fd222b43e384352fce36c422c8db4960701044ec803d25fe354a57dc03d1b91276671e850d09de01f46d28d9f2afe24fc0198e72928b11d474b48af8b5e22ba4a0ce3d0b5e106443a88b1128e154cbf48e9708b23a1249fce3d0b5e13bc03e8da51b3e22be4ec97e8910700cc2a9d53f2fcd14364a384ef0916361a277c9471c7a143427780310b56106443a88b12fd221bc003855308b211c47428437084a35d454e8ddc8aa716ac4418e1689df24fc281893f0aa6143471e89411d2613bc44b88af2fd2120c74b494188de24fe2a98e611cc9154e71e850d1c1a120c2b994dd110e22c471344258ae615c42124457810a15cc2b797df08ad143603e8e3488b312c468f407d8a1a383403e8e3d0b5e220c57d8d8680fb01f42868b0d15f638f46cc893f1cca36d422c84891d2d1166582873f29fa397203ec50d161a2c0c57d8e3d0ade15b44a0807d128a38f457d8b03161a14342a985a700fa220c59e894088af15bc2b697e080fb25042b9856f0ada36546cc8489234e367c4378875021e1f1c458845f08b2115c2aa8d8300fa181c0cd829d1b220d7c1b98ba31b15154e4a08b0f1b2a36646d185b10d3212248d38d9f10de21d43e388b108be154c6c187352aad2c3e2b7856d161e25167328489234e3a5c4a28874961f2c3c59ec56f0ada122474497ef1cdd25160cc8d7e9283250449f8945161f) (ReplayFast.packedGroup 6 0x11ec243831c801b04dc006873b01fe34ec2a486cb1dd6386402e85ab0bf203b428184872ed611ec20b85f70d024e4c08f86070b3a18cc19588d311b6236444a921911be09c4212813284e3178418682710d5a045473684f109e5047e2fb85f901da04dc006873b01fe34ec2a486cb1dd6386408f8503090e11ec01585190d02168c35583890b561cec8dc88f711e6486446b81350c660454306912e87131b2c186827724425b42138c277217503b628181371a76017408f82711c12003413c80ed07120c3413b91f487130454356802b23721fec47b40ed823e01741388f4f01da41ba138c137001a34ec2a486cb1dd61464265846f0a0609c413b85492726138c7a7907d20ca066439d8ced16b24ecc5a5427180ba047c09b800d0bee17e42a4850308de396c27084cb1a761b2c7758519082e09e42f0842308524e4c1c4827109e22ce2138c41d225a1da4188961504e25062278d6cf09e10e2608a86ad005604d490c88f723720e22278c6f1061a1b54b6d8a211a51108e0068115026e1ab408f85f70bf21524281846f1cb634ec01586cb1dd613cc44e87fd08462ce409a81310daa34c469b442380565332006c5031a7604dc02e85190d020034243847b1f1a3e3c7ca8f8b0e7616ac306852f0c66236c26d88b2801b34ec2a481370d963bac08f805d0a3217e42fb945508de138472d8f8f1f2a3cc47c586ad01161cec2d5860d0a5e00347c484231a4504de28c81370a2e3e5a1c4c54920ea11bc7334137823e017428b8503026e0e24243826d00563d5c83f906d1faa06642068115010a084c02489d68713017408f8517026e17dc2fc854901fe140c72d907723ca0c74563413788f611bc60f411f84f2146428b8137023e3b0a09bc2791df1047e7408d3b04f2047c23d85031dee09dc3408ef112f2234c44a86ad111a363c1868efc823f09e469d8ef70a2e09e475a811f0a063bc208fc5191d8609dc08f917b026e3be2178cb3f0fb6529209bc2a1005e066439d85ab23520c344a98efb055e3b6a08fc115005e066409b921911ee587c77c405d8a2e34ec13c811f1dee017413c811f0e763be202ecd3b01fe1524775811f082e178456e805d0996113c44088bd12be4e4c562405d84f2140c08f85491a7603fc7758eef1de238648cb938515ae14bc02e8eec8217042c518411f823e34ec28b826d04ee17e42fb83890a6e0bc21c4cd3b01fe152428b8eeb04ee140c28c85f90bee121c2378e5b0216138c51842f181fe5e9c0fcc4011561047e69d80ff0a92145c775826d04ee140c28c8ae3129607e48bd8aa705e20a841f6811f069242ac7eb90c31f520abc15d8049022a00ac7fe8e451ec507e607f8d3b0a92145c7758ae304ee146474081f880bb119423d805c83f303fc3408a850b06236c55387e31e4e0aec0fc834905e314dc56241f99e8646647c1411f871e5dcca1c410b82162b5c2a68adc80bb140c2fb8d3b0bf209e428b8389232a1ef43e086712ed639642f0827704da1444022917b133234bc16084630b461b2402e801b023e0bc432483d280bb39644d39693071e46543de87c10ce203fc1798025133e39ac1e0805d03ee07e427891f51dae11ac277810889e303fc558902b16725b2c55e43899c4634ec8ca87bd0f8219c4bb58e590a32105c13c85f90bee03fc2f0827704da14440228999134e27c4a5a82af07125dcc735841f09e252f4277922d1eb23adc52944f19b8e166c2359115088e4edc4af44ef9562136c2354469a6de24ca233c4b516bd0cbe27084a0865329c45fd8bdf04061e04b1f42f78c7e0bdc577839b17490bde1d38aec803f007c175829e828301043af86bd02820f0c17c80150651050635e875f0ec254f428b849f065e0bdc3ab874f0b7e4e640a084e914c226ea197c75f0a2e54f4c2942f780821af417b80150ebe0ca637386bd0e9e1d5c3b0953d0a2e127c233814109420ca44c384e886531af4afc87610a0a4634a9e8517093e1d3c3ab8467028254b419784a102ae0ca423484e9009605a490388c688d31d84a9e8517093e1d5c233874f1ee611a40ab83290d7a57e40a0832f09420bac01284e9009605a40284467a9220f0c91e43eb83323e32197c7570e9e3904197861f282d050633a84631ee500de0a08091273200da0a0c091006e05043ae875f27ca523c0e443c582860a66930925f03722aaa003c00705310a4e00392b884a7001c8c0421d800e596a0f9c00728d90766003880a8377001c0ec41b5800e1f4a0d4c0071199063600388c882af1d5c3a78586828300dc04895230ad6024401b93e50b7e07cc9c484e3044e1d5c3a783392f9a00442ed8dfa8277031c57240918cae081c57e83cd0ad6031cbb98a652dca491c160849f027605040f594b4806f5dfc2b5803705260634048804124161cd40c7815703521db493a956f03e60f141f580f9036a2ac423584e3071e027490a81b7035a163c129959700c61ce426d93b30196586c76983ca836b40848188f83116a40220d4c03709dd055e01b84ef006e0634048876d24ea0f1427192150b264ddc17c81572d9a495a01bc04108ce53ec3b6803703e64f7c2db84e90f0a417201bd4fb0eda06d40d483c503760a4c0c6809103e64f7c10e91210942127c2c789c9096a186c7cf80372b2d119e04887bd08ce59b4a8844679a763baa191c14309c5)))) (q (q (ReplayFast.packedGroup 6 0x4cd44bf870f0a16021a259c06f0946123c25b84b30ce23fe420d84870cea120c35584f72d5e4bfc54e85cb0e4608d487e8f6721be43947ed85a50b8a1834a6e821327a9172e3558ff9091e44047b490e721c23f7430694dd0426172c3e8880d0b56145c8814235823a17b459c406f80de124423d8e7f0076145c281823500f614640b682990f2614fc378901e846b145c037848f007614642818f8508f639fc94d881900f6079c0b692bf071208d47938e3e80df145c24797ad0a3233a4b30806f08c21bc628c8f850a061444247977500764bfc2e086a3153a089497f848f04aa5dc408e90fb21fe3f6c87a830d0e0e1bc2398c04107c91c8e0a19660891f140c28c8517091e11e4249816d1e4e3c02378c6ad0b8e23422b9c485034d03b602a80ec86530ca4056440189d211942644345868a5b7a1f5d81910010a7654e800483d300a42d281e8839f224c0c641a7839e069c14e41cf8a06073a173c5bf2551073e0d381cf20ee145c14e41cf834e073c14ec4010d9241ca0e7d06f0d5a069c7778519008a14447c69071005604540e78bc9204e0c3405f81350a5e486483188f708f246e483a41cf834e3bbc28c8f8d0056144483886cb20de41cc2b985a7039e384cacf9038839f41c47c683eb039d069e0b6902702ca3e3497f907300720b9c809829d20ee10e40d38fcc853b409c0b28f8d05ce16fc01c82252a3a0a72173c1651f1a0b9c83b823528ed0b9e0b28f8d25fe0b9c83946958ba257ea173d4b9204d0a761738fcc839f1bc483b8f4d005e04ac838829d155240e40e4873f1baa1db42de81cf2a9a09dc83985a72a8641bc2819724853b41c483b8f4d005e1a54250829d2a011a5690e804522f609dc34a82a1055e0af483990750b4a254c7f646f18a26145c25091a52f9a612cb9246c9a5fe415c35dc5b70d6b17442b74401ae4e3bba173d01305fe044c12a831505ce3bbc015856327c50b9e13c833904520b9c13e41d983b220cc16442e784ea409c13c907304d63f3480984011f9a409c809831505fe145c824850520de0b9c51b883c880310e483b423584f241cc13a812b0d6a08d483890270b7e4c2401b8401028240e4184819b1e1202b235ac27904ea04ac28982348d2b1cfc39d903920ea192615e8c4886f31334b2493f281531b9434a848506f202a442286488d2b1d543a686530c861b942d193af0d0e11e482e464984de4d4231fc40f098d18d60aa95c08b6316c42b7463394562d1a30fc9f30b2a2d1230dc0b92615185e3ff93968c130c2c1848f968c03407c0cd902a8bf70c1427443eb87d63d322fcc5970b2215ba2fbc8050e621b822dcc5db0b7250e404a8af32a1a5a822dcd3b30b722c9c0fd8aa08bb72a6c6518c432a1a32822dcd3b3188a1ea465e45afa25a495a2c4c6870add160e3da87af1a9515ce7c6902720e63bbc83b8a1b20dd0c9e193879c864b0c946e6453b8ce25e220f0c21503c1117e29d87550d6e117a0e6c1cd181915c6017802b1d7115be300800d0bf515ae23d84870b6a374c4f6856a8adb16d4b5c88e30bf515ae6e984c08ac7204c08785892815147649e89ea827f079c09f4509875e1d2a0cbd8010c6901be2a9966100de246c81392ff0d46145cbba8eb716ba13645ac406facc24bfc2e092390aa600ec7c184770aca14742848dc71e861a8c80f819701e62d3c59b8e7f00f60fe4a5e8ddb00de23e22a9c5532062120c243846f1e8640947c1850b20560bc601781992052045474082f08aa71b2c2378487090a40c424185032052154c8174555805e066417845539f063a0481585ab0d5a1cec2a98f5b230e226c6c745538e7616ac08a802f0332254c8d4917b0aa62cfc85182af1ff5154e3ed94a5204909162c785970489143615e8cc289e733fc006930c89e3082c55d4191801a064222cd15b19c1109626c962a849b0934002442385ae0abcc2344218ca20e22202d08b0e0e421a0ead5fb03a91006006864d22c65a7c34a4389801a1a8a1bac20304b10dbe1148004863b2ba45b18a59172a2e644fc8b908503508c0098c4884e322dc45e885322ce0dbc0e980f4826f51dc09b41f980820e0a09bc281041e100c3c49461008248dc1dd813723aa4ddc9ac859916de0be209bd4610a6e48dc1dd820f04e207e497f931b269a04dc22c4281841e100c3c589b3007201ea138c0410f4907e697f931106ea001209bc20f08061efc3c5868100821e540fc85ed17aa29ac340884d289622f48b388bb1142080c1c18bc7026e108421a843d178203d406584c7099211c4230846f209a152c5e741f98bda2f54340884d083e01042f68a6b289622ec4508137978e4e045d04133886e3e2208fcc332766306a077c2812c7d03b602784c881cb270c934408b8222064a043c0e5203e0264756405d82824c22006ca61001a09e402e8511010e121c237808b0a061464136851701da3e448338f511f9e41e4842905b00561ad2076cecb1d7e3c947968f291daa101478f40878a22003428c827901da145c2818ef304da09dc23d8f9120ce3f3c83c90852056102c08a830d19c6021c7f882b122f503b613c800d0a2217e42fb827704da3b5c07f902b272607e202ec5111a76420c006cd3b026e03b402e800d0a921b2c7758e11090e45ec9c985f91a7617dc07f827704da0aec83a8401297a03bc855405d81da) (q (ReplayFast.packedGroup 6 0x5b34065854f8a9e2ac2234d1c7291e5ddc01f80ff0bd611d4245934f0166014435087a72ff6228c10f80370996160c01e809d0d021884a5594b30532018c55596cd071e032c7568ab108d211aa310d021204a40bc7c1902b00661834a4f923d206117ae8e395788bb340fc21f90328bab413c7c390531f9210e48064583a38e091a028d1c7048e548c3c980510ce6597c2c18d2b006e4fb48e380ff007a0e4c7c2903f208652e480f960d24fd160e8e3803f01fe400407f86710ce6549c8e98739015d0146a478583238e156cbbb80b3036e19ccb2f8671007e03fc01e853729561e6c5af805125c6089cad1909526e5160e2ad853707b1156e8e397770d461ef48b1874b2a7a122cab743a5874e0e9407944598b6e5f3422c454189d24f0ca4b446784063552076c39b01d903f607e846686cf1ec4397415382a60d9a1d7c791075d14ce3dc85828a1f076c3f6405181fe0142122c3590489135610a8dec883b140c2a0441b854e254a1ffc3591d510ede26e8532875f1e2448c43a182aa188a1cfc04111dd0e5615e83fa84f7042c26e811c82931664128859d0d7a47da06ed70f1e8503162658acb08c232e4062858f0836125c24c865501ba1e4c9449527085d03762309790818b1184c0c894d0cea3c54697841d0e5a125c24c80c52f1500865ea80dd16e600840a48c8917ba2bdc13d8bd901fe29ac3ae81d38d524c8c0e989fd117109ee0a48bdd00422bdc06e8b7309b20eda06ec02102922f7457b80dd175e09ec5ec875330a202b213dc27b00422bdc06e8baf02922f74150898313021a043e086510c42623213dc14900422eec3aa8021029232245ee875b15ed0376010814919122f7457b80dd17761d6c3aa40dd877626044c1802102923224150827b1706010453580dd0a6e2f6213dc14917ba00846448af7154a0a245dd8755075e03fc53589011782135405b414987422f6402093ab07fe2eec1ca839f16e600841e181492b2a09ec57b86f7016d05261d08395073e2dcc0208bd9275629ac1e1802115ee260c4c08b830292069c90186570a9209ec999945f0eda11d428785a087ff01045358395073e2dcc1e1872707422f644c18981154a2e0c0a492030a925b8a1cfc39507422f640108af7073e152413d9333266a11445e08753014625ac979944c873f0e845ec802115ee010453585eb27150e560108af7175e0e545b9839f07fe156c5dd43ff87422f6426c87bf0aca008457b8baf072a2dcc1d08bd90eb209ec392930f008229ac9688b830ebe2f0489d84610cfa039c26481db121a14fc2ea85d906ae1efc1ff8f051ce2143c2f4895a8ebf0e845ec802115ee0e545b980a3310e51323acc02115ee2dcc1cf83a117b24e2c3a94395872a5de45dd463d936a4f0a1cac02115ee0e542adc753074215dc5ec43a180422bdc07f8a6b0a6e2eec3dd855b175e0e547df875910d209ec45f8725074259c45e0455b8ab6193c39383c32681188607f8a6b099613548ca8bc08ab703fc535802115ee2dcc051931f178251343f491ed0ab62f3c9e385eb876202b22adc0ff14d6008457b8b7301464c7c5e0944d22ce219c32687bd0e4a157c3b5838f1f7e1d7a1d0c55f0c7900862f58bd901fe29ac26d83a1177600842ad8b728bd70e845dd802116e601049d5855b806e2f741d693b287431d741d08bd90eca46ca1d0c777041600845b986310ab62e0c0208a6b040617acb0a802116e605fc1d045eb840600845b98631013a030c05994ab14462f040738ea503ee0e865d78181074250dc5e7455b80422dcc31892af175e1d4c331855b0bd602742a4862080434f3c5dd875d006e2f7401080b70a92152c0639387179d00860108bba8ebb1d7407f84d917b11d9607f8a6b04060ce401b8bdd0a6e2eec3b280c7015a51bcb0a8869030222fc3be8bce8ecb03fc3b28a6a8efb136ca284777806e2f723b2c4db040e050c2b38b730a6e2eec9d991dd071e4f045d7475f8a6e2eea010c02117b91d663ac80370dee2bda3aec4db14d51d665ea80ff0eb229aa3adc0ff14d60ebc3acc4db016d1d565ec8af717762f745ea93610ea7010453543b7876e4b9a3a8c78d1c391d360cc8196879f0f4401b83ce8e971234b5e4745955a1364557472388d6137c06d470f89b6344a06ec1492405036e06d80dc8de31bc4b088c5301591bc66268c43067e31a206ecccf19460cfc68c40db81ba036a1f9c3f3105a4e922e5c4e91596069a057c0af2e49171629b95f08a3b118c26444f781720f6403740518ce619c4b1e40198032004446080412be60142259d025295e3f8a247c8bf28a1071e0a28995027a1472076c17527e1021eb019719098d01bebd685190a22145c97f848f01da01bc351855303921db42d0903f20860264743406f8a3201bc020848f0a2e144428180ed09d22b2c04340ed8082145c03792ff091e121c35181a7207e407c82187071599021e7c290f31eca166c87890a521d643b439d85ab061a2312037c06f25fe40fa037c06f090e03b40438f4481db123c820408780de11bc81b85a5153a128c205860d29ba1f447e382130b8e203435584f700de00ec259846f01da5eb4a308a9d0906121c81e81c709c208d43e1981921364cd43c89205010d13de39a8e8122e5021e037803b096611bc07697ad28c2123c2418487207a071c27082353032) (ReplayFast.packedGroup 6 0x1cec15643b188f6121c260425d898e11d4264420b83f6449c8f7825c81db0ec40768bdb17a6082c010804114d2083c1df8339172a1b546b88bad07f60eec07a838303a5082e1d980f515ea00845e980ed17b61eb40208a69172a0ec410583bf06720cfc5cf81432f2e018c1c180ef2896027445c8d6d122223d46788bcd0a96271a1dfc02101da2f6c5ca86d5008229a45e98203178a0e0c93c43b181da2f6c5ca802117a60ec45dc43b395ea00840768bdb17a64f3c5dc8b95076318745e2439ba43a127a0e9c55103a503b601b8041070600845e98b950aca29a4426944b117247b445b885315ea0ecc5dc87bf073603b407a93c7179a1c94987822081db159432b96e130260efc38a8357175a03b45cf439b87360ec45d68b710cae0efa1d9c3a730bd0e76b978ef48703285c6b3429f8b3a0bb414f4013801a50141ee8a4f0b6e487493b92ff073a5f3407f85f9303e2b3c2e8801307022dac1d9872b0046069ca5e843a87030f7400985b7001a607c4c388ed2f99004e56785cf0bf22f24009800d280a293c2db97cd0d321a741608589053e0e0429b87e687bb0e74be6800d0ce60f7434c869d0bf22f242db8acf280a0054be585890b9e0b04c2385f716d50f763d197cd076647249df800d303e00345e494df16150ece32897cc873b5f34006981f0f7a193c5e485b7159e50140098015130e1624be585cf05821c9c9e586e10846473a162cbf3015a29c43698bfa851701048c4421d858a09d4a3081cb058a09d4c09923f25fe00e499f80710f0e087428885031cc60a2a10ec1cb058a2a7499f8789284a1e9c15782bb04ea0a84845806320623d5c7ea90531fee059410e8f96858b4bfc01c921d00f60154759421d8c1e16b4203802f0426489c8a98821299621bc43c8873033245f43f288d729e252dc31c82c7058a279c10e83190b9225c466c41cbac1a072ca30428ba11208d484241cbac1a2a748fc908b00c601040b2815d02d24cdc7cb87a70f121efc8ea8e39211240c47ea86ff0b964f0c14581cb306203d434180790bda2fac61e8a83181603449cb831913ce22fc39b818c8397583481880892fe6063c1de917b01f2414c0e5901c85170f6c2c8954881cb325c14580e48733132c1c1853b177d08f62e885b08343173c2d8411f87d2004476740f597fa047c6198041150230e41d98c33185230e44ef811f03420104540820307ca512c45d88bd1036212447f9167073230244ad806301ea032c06884f917d208a411e8b710a620d2c1324399867e3e0cc3893a8823f0e64020811e873306841cc8c1b17fa0e941c883a9040e304c7258c3a87332ff41c7820f03420f749298c3b076a0e741cc80f287bb30cc61c804115020ece1ad83570765068661980411502050c0798bfd07ba12941c783b5073630ec60981a1187112961ee8bfd028603cc0958c330082141c28a89df07ca1294617945f1826200c61d87250f7e5ec21eec14300822ff460d83a5023f0f9408f41a1834242dc1d9cc0907ba2dc21cccc13070b159c27842eb869a17bc3a383f50efe4e42155c7d50f9e0b2212ec5510cd2028c0d2415789e64acc2e785cd02ad054665082ab04ba138c0a880350c462edc03889ad0e72022401281270286159c1c2959f0a490aae12e82df0c462edc0a8807109c600d468a82070d9600dc35e96cf0c6a1b6401293fd05d6333434b86f30e1a463c682425d8c462edc0a88275006e25bc0a1825d203a3e5c17f931a84bb18843118bb702a201c42718143006a01040ae80890a0a452a0a8c4e302a209741588c1884bb00dc6508d1709c6054468a82070c462edc0a19095199a1bcc04e833f2bea345c1d9827f11fa20ac15541518ac64fdc68b8623176e050c1cc8db31942081c84a81e70672345466686f32bea23ec423862118320ecc47e88f5120a22944b784e3008234149d4852928920b7c27582291b5a054438a86b11a26030c353825d0a4227822b1c623176e050c6508207212a333468a8ce7301a17f21ccc2070c462edc0a19095199a138c06380b3018652ac60c8ea50f36158c6738ca107324f22311c2550c42485c2714621818e138e01b84e30c42333468a896f2d9e34541ac8bb70be6010455f80690672099c40e890328d23412310cca11a2e18843888ce68c43603468a44e38ace18840a182070386138ca3b92668c43050c1038ca10ace070c2719267176e34541a585f30c4200dc4b74621a5fe432a2fec0371a2d17ae05696f3015a33ec68e4397adce0e5a210d21d084245ea2c1c30f1f01096e12d935c8ac7247c3e5455ba80247521cbcca3072e32521a0c20504062b0a19dcead06820cec1a48cde88d312c424f438d933e172a12ec6731af9070647b9219038107c61548cf68373044c18a8562836f1cecbeb4051a38e00fc07f80510b0617ac0db918901924004246855b2eee5fec1ec838b04ba022493f41b780a2471ca4797fb2eee548c01b80ff0bd611d42c1803d0d02122c234960d0d8206dc0dc809905b607c46958393208240cc762838d122506de234960d01fe160c2f591c7007e1384113858f2be606dc2fe944088d317ac2458051238e523c35087a72ff6228c01f821f2a4600dc07f84750b0600f434084691e4e0f443109021204a40bc7c1902b206200cc306949e8c4302cc01f80ff007a0274a5594b31d4a))) (q (ReplayFast.packedGroup 6 0xfa413e80050705130e2658acb299e130a326c4cb0ada2b2a311caa71542152c54f4621a9ae0f4a04ac3ed15e650e416980948c3b120c0d34617855e1bf230ad81f00262b3c2db82af1309182690e804a8c0f0a241e0817f27761b1450a45fd89164cca2fbc5990ba6545a1d5c3d307f23e121d2c3a507550e4e05c817f07251746a5c90848b9b5c2434444f59bee5fb427a452d8a5a5d7451c854d15f1147e28f876c85d317b42f88020822f045c174456f8b6a15ba17cc0e51ab10a7e14f941105f1094e38087050e0e094a2e4cb2902a603b22b1c1451d1d124e0938192844725aca01920281cb45ec97f937f0a32145c072806f0082088c30481ca844717048bd851125fe140c2b1851705425534111849308f63adc814902f20563f8c81286ff0ee9088e2e0851922f6144428185630a2e553416084791e4e4a32072c5c1008a45ec15d82bd19d2010404b85c9153a5534988819302d21734111927d29c203944968eb108c6231a111c223034d17368bd82bb057a14442e085190ac6145caa692ff1f0633548178fe31e865ea437f802f0835172602085c12a9a45ec91f98130a22145ca3082bd043a069c0628e3f0b920c3481545c98a3223c22d9d089061a3e4a298cf270a61158e8bd82af00de0acc97f86a30562145c2e0954d0082518428c96612eea52f455481ca8aab4c6c2a7c30d06023e0229dc53b306115064b9825918325c4498a89728a771c1c90f45318132168459644f9a0f61c1c81443dd87a60f72279c0c70ace0c8a15cc2b923ad09ee012893d05a90316062827a89e303b45bb8a592a1a2e4a271c85505ad06ee0dd88350595131e39292ee86ff298c9d18e74850319cc6f242238e462ac2047c08f2fe5055e25185ca80fb138c263800d1a4a01042e585b32cb201f412e851b04ee09e46d9407d89e6131c020800d0b960a0469285050cda146c2e985130bf2145c03e8157093e1284b3085a106fe2d5c5ad8a51163225b415086170445138e26384e3013a09e40ab84c704ee01f400680410a26145c24f84a109d2349425a85b32cb2100427985cf0a36174c2fc86cb0bc259841bf8219134e4cb427c971e86ff15041bf44e389c6131c0068d250a2e132c13c905689c7131c271827909e113e655880db2f8611aa278c041098e01f400685130a2e11442d996591a4a125c27484c903da146c0ef827702dd138e2718505098e146c289851700fa419482390671f1641ac08a85ad0066106443c87fd0262066c0ab903689c7131c0068d250a2e069c23a8f471e9209e47b044c7a5fe16cc28b860319c2055c00944c1992a324c9cb8a98894b04542aa44598ba616dc2b74015894a17e43de800d00264bfc22c92cb0b6e0f2400a92810b1229545b544a5801a35da21dc9d50b9510ce1ad819302dd108e0e9988c86f31dc43bd868c86e30dc42fa422d843208b2125ccfd04950a0612093c28497092c1bc851705010f761fc806e86f3108c020899322f60a0630a82750c2a09dcb92861504ea185413b8423050201048df84e907ba128c2398485091a0de47768eb5086621bc3e394af20063b621bcc281008213a42518473237e123421d87c706f23d2ca578fab1e7d0de621d87c7008246fc140978b09d2128c2398485094a51042219069010a52bc22d83791fe5129602091bf05025e2c27484a308e612148238085295e116ca208fe706f3181c1bc443b808246fc140978b09d20f74242848d091221bc21d84a5288212e4afd84c1206602e4a7d81c889830f646b183ce894b110c6de908888773d4c2218f4685031214140944088673be46de8ee8850301048df84e90ca612142468489096e0a0401b9689268653ec3cc85a101e649fc5b2926305464ad2140cb2b008213a48df93c305010f761ee915888470d6c30a44219476299c2a88a6c8823540ca20440f8b6a1ad20a9c143040e054c4f7807713710ff626b92508497092c32893508497092c10383fd0a6e00dc32880510ace070c8e1966084971934125869b001a103a125c00d04961a4c207c4212e49092e352800d0a6e092c20786510171103e242927e87fb1944a7d424b8ca20f62043c24b00ae021a1fdc0ad1b7e2d8a1f4d829047a4eba1eec0a9096e117a1dfc675081e42a21d9c0410b950ec615e9460873f1e1c1fe4399808238fa156c169127a064a0e5ce3f034d01f6006807c82132eac8f840d5807e1e2c3c487a7013a03543de87bf0b9609741d880cb03ce077c0f686912d9a09e42a78dfa81ab035406380d503961e2c02882ad0b95035606a8089281d035615f83b301aa121c97f86a281ab0ecc3e0839f057e1e2c54e913705ae018c01f803d0f0e02741cc84cb0d3a02d42458475000a2d7cbad816d24765d540b4873901aa054c14b846b21360fe408440d581aa008407791308733069c1c494210a420e640b6834d08650ece2e5839fa26e072c01f878b0f0e027412e83b103ce077c1c5869104f24cb41fc975723fd0ab601e91f904ba0ec40f381df082241720e5ca9d0f120aecb0691d5073e47e4028803f2be654f41c78063007a1e1c3d3809d04de567cbaa905d01121ce4265848b09d212d4a0780cb2eb657f43e181cb09e203e45aa84eb07660ab45fd807926990ece1e583b315c62a9c19f8ab287671cec2a5840515a90ab649b80f10fd61fa4450882b0dba) (q (ReplayFast.packedGroup 6 0xe4112859328ee01ec0278169008219b4a8192ff02ba05b454e833713f6016c8ea92c115be052c491806e866f4874020866d25fe287214ed2ff05390b4e2cb842f0a3909e612580a711460cda0d7cfcb1f12418421c900e829f010403186f1156211ac06d80d105a64b1c4f3405582ca2a74020866d04f216bc32885cb034e09d402a80390bce5184072845d0bb252f40a78207295626b40d78495018e12fc1d783e5075a19943e184ef08aa49021d6c3e5156a136c26e8151075a351a22ec0410cda09e413a8299034e5184072845285732a74020866d04ea09e40728055007251840d385d9029e16bc328845d0cae159415c8dc10c651176072936288a752f42ec41e383c604d220ec7070e762d4a074c04101d102beb06917b0b7e5a2405743d5868e0d2401043a18aca09bc1d091c5002a5dda1d0c3a104de54f4375940522c50e86006826f22c609bcab7953d0dd50b9600686a0803b09bc340810d1d8e007476e82e51d7a4a2c5a8874c86d7032c0eb94c286634b5c9b441d584de00348b1866f11465ddc13d415784de228a090c77f06fd021e4da8473010d035e137863e81ab010401f82bb242a164c00c92172be64f8489b835b0dea20ea047d08721121cec840403da8820754b924019808200f400c8f83057648542c8917b291e014401f953d205e408401980d5124e035c047890f10de1f1c0ab84b281af40848188f83031e06fc1de97a9116a30ac80440d580320aec8bd9109079e0d7cb9e8041007a00647c182bb22f64084203953d2062523c8179109205a485c086826b1f8a084c2e3843f034e122c23a902b204a11743069029107e402404484928033035c15d8041007e0064059c089019100661b581a7007e0aec06b80192a7a010401e917b091602cc012921704d648542c780510a4a52a409381210ca20cc41c180d525850e0e73480db15621bc4257846a86d7132c15d917b01ae48542c791092952417206bc2bb242e45ec88480d722e10cbe7ca94b921150b5e0598041007e00f4a594263a97e538a108d3330c4a2e3c9c64185810a0454229947281ff1f7448440e984de0e0a03bc19100ee01c49c9815d02d209bc1c483a108e21524270800d1146132c01a80ff00c62a74b66851301d2084414a975481d309bc00688a3153a3ee4b66821b01fe059401a802501d219cc2dd82d713860a24197827f055e168c1fc83ab067611ac558818509f628cc13182df116e22e442988f506d60f545788ceb248632321eac1cd061a438a0e6c0ad068631f2074c0ff006a03a40c181cc874309bc1c484e1001a228cbbb803501fe127c04b8025153a086c7dc8371240e0b0407481830c410dc6137849f17fe13f4936432f85ae0a2415783f9213d0be627085ae83230a4c27094f8806b00d401dc0c700a100d601a807100ee26b4b0a40358076081c0a180ff00ea2dbc0c88035065e0bca01ac17f05f200d4348432f8286055407f8b6f0322159ca9591f10ab6179429241918ace01d401d814304de03fc197853713f6031c93e937707424e1c0c385e50f121e4437d812509424ab40c88524865f480433b42f99ada4a9c33b403b8ace09bc07f837105f219c4bc480350076128217cc1a701fe287c03a84d1065e4bfc2f282f886e303fc50f81430aa6138491b832f84de031c9c3849f259e11b2167c56704de14dc0638a1112c226a424f832f0a790a562358ab10de227cc06892d30af509ee1378574839b14dc1ee83f907a65d6209cd5490b82163c54e826f1146475429b80751cd252a46fd407582ca01d40e686a502720a84137921f1f2600e491e822704f6422480c8df1209d089e746822680eb1014352869b04de059403a98312972511a03ac26f027205940b4815d039a1a9454e82a1127a0b3c29b916300ea079c0278295053600e4a9093c3004a10740944295953a05a40ae82a1039a01d413782cf0272458c2d7893d01fe13845af82950a8d09ee150815d039a05a4167893d027200ec0b286a5153a03fc13785af0a6e458c03a84e10906079c027818716be09ec1ea83730a0604a20e6c1390b5e00e40b286a5054207340a9821e839b132c1b88405302e04e434d82a104de03fc3238f1b039a1b0a202c2a12a950dc6150954b1d021a9454e81390d3609bc340810d000a40cc81f8fc72142410c2e384190e0e0dc20e6c2a100c6073407782a908091a9615080508d370a84028869a8aeb15942ba469b84de484409c86a505421a6c4e797548d4b0a848fc82a1007245d42d746a38aa60392350d8670b5d1a6e137805124711a6601f8bc88d2711249db963e8cdb00e4bc1411f84d2047a1f9c0ad2bfe096498a83f3194107661f181d880df01bcbac46698cbe479a328d3c30b95193e0a18567053116ee00692ac8b5f09bc351429384de0e220d4c0d103520a4c41b83170fa909be328826e882b050c2d7426f9a6a1054265826f22f6417227fc48501c9105632891fb0829007600e9117088661e220ac57304de10540d344c3849609148ae426f8ca209ba23cc00d04f909be9a8800d08f2092c218826e88f32cac23c418383061ce2092c4ff024a1ce223cc4790986540a23cc24b08f20034595827c88f3092c26696030096146423c84e11b665992261cd3b0496194413743e98e8a136c26e8cd6870711e426585bb04962b2c07284c31656) (ReplayFast.packedGroup 6 0x664059800b00fd020e01c923d0542101c2df821501063d4c79c8f550b5228bc2e3860f10de21cc40888d70d5618e439a86e881070664041915300fe421a004c08100de00e40278071009a000c0b290a10ed2016c00792ff1e623e4c7ca85a9001248f4c2682a11efe183c487882110e60d7c46b8df88013013c12a8165009a000c8508a9d1ef601bc97f8f9301023e5421f81a70b523cc4203803900e21da402d85bf0b42127c7c280970e820aa40c9841b01e604447bf8627121e21c443780090ef2060c11580fc810301bc001816500b64bfc28685a1131a02047c28f311f263dfc2d482a31b110206027898d02ca000c02d850d0b42010401c8071009a01bc850876925fe05b40408473034e2d3c0628657057202a2040c0811e863d4c7a28a2f061234b2040c081145e01fc43c800b29d5020681f902d20d20c249318e0e80ff16a4202887080df00e40278071009a000c0b2876900b641340b28f871e8e066497f904f2142003c01c807f00de0454282904a80ff613407b8fe720a2484c413837d083501be0b28f871e8e06640b69021214240cc184812f0fe61fdc3fa88130fbe2144726804f1fce05947c3816d204240cc18492ff209e2a747e485c71e8e003c12a80412a96172458f8a4105420acc2f68201300641441a78009010201fc341831703b208da001c05b009a013c03892ff02da059401c8a9d00820274a9e80890532064c017913702220a8415f806f0006413c7c38fe71f92414482691ff2426085430785c703360c243a08e5112b246ec9ed8dc10d56475417a8b1d06c24032001c041011200e4027816502da016ca9e8299005e0afc1508193022244dc026807125fe05a454e80bb1f0a3e4c7bf8f951f221d0490994b111a6236c8be88770c1e3e4c487843f0006069c25582870bce10ac25c836117363e0205dd53d00de00cc05980bb03363f9481f90411f82484c51789e510de21cc23a87c711ae40dc3b994b0817700cc81e90810612078a059c0330262467443a8a2f121e421a037cf83205a408430080330f9a28ba02dc04f02da059402d806f1f060064a478f2705320264300876d165901be020804f00b602240c98165009a4bfc0b48a9d00de049c292406f8222175429285cb0c1601bc25e84b9291e125a037c4ab19ba3a5202dc04d009e01c497f816d02ca00e454e804100b616f429285cb00de02ec07c80b3121503e609386c7133e0efa05dd4a90972166439c8189024902ce2ea925b264210d40d7406f8082172c0b48499012e064c30584bd20b9016e02085250b9605a4250849f096a025c3058192809b003c027807102da059401c8a9d00821a8c27f80e50b82121c28b850308de1da44bf865122f60134157809b0de22ac423580db0176053a026d7750a6100be02080b2801f05b454e804f267e1e248ea87bf0f0e4e4c996807125fe059401c8019001e1b2c2df85170a26141491e805d25661da473183bb29520104017925b09560e04bad402f809a00bc815404d846a047459c810b26265f0c2cf402fa62e405a007c039009e4cb4324816d00322a7499f878923aa4e4c1f6825525fe0594020805b043a00bc037830d009a172c2aa8f3113423e4c1978f7f1ef6267c8e885a7042a183c04185c702223e3c23e840d0d5a213c46991e7101e0d448d6822f1f22003c28890a080df05b497f806f205901ee157822680df05b40b28f83009e4e4c01c932d0c9208743518a9d2042469c437802f267e1e248ea804d0aaa3f148178fe323a2171c23e9028809b0abc1138554805f00e4027932d0c9205b454e933f0f1247540b2802f009a0eec179811100f6016c020804f153a05b499680390c9200bc02682af09c64cfc3c491d507760bccb1e811105ea166410d91d105be4e4c71f80ad0f4e0e3c97f816500c61c1c037841701ca0f9c227887d1102214c45e84c123b22a7ca258cb480df02b438389a1145a413a026c16d153a013c99f878923aa4e4c0208e3f015a00e4996864900324bfc031917b01f2089c1af84e3259214ec194402f80b6082c0279393008238fc056816d265a006497f816500722a740378707005e3eec7cd8f371efa3ef47d984e9097212d410b80310946267c7da8fb702220132017c707005e37c484e84e914de28b2105c04f2726059401c804101ca140c5aa84e8805f3ffc7b88fdf212e446c27484b9096a00bc10981130946442c888804d809a06aa037c16d02ca1a8c7c190091b4e408202dc16d009e4cb454e933f0f1247543df81692726095497f815d02ca010439c8aab052e5a4c1eb8395043a016c088860b0aaa02b471f84f900de01ee3518f83145a4082037c04100c61c1c4d08fd1203237c418a8815152e1a4c642405b809e4e4c0b6816902ba2aac996933f0f7e1ce414b83d7072a087454e878923aa5a4c0b284330aaa013c996815d15564cfc3df80410e720a5c1eb82af02da05a41ca87870f16025c314821b153a1e248ea969327264bfc02d85a3146652a4281840120b9016e027933f0f7e05745558a9d00821ce49c98e3f015a05b414b878923aa4bfc0318809083e016c224844d080e17b45948aa3139632f464a820b1989016e20f8e3f10fa220444f88bd24f658fc2ff404f82da059401c8a9d00822dbc10f804f0a6e0a740769461055e04dc16a82e909e1013e97f8a9d000a))))) (q (q (q (ReplayFast.packedGroup 6 0xecc01b824b0c06014c00280412292021c0d38485082212dc2ee95830b0e1e64a8191f70b461efc17684bb24fd021e26580e92a065c92029c26f0c0601341d981f901da00840d38485091a11cc251824b04de0ba4208902d1c56413c8348f53096e021422f90891b7a21bc3e3845b0c22184c1294041904a0102026c24b076209bc12580870766191432a86570f8601340d3839900a60ae48fb84c3261219d4322865521a2092c78e81a701d20af415f82191e4e0bbc28a942880a7069c074824b000650d2026c26f076601341598900809b09bc24284890caa19141d9808704960134b2c86790cfe108402991f7020a329429281652881014e125808704de195402696590842191433f84852d16014ca20404d84de121424684890996195c3e186550c8a021c125878f09860cec056832305fa178421c804d1bf50cee13784890996195c315843b0676112434b80db0de20d041fb4449849640ac81882bd0e7e407a19dc0771a96352419d89631a3910ee242848d08e6122432b82a1049610ec36b86d5067640847a1902520560af40428b09203d10ee137824b20621a5c3e289a501b5021ea81826f0c06092c1d986450caa195c3e180870996121421d89fb288253848fb84b70bba3e8221dc26f0c06092c4b44087aa0609bc0d380e91661010602080868873092c21acb2b084110ae31a85f68843000c13e40418cfa039c020440584de25421dfc3bf1f25100600483eba2a20faa1fdc539172500e601c8c3087d30f1c57443e58a924e1c14e41ef84de00548b1411b83de3e0a07ec70f012d02ae0a18e8f004a046cb4b407f8a321902038c34b0bde223c3bf84e480ab015401780fd120e01fc1f28077071e013caeb80ab1252132c2f085af00e10f9e33084cf2e2503f603f83e5071e21ac02a802f10da013a02ac04f00fe0f9403b81930a6e01c412c8a0f03fe03f41de805487cb01dc19f8192877f4e0c0d340d7840201ca033c1ad00cd010602080d6870701041c143af8082188a1d6c04114fd0e56020864c871b010470c438180821942062c04101890df6020863e80b3010402c4371808210ea1b0c04107f50d460208420868301041a0433780820e32162c04105890cbe0209420865b010449b432980820fa218ec04108010c5e020861e862b01042ed42fd808216e217ac0410bf50b56020831c8573010427742ad808226aa151c0410a410a760208abc8533010452242978082393a14ac0411a050a1e0208e9c845f0104a214227808250e2112c04125f1087e02097f2843b010489b421780824002105c041177d078e020859483b3010449a41cb80822a220d7c0411531064e0208aa68323010454d418980822a820c1c04114ad05a60208a3a829f010452f413980822a12098c04114e104be0208a76825301045414125808229ca085c04114e903f60208ab881f3010454640f7808228fa077c041150d03960208a948193010454540bb80822a3a059c04115b502a60208ad8812f0104560409580822a8a045c04114cd02260208a928107010453d40818082290203fc041156501de0208ae280eb0104523407380822932038c04115c101be0208a9080db010455f405b80822b0a02ac04114a5013e0208adc805f0104562400f8d5e42cc19640098a5a2f4451c8bca8007000c2b3800900da132c02d800f0082172c001851125fe05b401784ef0cf500be017800f009e05b454e85e92b36064c75883d2801301b40278041005e00240018511001e4bfc0b6805480db00bc02d800f153a010432880030a9205b40b280630ace144c0368f27015a16e42f68073012a328a036c041009e016c00185670a02069c2388489153a194401780090a221524007816d02ca00e4031806d00de086c1e9809b06be0a54964406f8006159c017800f07b101b60ae8039055e0ab42878227025101560a98452805f1594001400980b6000c288804f25fe05b40b28039153a01042458055006e00bc89b821b057e0aec23f80090396069c79385d90cf601b417e83091f01015602080890006122c28892ff007201bc06481bf00aa4172037c0030916144497f905d0576000c245805480b7000c2888549001e013c97f816d153a09bc2d788a303224754037848b00b501be2d784cb006a09bc0208063306a0a546fd405b809e4bfc0b681390006144403b404d8bda036a005c48701c900269bc91d48007003c027807125fe05b40b28039153a0104031800304de00d4bbb85af1146064426591d50016002404e83a1090e11d46fd975b21362ac423580ef1671002e47884aa8013013c97f816d000606441378009001640ac840904d0a2e1742005d2ff009e000c137816d006a06440048a9d11463ee48ea813904365ddc03a800f00e2059401c800b0d46140c0ea846b1cc60cec59c8b430692285a005c26f2eee1a04038815d24b6428482790510332484c0cb8fe706e20ab2004c4172eb6496c0cc807e80074bfc0b6816500b6000c0378009205642047c8804d210614340058879145d01360b2804f00124bfc840816d205601bc01c807100061da402d800f0b523d447c88a2f10f221cc46b800b247a61341508ff110420df4a58400b9f22168481e83091a410026037804f009a000c02d92ff02ca2a7404080090016168403fc49f0166025c045400b807261340418ff31e7e) (ReplayFast.packedGroup 6 0x229c06582390e7205740bf818115562e2ca18841f0992114457f8037149508e602093bc83af0a1c0d384e1045e326a078c56503ae327c6508191015a328c2f697c3050e58fc45e88e70d1216ac365829704b20ce41f3837922ce22e48f688b7114e002439a876d071e03c401b8b1f014645cc1b640f1850e32840c880f12ad6018c9de8b1e83af32840c880ad194617b414b97150cb61dfc143963f117a239c1f38c9b062a22ec4508239020a075c64e939f06d6107c17a4239813a08e44888b1e847302b414b8ca1194608e411e8c9b08c21dbc2f68314847b1984b8a423b87861c9c0a34239831e08de11c8ca319420a5c0c880ad2e2a198464d841f0bda0c5426f93c3034e60ac11b4239963e328c6538239163e32840c884df194e4c8c45e88e71b7602b211ccc43194632840c8939517e6137c1b8869f2252323211bcca10f6e064426f8297001202b4b8a85ed0b021dfc45d887f088e105c11b809d056d08de650819109be0a5c08281d7273e3272117cca1043e558c0c8422d8ce60a249b58003240e0b046d9823b023e18540be8616843f1ecc056407580ea136c5a242118efe15f2106cef9061e3b0a0fcc26f0655003e183800e83eb0abca9041ed828627ba0f4c26f1375078e0a19260838b0f3425641c382860b42011c143004506fe13797fa835b09bc956419784de16ea0c3c24b178505f6137977682f7084c0f44151854e065a0a4c3071045048618389c08187164c0a440b38b5646ba054c35307e102960cd8dd480ef09bc5ff406785520292027c1e70d4d011e13b801d0c05010601b801d0672050c2b3806700ee010426580eb090e11bc0e4838f009e011c0a18207038607241ac969302fe0f44251851702da00240c782a11e820abc38992330fb61f1c02a94af29ba3fd202ad06d1f160c1c8084047815a57fc1f996c3262a0fbc14b404180ce384400e816d0ace019c28b80770672002410381430392070c9c3817f07a2069c1cc921d055e0d64b498329008e02a49a6922f088a0e740204047808e01546db84dd1a8d02a636a980d1e823be484589211fed01de2da840f003a5ae40a18077015211ec1ca81a6815317e400482070286070c0c39387093a35a430c407781d6121c23781870991019e00e8d0b00ee159c0b6815f003a002410381432e4a03ac03381c90386061c24f817f09620f4411682691edd019e00e816d2e4a03ac19c80c71bf612e40338729072649fa03bc08b000a0ce45958dfa809f022c00e833900ee054429983ef10ca219c47f88e7016617cc0618189015201c402740c382a201a4100836f1c3902ce29983ef10ce239c6a280b305d224bc6108069040231cc3a88d2680ef0d74045801d0672253c061834102422cd46a58d1d00ee24bc2be806928b631ec32d820d1c3904861a08207094e3ddc68c805b2f7201a46b78c691a024f0c07382291b5e09940c0881f091e343a061c35d02aa022c00e83390012050c2f9976f207e05ec09081bf035a1e6c061808f066e0014282832482f7346c1ba802e82435dbc4a781212896080c45d90b507e504860c883e52c99022e00e8339006e05ec01081f901da05f40e2802102a20fec0458b9313ee080409041c584b2080c117417da00a0964bb78203029d05ee17480ec820f133495d404782a2136c017401d8ace050c00e81c90742004cbb98106803b07140a1853706720024103838f03c607b415083cd018e070c0c3912d02f605f400e825506b22aac1c49777099608449788269043226b40308047083e087c0fa846f09c21afc21487a70b8608dc4f195d709ce32146579645195108de0a18207038605ec1798171270e063c9a68f4124e248bc38992330fb61f8440988b1047208dc11e84a707de0cb42ab886510d20c7c47f88932bea4e6c693423d82a20a74669854b0406441468741f58286081c0e1817d270e08f425881f4847b002424f421f8a0a145c1674211855e07b200ec14303da031c0c382810286081c0f680c703864e1c0c381e3014e0074193859d05f2002430c839a803b07b41578211014e3f640a1816d040e07b406381c3270e0f340f18009243a127c30c8e79003908460a181ed018e061c0f186712812050c063912d2c0609e20f6c1c50a6e0f3a0f1c00d038a14dc1e780c7014e050c103912d001a607c52e85b7134507160a1820702fe07140e183c100a1041e29b8107071e0e4c465410783c616bc0a1853707a2081c0bf81c3090e138419c81071bf5078e0b68143039206ee81f8ee70886111444441a19b420c72099c3e306320c6c0dd410589be621c50640d783c627cc06b8316817b33140c983b7194d021e0c884dd1945013676181331f0d01066a58d3f1a89005e26f988880130134020826f182a021c00b804d04de0104bc5969101ce092c0ef8009084216f400193df0179005e043824b086a0134020826f16ce5e2c00b8009809a010413780872c0600140fc81a7091a11cc24480ed00a60ecc125862b2a0610541748e3716ca00241a88211266a3fcc49280a327cd021e04381a7090a03860019440810f132c074905c8083013401b826f07660104b51823d06fa038410f85b10ba6092c0d081ed066a0e0432196490e665f6c2b2808707065112043c21f01e6460c2d0404180060104a20805381d215ca020c24b086a09bc02686430ca6)) (q (ReplayFast.packedGroup 6 0x4006848704e5003629b8001034e16bc006856b04160cbc1a682a2801b012c5959056800300046f780030526000424380010526122c000803b052600041d0800d02fa11d402882bb056249fc9c981968003000c0118001001a1334a204067a08e110c7764035803a00d2011c00300460c44149848308de008c0008045001a1084120823f0b82433c0339837080a024c94b89c51b2e2ce428b85190a061c1c1a480dd023641b46fa907e80cf0a4c00698670841008e011800105261a7c2378067001a60dc202809304de1a0413485c1008a45ec8c2822b05420abc2418503140a04fc1d583f90ae201dc2d290371e8a16847244077a1fa43a47b580f121f1008e2e0800d04d20004903917b230a079c15780450456019cc1b840500460fe47738093087a40d2033c00d000260dc202826f02c600740fa822d07b90006137806700ee00047aa906b04de0a4c24190830a0641f428c80f11f29000610f8001012602cc13482208167170c74f8292800308bc001821f00ce01dc00080b3083e055c014800d04fe024c2d2817d052609bc340917b058213840ea91b502a2234c0c7917d246a0d7c1e987c10d7d055e30782a70126169414984cb001a09543408d5b1dda102c8db84d511a6235435582690b8245f43e387c903d23b4490694f1249a17d43d382c70e3a4e6c37681ce816709fc15380930b4a00340ab817d0d02067420480b2833b09fc15380930b4a00340ab817d0d02415420580b389aa1aac13485c11f7207e2000c22f0126169403b806700060a4c0068681000202cc21e802920aa45ec24185190a0608cc4ae40b39dda45ec24185190a061c4c1198ef0800308bc04985a500ee019c10f80030526132c12a8681083e02cc7768ed904d245ec76882a1055e120c8db8ee71de6234c3a089d1033a204c8b980d31c9207bc00040b3845e00a411780930b4a01dc03382930d02120c281917b0a32145c15080b320ca3e3c83c81991c9102ce1198feb20ce3e2c83682af2e0602cc81b4233854218348db8e4911a616843e382af28e63fc2117c07700ce000c04986811d6a3d2c21e8f4905ca3ce4281917b0a2e084c7a782a11c0a3d5a110c5c708ad01de149846f00cf000c0338221001a0a4ca20805904de024c5148b6508e238dc909821f0d02059c39480fb214206640a892b500ee52d2110c293001a0dea033c26f093e09bc0498003145200345b29213043e1a042898b330a02145407d90a100ce49fc11084070886489c776886f04d2021430694f51da208cc15092311dc60dcc89042219dd2412c823840d0d5a04540bd82691f91019e6768067208d087e00184790526619c10f8003001a05f414980932882271428b84830a060c8c72992970a7e2ce43838ef9087a418210fc00308f20a4c006982b08de510203bc18b08e201da0fad393003a075427b41bf803a06fca55841483df19ac9cd9767059106fe00e864a832311d42fe4093801a0be400685af0322024c006800308f210c4a2084871ea50646049800d084210c4001800d0b5e00340c88483288106460069299001a5104006846f0a06146483481ef1dfd024e0068093048e00347a98191001a09d477a4191837e024c00685af08de0644291850b20d242047c981ef81e241ea0c8c681012645ec00685af08de06fc0c89081054241a437f851900524c4c72441bf8126003424185ae8127024c028800d02fa1a04049829308ea138424580c705420e8413780031bde0ac415d903f209e065c0df8d6b20d25cd477a419787f20e1cb40865881270034827826f032e127c049800305420034137868103de3de47ba97351d8107be006826f0d02421c01882a129ea243c7e08873200e144c46b82af22661fe481f409384de065c04981ef00621a04006908729ea41a2049c09303de00c4340826f032e126c270849f001a421c83492590c1a000c81f944102ce144c7c990891be2244c80c8735085a0d540fa41ef801a3d4a049c00d1ea609bc0498681001a00c48438fc11fe5065e0f781910d0200342d784711ea6413c8408031043e065c7f9421f801a16bc2389081209e0a8434082af207e1d04a6441ef84ea00342d784712102413c0c886812882065c7f984cd13e1065e7a982e302ce4c4a0c8c00d04de421a0b9c3390589024e006826f243d0166049805882bb000c772414786e6212c8908e8d044223a41e740f19d021292071c0d102ea05cc1554087994206440ae8b1f03f6038c65180870cc2135c06980f1194e1544ac9956d087a279a043c0e3010e326c0568197028e1dec711815d163e039c33e80e319461ec4650823705ea132464f845113d1051e0c8815d163e07ec07181471945065e05680e319460644621866302ba2c7c0fd8147ae2a3282071c1ef194e09bc34089bd137e0644650829702ba1eb458f8287034e4c8c21181d3116e22f46468bf323e6459c10f84e1193649440348b8b001a05f40a38917188619cc116936b032e455430b80e30ac5051e160814704fe470462141ef802a07bc0ab817d0cde09ea10fc09d194206440638b1f043e328c1d084e1194e506c64d421f818e2c7c23a809d0d02087c07582370edd087e65086810322310caba855101e2329a0ebc0cb002d05760ae8063047105760eb82870322328410f82970b0208bc64d8ca3002e0344621867d116e) (q (ReplayFast.packedGroup 6 0x1f6c46991ad1c6e0ecc2518471002648cc033812d035501ce2e3881308fa51640ca904a80bf2d94186973d0496101c8d3886f10f21f9402f8ef5243e3f447f98049291204b4bff405fa34e21bc203801308864ad47689231042a040430785c70da1012e00680fb060e4d342628ea2807b000c06a92210b1e00f2006c00d0096000c5994057855e051a025d2ff001a1aec627400d9f2e012c97f8ef90056011490e917b1792095413682a100163c9c8188fd51eae0af4157800d05fe01247fb901d00ae11bc0d38c1f01fd015e2da92ff1df200347fb860f1faa01241098f570056026c83691d1081641fc08a81851c8a42142418c1e809742247cb800322f63be40058f5700ee011e241846f0a06421483680f120fd00d600086028017002c15d82bf007e003c2b28025a8ea1db2007c2b1001e006e4808022801f0aec00582bf2eea145c15f800b05765dd400d807d00020afc15d803f0016159405a80250dd6086c1588def001e000c2108db300be011a007c0010aca4f6c37597750dca09a401a800f0096505a01ac0350bbd006e00597790002002c15d803f0562006c6e0811105421cd415f80131bde01cc02b8565006e0274b62863700fe41347f3819b00ea069c23a904701262c4404080d10209024e1848303204240345e48127209e412c2d2877480eb000403a829907220a5203fc0010066029c307860d1fe23fac0cd8cf508ea069c03a83910531015e7f290330c1e02aa028c00101d5003e39091aa8017002c01f82bb1bde003c24580010a26069c0288bc91e4e0e62028c0032e49003e15f801300160ac415d8def0542003c7c28fe5206640f43078033121e532c053886f01321f1c03e977108ea40dc31d85052075003e06382bf0026002c007821b05620aec6f782a100ae11d40d3807f0a4a0264039810900a101fe000801300fa01fc3a08073033639445ae83032612451203fd04d087e420202bc2a100ae486c912932d07f1015e0098525013201cc2c6805180264aac02b8e508017000415882bb057e37bc150800b0026145c24385030a22031c23d81a70132014417d8399018a15b41068445210101467f29037208640ec81e85ab0ee9008e00083b2801f00041738051001e01fc6f782bf05765014793811f000a03b401181a7243a004c15882a1013a031c245847501320fac0398bd715f210045e8830f02ee5ca203fd21d00065014599400fa43a0b9c03f82bf00260ac46f782a1001e3e5c39e80739efe183c7c380a7005a000c761400f85ce014403f82bf00260ac415d82a10126003c7fb90530b5a00cc7e0890f10de21cc8be87c711ae031c245847f034e41b4a5784d309ae531403940a78b5a029a007c00105420afc15d82b105ce014403f809300261cf40078fe70c1e122c23f88cf034e411c46981b310c5003e15f801305ce014403f873d05420aec158809301b2183c306800e8127004c049858b0c1e3f9c7fb8ff100662862049cdef0a4a0264009809320a602ae2d68033014f46c44874093802616ac06c904d033618e446e885d1cae0ee203fc2bb00fe501481f407f857617840018ee724fe121c03bc445034d014617382bb1bde014402bd35d04b6160c80e405180020afc15d82b105ce50149a381028097118c1d9404784ba0eca01ac001084e0eca011c01309961a148a392f7077d00566f7800900fd004e00680031ded003600680130a324142009c063082e110cb8586bb210d0036009800d030e421a006c00d000628a2006c0130a2e422c0c3908700063bdc7ca916b1fa601242d3917b054200ac281851120fa420c20681151c26410415d82af1eaa00347228ff4802700047ca80031dee40bc01580130a06145c288907d211608c48418115061a0cf409a80bf1fa61fd4297804904ae1f64835806b08f611bc704401380023e5481780031452421c03e908b061a5c2c34a90510b6e0cf45168df11c8e045480d91d120f900367048f55001a11bc8358483210645ec15085172116004c44a8503140a41f46f38f94802700a43ed94a5033214647ca400d80c628a2000c001002a1e8c01a40018a6e00046bb80030002003400a9603243a5102006c00d000235dc0d6400d8026008c00a800d04de1e1c3c587bd07b20f4c023828926d608b402b80df028a02aa023c003008d008e2b38022808f000400a9603243a35dca204015800200540018608802b14dc00a401d83260624040885b035d005601a8001014e011c0aa8013002a0f4c887804b003a1b22025c69d0d0e2b3a01dc6770589004e0008035002635da01ac5af09c200041048001243a0382011c035037d0076000921c801b000c006400f88fe3faa006c00d0d32003429b83390742000401181670b5e121c1ae8313003a122c23a84e100764b8c000826f1f0a3b9c81f85791e1a2cbc3cf84430862003c7818401212100ee24584cb12460fe4240822715e606442f984a700d23444795401d803a0032011c3a12566003419c85170b5e13842148dfa801b0034011803f016a0034011803b04de40bc772853707421a044be80d700964084248847b03a2121c81581df034e16bcb32832f071a0a8c2f0873b2e2d012e15085ad005a53d420c8fc1204a21cc7f1847f11ae0ad48158e1f203d00ee32580b10181008e29b83a105ae186a006c00d090e012c27084312882) (ReplayFast.packedGroup 6 0x3e0c81091a710de1f1c01184a30012004c2d5803305425ea40a490090a4a478423093350966041c054402780120ce40138019005a000c01381bb004e00fc15094ec805b009c01f82a129da009c0098003007e0a8404c802d1d863bd4774807b09163bcc20e923d1df100b60138013054a000c01f82a100ba3fcc145802d091601ea02ec02700260a9404c800300f6122c016821d08863f9a016c33903c5009e013802d00ba0ce4047819a80bb004c00183390552023c93f40579f0a0aa4798402d804e004c15091f90d7645ec3718197086e3d241549034804f0a848bd802700fa000c01682a1214200f402b933100d5015e918805700b901ae22c801300ee488c02b806a80ef1aec03e843700ee3d2402b82a71fd101de21b86bb201e37c4627406b9e8e40347e481b900921f5c3f9806b0146472a013c003005a009c03b405d821e3ba2016c013288e015c086805d0b6e17042df8f871f2e2684016410d8542018c8fc811680bb511c02b8013067204347c98027023601747cb802d8a9e00b2086c3391b66511c150845900f604342fc86bb05b605ec14d41178006004c1508ec324623bd49f2805700ba3be47718707060200b203bc05d00ee48c402b810e80ef0ce403b8b5100ba004c08b922710f21ff465f8443243e015c80c41179ea652e47ab410f9dc637c477c405d867201dc827922320a6015c38393dd2019009e15085bf247a144c8bd805d004e06849118f471f0e413480682ff022632fc3f9810f0f8e2254282904b1bae045c823835f24890686150917b01f6004c150923d004e243c43c87fd0b7e017465f8ee308864062016c5ab034223dc43b9227083200b475a41a18b5651ec2c286df0e76140480b419d859a0f6a0cdc00316c9065e75a82a91dcd0656714818883230a845b281f124fd00061ad800101590576031815c830f08a40c34147a51e008a084c00b242d03a62f08229084101fe07a824f09be2f9a03dc1a702125c94074801300f6051c023cef50b4a026475a917b0a221464281916b0a2e3bcc03f8ec30e263bc477c8199008e384c1578ee6828f0424b92808f8a2e01da03dc1092e4a069c07484450a22145c047807a8213012c0c881a7002a16d40848db3028d0646364972482332e2c08c850915d102f617480ec8003000405e418780020e02062c00101890616000837081db0004076417d80020e5a07ac00101e903f600080fc82f700040d040db8002036a0bbc0010469059600082fc82b3000417a415780020b520a8c0010e610476000811c828f00046b44079800201e209ac001305104b600081b0824f00047bb412180020e6208cc00104490456000969882230004b61410d80025962084c00105f5040e00087c28203000459440ff80023252078c00118cd03ae0008c46812f000404b40958002025206fc0011a3103760008cbc81b3000468940c1800231da037c00100dd02fe0008c5a816b000466240b3800231c2058c001162d02ae0008c50814b00046a2409b8002272a042c001139901860008d0680ab000463c4053800232da022c11900c100ae0008053002600ac7a88f4b0a2e3d5c6f38897110a54e425183b28057026c0158053002601140788517033204ac83685ab0e76384c0db841b206e015402b8fea808b026c08a840d008a014c0099067010a145c84286ad014a420403b817b22d63f3a052c001022a10345e4833d20563f3c1868ce28137000c7798eb501e23bb2023c0030e26027403b807b049645ec2d3801308363b647bf809b088a011c0d3409b80520a84009809b01560abc0528ff11f9e405c9d381130d5e3b5c0f0846f20cd02ae009809b00ae02947f88fcf2962171c469847d0a0641e2052c0290332303c20d81a708de3fac28180f11fdd026e0958013039216843b68b2d181e01cc0d3903d08de40dc0788503207501ee04c80770496004c37f90891ea63bd401480450a323e4c04d90810332106c0908ff3203201ec0e4876d014a40fa04dcef501323d4c04d84831081026e03b917b054202647a980290496004c37f847704c641a204cc00b22f501de03b8099034e000c04d84451df1026e0018099034e01dc07480130dfe14642818511088a05747618ef11de61c1c18681151bee13d447b852f24323bb46bd847b1d69026603b800301321464243850301363d5c75a8f4f14363cc204dc0030a32120c04d846f090a004c02387070155011e28c80471f2d02ae39d80ab1f163e3c30686ad28e621ec8a740ab8e760c340e08584813742147798f91143641e204cc48320561464243846f0a063e0c7a182f12049024e251802280ff3be439d8ef280ef40b402980130dfe000c77a90890a3214442818f930b66420483d802b036e384c7a9959f207d01ce009838f001a3c9c2d5873d061e3cc403b82a91f2600f4001820d00e61c4c22281a700fe18e446d846f0fc64c6203fc60d08de3e2a039c00d0b420834187807700e63e4a03bc27700eb487401e40738886111430e8f8680bf45ec02f986302ce017cc318565001205642508165140a56d48c1827d00cf60aca20405f8a0e00f2026c7bf12c900f601e92ff001a012c35d804d061a5c7a025c0011a1500f6000800d000603ecb92830d061e5cf493f824b0026043401e90a116ca012c02b811f00be3ba47f3904f1f92488c024821500e6)))) (q (q (ReplayFast.packedGroup 6 0x1d0c9a480b909da2fda05cc62d010a1edc40687d10172506c2bf80cd29b502e690188bd22ce22dc4458203249a55b4ab8843d07f902d60568093000204c400f8053240622f447388b911ea22dc45388530076021c090803718021c643a180b5071e0ef49158bf10d9a4d7c25497131b76197c61140b58076021ca30803b010e00041ad835706c1014e0008053016a00dc51a40b580a60004098801f01261574488809d020a032c0de40538002024c0798d430a9a2fe400080090076021c3df80ad12ca1b2c098801f0126014cbe1403b8076007c000813107da0484049800901a247a48c980b5071e2f7c06a80b91cd2175cae640d58672193a068c03b00020fb404980d501a22fe42a680f302e6193a068c54901a2002406a876d0d964f6c056803b07da024c00081310406007c090855d17ee49e42bb8e691602573430240d5800204c400f802d012503460008131003e024c51a8d43005a157201dc00107da00ea033c0ad25da0d0c57481471635001ebec88b723e622fc331868b2a261edcaba8a07271e483c3ea8029104e0d8c1b2800700ce1c0c1a7916f28b102d6049801f0242021c10297d9116e47cc8c98339000204c433b8663140e543412f87d481370a2403b409587764cb2042c5e30cbe5452029c5ed003f048400080f50126007c04380850792014c05a4085803e021c9968093015a03b404a800101ea007c043808501d603442334085a79e040404d8085012a2a94bbc80ff084602d2029c09b010a02541dd83c701fe108c080401f81261eec1f6800101ea025400f80b50a12040406a8fbf10d222fc02940d5840e050c1c7817d038605fc9538d631196027406585490afd007e05680930f760fb404a8203000203d400493b3071e257c45e88c322ce21ac8ed83f501da0ce406d8245028e03acace88ab013a018c0a98115003e499c28d9774803f515c92592db051e007c10d829e80a7025410194512646014c5098100815f15241d781bd270d028e040810112d62c8204fc087012604844af4093813e024c05180af015a11ac0a38189188a034406e866302aa021c10080a30672048400485ed105e1fc43d4822900c60e3ca12864b0bae0592069d33b099a0562057c0a30126021c9768b92812703740c480d3172602bc0498ca901460ce409080ad01aa311433180d106ce23ac47087ef23e6505206ac901055e5182069c0dd01460ce4c098cc10f56034c59380af012632a40c4933f28c202b41dd8c930e3605d406a8c8500ce3114480827f13a6216442f8cab196a1334864934881ab4cfc3c480dd024206244749425188a08a4068882e81a7292405140af831207ec9e78b268153002400940a3814605b405180a9015e03745c985f11dea034c2e2808681a703740578b930be2062405487b9040224bc70e8187188902be05480a301ba04840c480af010e1ee4414945b195203446228269278502be1ad80a28153028c06e818900d22e4c1ad80ae8147028c06e8c450cc632bc09080ad2b92259a051c0d501a600045fd80a302ba083c054816f043225f206ac15d1dca06240348b9281a7062406e80af810e0edc05640a980024cfc8aa8bfa814705747728189001201a45c980a31262330428d85152f51028e056818902862c9c0fd812b01ba048404387b912ae21a4433880711ce5c4c6dd865b188a051409e81eb17f60e940ca819f13e9027e0008bfa80ef002c160404fa4fa47540a092748093028c68e805b01be345426f804f16924c8c45e88e7116e214c8f9855103a61edc1a08a0b141202a4634866301a2281caba938f05960b24a388029013e0124307862f0ab2038c03b8ceb16760a0c0f940778146347468a804f1692154402d80df266a4ccc68084510445013e2b0818101be34543db805b2caa01dc680933508c24a249aa98190f221e4c275804f09923424595944b11762284294920519a101de68a805b00ee037a051c0a302e2062c67581e503b602a4684805b18d203441ef80df1a2a1edc1a084df015e33440a681b5116e1602057cd1500b6037c634983d01a202bc9828d00815f016c63480d101be198c2af8d150f6e0d04004846107964b8400b809d0042018c24f835903a102a66848d1500b6037c054983f17523402054cd1500b6037c230983f1a01028e06f8d1500b644ec6808077b07e3422035c66101a60f8437c8171031a1514449832080cf198c06883e3026606a202ec6630aa2543a02bc5ef13b500ce00080f4805b0e3c2bb402780820f12000c2a1000237bc013802d0066059c0ad8161247248449ef95b50b22108435c819d0ec500ce00180010a2a0a840008def005a009c9ef83392b6a565c74084a100ce127a016c0010542460a013cdcf00030a848bd80010542009c004952300fa4e64aa58013005a0d6c019805700820642019c0010542009c9cc95232a9600b41ac835b02d601f428983cf1cf60f643ab874f015e37ec35b87a0805b01f4b9e400180060a848bd82a1005a5f3407d82a1005a5f3459982a1005a5f3403d8009004e00f46fd80230962000401b977501aa0ada000c2a12f9a37ec03d802309622cac0028013006638dc24f873b00020422019c07b0542122c2ac856702ae28940c8402d80f6009c8188f832042469c43787c70046128c0048013005a122c2388f4329ba4092016c0272062) (q (ReplayFast.packedGroup 6 0x3b40108127029e0166be186d5000d014e2348050803300646b6404d8a92031201fc0c100aa02fcc0680aa807312f402c401982120d6c00c80390077050c1c2403986b6087401f8217073e0e2a016c803000d007e1d48006803b0d244b140078126001c00e8037010207fc00f80ad005a021c01c92ed0f8a37640a380668073001c00f80ad0126007401b808103fe0962016c05d003b00240098007003e04840498193007200b404093230a1222f404388e7015a0074077836706b6376201cc007003e00240098093015a014c040806b003b0b0c00f8007032618bc01c81d900760484049808103fe15449918509010a22dc45c808710a647b447a8aa5035e00749be804d0d66479a029c0070072027401d923f09e624442b380871bb20ebc976902a8073014c1f680070242024c01c84a70f8a4bb40a38dd88073001c04980390102007c056806b83fe019e4ee80ee80bb5de401d4053800e00ec04380532ef2064a029c0ad0126001c01c80810076007c0909323088222f40d788e7154a0eec0778367265a376201cc037005b024c01d93cf010e00b4003812100a60e3c2b380c7027e02bc05b402d803e001c0778663015a00ec04993cf010e0814b8a4007815a001c0168087003e024c012c0090bda15dcbe1838f0d965dd2003c025005a021c0498203003e001c9b08c4b0cc600e2003c007007601741c789a880bb007c01680870aee024a003c025005a021c0498203003e1edc0908b11165a27fcbcd895707f2001c3a08549142e51c499988eb1126026a016c01f005a198c049820300735c54056402d807600940169779189500b60168093003e00e4033806b05d20172035c01f007200b404982030f6e5ee45744067a79e00ea01cc025003e00b45bb80ad0bde00d4034800500723bd2016c02d01590196331883511d61f54074868c805b00ec0498203003e4f3c99683bb13ba0094049801f02422c44620855100c90096056801f0126009419c8374804b00b401d8067079200949e7801f012601ac596854d1976024499f8cab195a60fc6594091805a00ec03383c900d6024c101801f02422e6405685ef041e100c3c580a919660d14645406b815a0094004803b005a007c049855100ce01ac1f480130e76205a035c03b004a152401693cf012615444748b1b154a2c7438d83df142e080c00f87b7267e1e1c6558b2100d62c8a033c02d28c20ce40498203003e0964056402d807600b4048823b00ce21a445f809e80cf00b40488037003e021c4ab8147039a22a4033409b88a2118405140918122002400f8087005a004c01285490126258c2bb8339071e1d041e28b2c8123008c00f8093010e4d84012854d01a632ea016c093010e007c016809304060094043801f015a026c048854900761edc09080090eda1b2c1758ae90a9a2e44aca82f70aed0246048803a8137026c00f8087012600b4029409b815a021c049809b25da1b4a04dc09302322e62029c9a90075009601d801f0126480c461886b01360094029808723d2255c1c792ed1352248a029c053041e0d5ca1780a9a826083c0aa8357038e000cbcb40258136014c049801f2406230c435803b0012002c0549813010e47a44ab838f25da258417b955903b6000cbcb81450a2a0092054c03b0136014c049801f2406230c43580090672255c0438aa5079201dc904828d03ba5dd4a0b8de10491026e0a380538076014c0548c8b2ef2014c049801f2406230c43580a9191600dc58d803b0012021c8f488a9071e026c63e40a980a6024c00f9203118621ac01d80a916364f3c05a40a98076024c00f920300a602a44db88b911ea47b445b82c304061edc0909361010e2a949968c7d015a0e3c38d804d034a1d2442d91eb0dde1bb48f340b5810e00ec06386070e3e31f2054c01f170e230c43588bd11ce22dc453803b0242024c0568c2523b6320404393c3136a4f3c228846116364d24641405381260484029808714f2464a029c03b00a602a4bbc8093003e480c45e88e702422e6406680b51959033600f803b154a32640499203116e229c31e845126be118465d40a98076014c9e78aa50126007c90188b7114e22f40548b1d019a2c8431e845108c24d7c59240cd95d2239c09080b48153014c01d8aa50126007c90188bd11ce22dc45382c3024201945c480a9191e02d661280ac815318f4228846126923242032d203117223d48f688b710a6080c3db81a50e92264442d937d0142044c03294f0809b214c3db81a50e364df43a481f307460132029c03b265a0abc00d404d90b61d0c91586af0cd100ee01d8087000204c400f8093001202b405a8bf90bda5f0c365804d0002033407980ad0152024c098801f0bda5f0c2d58053240622f447383e717ea02d45fc89891316048460086cd0e7a156499a846101720f5c87240cd819a0004056801f012604c40299203117a239c1f38bf501ce02d45fc803b010e083c0c0898f03ed033600080ad012604c400f8053240622f447380cc816b02b404980010262007c0299203117a239c05a80cd9b762f7a05ac03b010e02b405a80cd0f7e000407980930262007c0299203117a239c45b88a702424cfc5b185ef184a0de45fa836d08a21dbc20f8d9a819b000407980091802004c00080930262007c090898b1312014c90188b911ea22dc45396ff0e32) (ReplayFast.packedGroup 6 0xcc135859b1b660b4c028400b804e015401f800b00b10156013804518d6009c02c8009005a009402d80551899016e0138031000e007c07880c90de60cfc2f696da80ab01dc148872706b209140aa941702961d9c1998f1d04322baa022c031008a0152018c031005a00940138c65012a00fa013c02700ab31cc00f801c804f001c02d834907da035c01387b9000217b403083a72c5e21a445f8db9017626c44d784dd13ee173402b865d0cbe1b5c36780552375018607b86d31629016e02d8037003a31d202dc007004e006463980bb00ab080426e805a804f02cc003806f0182009c1c79860804f018402a83ed005a009403180270161018e06080b3000e01bc1d3986080c31cd400e80b280b717b436a834900ad00fe000803f003a01845f3401d803a016a030c05d000e4f3c01f8c75016631cc58a84e70daa0b8416f937d10ae31b447f897a80bb02fc62e81cb18b2080c0228c57000e0d2412c405b803231ea019cdef001200040198077296a0adc00485230a3d00ce00f8007008a01fc02e401f807e00cc0168025003e2c641e680278ad2009a00fc03f18d2016c01f8c69003e15dc060405d8e12016200ec045003e00646358055003a001a022c019007e01140168025012a317c00f835b28c20e3c003933f0f0e1e241078055272e22dc4298a0f18aa05541708f1d05be47c48ec8c6f239a15644ca8543024610ca022c03f003200045f6403f8f7e00b499f8024803f0064016802501ca007c000824f079242da00fc089000e01bc3d880c90692007c07b962f10d222fc6dc401f803200dc07240198032007c000824e803f00640448007003e032436a8349277203e4509964b01ed007e037802d004a4f3c07b8095000e072c26c8802803300fc00c801f279e00ca00fc0190182007c634403380022faa00cc019007e080c0168025028600cc26f8041002e4e5c461886b008a01743788e7480bb00b40128045189a4414003405980022f92022c143040e05545559796806703c40208143040e080c01680250a5602ac0aa979700c62aac065944f09b64b4a00cc03f279e00cc26f8019272e22f44738666802f032c6d98063002d00660168025008a4f3c0a180190c622f8c5f0980d000d01160a1815512b6018c0eb8aaa807f00fc58c80b10bda016201fc03f008a03c426d8508808b00fc9b08c6909be1544101805d000d00fe003802d004a01149ca9851007e080c2a884df00bb0ed4198877b2e290116016802501821b5426d8d7103a602fc04a80f4807f2fac04a8c5c805b0954016403180022f9a016c031004a00b40318035000a4a9400a895a805b01140188061000e0f1c1dd83c900ba0094001802d06963b941ab803f0bde01aa016c0c101122c6462e8c7b09be00b2030c0310012004c0129461278a0d5c003806100063b9c77c820d0e7a31ec02a85ef24ee3bd2030c07d2566093202ec05d00620f241dd8007006200940598c7309ce17bc1a58357006a40b202ec0310166009463985ef279e4f1458a8c75000e0ed436a903f00fa410a022c025008a0004034824e808b000407a8beb004a17bc01a80448063017405d8061004a01a42f88031008b000c77a403180ce00dc02e8c7500c20024009862d00022f9c063818f004a01a402292ff1dd23ad401882851db2010415781ec80cf0184012802f0be201a402e800117ce2c540338c7526ca219440d8007068e099a033c069005e1594005803525da4d1477a816320590186059805d805e009402e806f09b6104c060405d804a00bc0038347273900960128b8080b70e9c003402580b601745c2802f030603b4012802080bb016c017818301da007e26f801e80b7060c10180ed09be25d44bb805b15ce0084003805d170a1b542a8802d287e0ed44488b790c5e0cc45bf8717229a02e41118b7c80bb5de40008b6080b700049e78b60803f007c9d94049807a0116025807d0a3215bc09a8007008a010c2e7842a808b45ec004807d00b645ec2da804b000e01f428c8f2700860eec1bb81030b11010e2aa800c802b14646f780030a2a00540249440802b145400485190006116400a80431bde008c029849f096a11940b0804480b70f0cbba405784220dfa024c00900a61282017c127006a0174000802f000e0124088834b00b603645008a0309ba01a403382293016207440d890311ca015c344405b805e016c26f80fc80b70124017800700ba049c101834b2dbe0964030405786961a34038877f0cba197c495870a80930004093802f000e345402e820301be1edc6b780692f7231a4680867d01ce015c10381430092343c26d8c1d018e04ec9538d1d0bd633ac67994510a9609c40bc853504fe114416e40579a02012468780df0f6e136c1018a0916924b1cc1d89e71c024f5c97a88bb1172033c050877b0cba21fc8f689e908a206ac264868f083e0ed4053844a805f016c0368001025e025c093803500ba001c1a580850102016c003834b012e01040a1813b005e0a7402b851321890216000812f142601741a5809700da020606b825880d700d477a4067800a01765d980ed0042049c02e8bbd176e053c0008b6909ba080cb6f833900060714577800701da00840938bb7029e54345bd983f176219f407384dd2c7e22ec47f897b04065b7c45c91ed06160c34ab482db176a2cac182405d976e))) (q (ReplayFast.packedGroup 5 0x7402080508007001c00580150002002402781a7000600cc01e9441277a004c01780530ec2001c02e8049207e43bc002802c804f0014013405d800a0f6202dc00500bd016600283ac803b001400e4057800a03d202ac0050119014600282ac809f00140a8404d800a2c1a025c00517dd01260028f0a808f00149cc4035800a1ae2019c00522f500c600295b4805f0014a91402b800a2672014c005027100960028c3680430014094401f800a049200dc005021500460028c34801f0014041400b802a0132002c00f001600d400192bd28ea004400f8005004a002c01a801f000a08a400792bd00363e4c003802f006640b4130811f103a406443383031f7e4b64a8480a4803f002c01a921d0006003ca3a8011003e5de4959842f2881007e00580350006001c076807b0996008400d800f0d9600bc0198057205a07f4100808b02d1006e007800b28ea004495e8003006a006c002801f004b5de44ad92b304a1007e00f800b0672000c03d84cb0259007e00580350036001400794750022007cc0980c32435007e003800b243a000c01a80332e79006e00580bc801f0054003807500170054005851700fa000c007807b2882144c28b800900a5004e93f80fb06125cf2005c00300f6003c003800b001201cc7c2803d0a22140c237802b2075002e157800700160d7c1dd83c3078200f4288850308de0a8402880311239002e024835b055e002c02884a3000e002400982af003e11bc36d80030092012c02385110dfe003c150802500820f4c39a863911a6236c3e387e300363d049178029246649340cc8f8a8037003c1ac801a8093001c024808f003d013603e8048804b140c2888099002a092c009807b1dfe011c237802b12b9006e16180248017006c005404582b2002a01fc8e9001500e6655800a806f0b64005403387aa00ba018c38f07a60f640c2945f0016013406b811d02ee1ea46cb402d81ea132c2f68c1d276601e2013c373109500960af969302d607dc1258039156e266200fc03d000d00760a885408033137c9cb88bf00c9002e0188045004e31a4005838f00b200741e68b13000e0f0c02e80c901e21edc0ba856509be080c0008009005a00942f68425141e22ec45b8c4d11fe214c1ac804f048631845b6801903460da463184c708b2265400f80511f75007e251883908c23eda00cc027008a03c401880c9040631a421288bb11fe17b400384df0f6e31845b6830d28d1002e01880190062009c02a805d007e03c4635801f000e002c5078c4c8017009c02a803f18d60024018800b019200b40128037162603c42b286eb27b65dd437286e709be0d641ff94251e3a) (q (ReplayFast.packedGroup 3 0x1c0058357003e005c0148939278a006400d400b8012004400340098006004c0008005267e1efc0148021000e1b541ad8015001600342108513009e17b40d3800f16564204293804500b100160028009006100160048005000d005e018801680330e3c00e8842802f1b54023800c8023000c0008013002a04dc005895b00960ba481640098026000c000933f0f7e1e2c3d3835b265a001c0048015001610840088019002e00fc01b80270086144c73c85170046015401a803900761ce40268e36802300040038015004a004436a800d0a2e2cac070401d8d96016a009c00100ad0016023807480070004001833900ae) (ReplayFast.packedGroup 0 0x14000800300260084004802b0bde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37664 : (runProg 6 (evenMask 217) (s37664,get4 s37664 0) p37664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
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
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h100 h102 h106 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z7444,(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R Z4537 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1656 u88 88),(R Z5339 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6352 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z199 1),Z3656,(R (R Z7561 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z1025,Z4796,Z1025,Z1025⟩,⟨(R u102 Z1960 102),(R Z5513 u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2859,Z6579,Z2859,Z2859⟩⟩,⟨⟨Z392,Z3861,Z7730,Z392⟩,⟨Z1292,Z5076,Z1292,Z1292⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5730 u124 124),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3075,Z6828,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z648 79),(R Z4245 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,(R Z5218 u112 112),Z1491,Z1491⟩,⟨(R Z2479 u44 44),Z6040,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3242 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R (R Z7502 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z4684 u107 107),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u36 Z1770 36),(R Z5393 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2739 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,Z3719,Z7634,Z258⟩,⟨Z1076,(R (R Z4822 u90 90) u112 112),Z1076,Z1076⟩,⟨(R u102 Z1976 102),(R (R Z5538 u90 90) u112 112),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2907 u88 88),Z6659,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,Z7773,(R u65 Z447 65)⟩,⟨Z1364,(R Z5107 u90 90),Z1364,Z1364⟩,⟨(R u106 Z2181 106),(R Z5828 u112 112),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3151 127),Z6853,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,Z4312,Z693,Z693⟩,⟨Z1509,(R Z5245 u124 124),Z1509,Z1509⟩,⟨(R u113 Z2537 113),Z6090,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),Z7109,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R (R Z7520 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z950,(R Z4754 u90 90),Z950,Z950⟩,⟨(R u36 Z1831 36),(R Z5419 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2783,Z6408,Z2783,Z2783⟩⟩,⟨⟨Z290,Z3763,Z7675,Z290⟩,⟨(R Z1126 u88 88),Z4856,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2024,(R (R Z5583 u90 90) u112 112),Z2024,Z2024⟩,⟨(R u113 Z2953 113),Z6728,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4028 u107 107),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1399,(R Z5142 u107 107),Z1399,Z1399⟩,⟨Z2343,Z5867,Z2343,Z2343⟩,⟨Z3197,(R (R Z6946 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z718,(R Z4380 u90 90),Z718,Z718⟩,⟨Z1534,(R Z5290 u124 124),Z1534,Z1534⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6154,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3299 127),Z7304,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z139,Z3614,(R (R Z7538 u24 24) u88 88),Z139⟩,⟨(R (R Z992 u18 18) u24 24),Z4776,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u102 Z1899 102),(R Z5458 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2814 63),Z6535,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3826,Z7702,(R u79 Z341 79)⟩,⟨Z1236,Z4902,Z1236,Z1236⟩,⟨(R u102 Z2059 102),Z5655,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2990 u42 42),Z6790,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4148,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1452,Z5193,Z1452,Z1452⟩,⟨(R u102 Z2383 102),Z5980,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3222,Z6979,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z745 79),Z4452,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5314,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,Z6284,Z2647,Z2647⟩,⟨Z3376,Z7395,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R (R Z7489 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R Z4545 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5349,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),(R (R Z6360 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3668,(R (R Z7565 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1051,Z4801,Z1051,Z1051⟩,⟨(R u102 Z1964 102),(R (R Z5519 u90 90) u124 124),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2882 u24 24),Z6591,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z402 u88 88),Z3866,Z7737,(R Z402 u88 88)⟩,⟨Z1300,(R Z5084 u112 112),Z1300,Z1300⟩,⟨(R u106 Z2167 106),(R (R Z5741 u107 107) u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3092 u44 44),Z6835,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4257 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1496,(R Z5223 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2515 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R (R Z7506 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z917,Z4700,Z917,Z917⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z5405 u107 107),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨Z2750,(R (R Z6388 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z272 u38 38),Z3735,Z7640,(R Z272 u38 38)⟩,⟨Z1096,Z4827,Z1096,Z1096⟩,⟨Z1998,(R (R Z5562 u90 90) u112 112),Z1998,Z1998⟩,⟨(R Z2911 u88 88),Z6698,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z455,(R Z3918 u90 90),Z7792,Z455⟩,⟨Z1371,(R Z5112 u90 90),Z1371,Z1371⟩,⟨(R Z2212 u44 44),(R Z5834 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),Z6870,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z703,Z4328,Z703,Z703⟩,⟨Z1513,(R Z5252 u107 107),Z1513,Z1513⟩,⟨(R u49 Z2544 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z7116,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R (R Z7524 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z961,Z4760,Z961,Z961⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R Z5429 u90 90) u124 124),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u102 Z2791 102),Z6434,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z294,Z3771,Z7684,Z294⟩,⟨(R Z1153 u24 24),(R Z4879 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,Z5587,Z2029,Z2029⟩,⟨Z2961,Z6739,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z524 15),(R Z4044 u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1407,(R Z5146 u124 124),Z1407,Z1407⟩,⟨Z2348,(R (R Z5871 u112 112) u124 124),Z2348,Z2348⟩,⟨Z3201,(R (R Z6950 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z722,(R (R Z4408 u90 90) u112 112),Z722,Z722⟩,⟨Z1541,(R Z5302 u107 107),Z1541,Z1541⟩,⟨(R u49 Z2609 49),Z6159,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,(R (R Z7310 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3618,(R (R Z7543 u24 24) u88 88),(R u36 Z160 36)⟩,⟨(R u82 Z998 82),Z4781,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1907 102),(R Z5462 u124 124),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2824 63),Z6543,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z349,Z3830,Z7710,Z349⟩,⟨Z1260,(R Z5059 u90 90),Z1260,Z1260⟩,⟨(R (R Z2081 u100 100) u112 112),Z5660,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6796 u24 24) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4176 u112 112),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1468,Z5197,Z1468,Z1468⟩,⟨(R u106 Z2393 106),Z5991,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3226,Z6989,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z749 79),Z4468,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5324,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2659 36),(R (R Z6294 u24 24) u88 88),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3393,(R (R Z7402 u24 24) u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R (R Z7493 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R Z4628 u107 107),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5359 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2712 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,Z7578,(R u65 Z232 65)⟩,⟨Z1058,Z4810,Z1058,Z1058⟩,⟨(R u102 Z1968 102),(R Z5527 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2886,Z6603,Z2886,Z2886⟩⟩,⟨⟨Z406,Z3875,Z7745,Z406⟩,⟨(R Z1310 u18 18),(R Z5088 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5746,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R Z3096 u44 44),Z6839,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z679,Z4268,Z679,Z679⟩,⟨Z1501,(R Z5230 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2526 113),Z6059,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R (R Z7511 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z935,(R (R Z4716 u112 112) u124 124),Z935,Z935⟩,⟨(R Z1817 u107 107),Z5411,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2768,(R (R Z6392 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z281,Z3746,Z7649,Z281⟩,⟨(R u82 Z1108 82),(R Z4836 u124 124),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2004,(R (R (R Z5575 u90 90) u107 107) u124 124),Z2004,Z2004⟩,⟨(R u49 Z2926 49),Z6712,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3984,Z7800,(R (R Z481 u12 12) u42 42)⟩,⟨Z1388,(R Z5123 u112 112),Z1388,Z1388⟩,⟨Z2312,(R Z5856 u107 107),Z2312,Z2312⟩,⟨(R u127 Z3166 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z707,(R Z4355 u112 112),Z707,Z707⟩,⟨Z1517,Z5260,Z1517,Z1517⟩,⟨(R u113 Z2568 113),Z6135,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),Z7128,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,(R (R Z7529 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R Z967 u81 81),(R Z4766 u124 124),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1871,Z5440,Z1871,Z1871⟩,⟨(R u102 Z2795 102),Z6460,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3797,Z7690,(R u15 Z308 15)⟩,⟨Z1171,(R (R Z4890 u107 107) u112 112),Z1171,Z1171⟩,⟨(R u36 Z2037 36),(R Z5606 u124 124),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2972,(R (R Z6765 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4125,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1419 u12 12),Z5184,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2364,Z5956,Z2364,Z2364⟩,⟨Z3212,(R (R Z6955 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4413 u90 90) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1548 u90 90),Z5306,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2623 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,(R (R Z7317 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3633,(R (R Z7548 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z1005,(R Z4785 u90 90),Z1005,Z1005⟩,⟨(R u102 Z1952 102),(R Z5503 u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2840 127),Z6556,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3843,Z7716,(R Z376 u24 24)⟩,⟨Z1280,Z5068,Z1280,Z1280⟩,⟨(R Z2105 u42 42),Z5699,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,Z4188,Z618,Z618⟩,⟨Z1473,Z5205,Z1473,Z1473⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6004,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),Z7000,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4496,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1629,(R Z5328 u90 90),Z1629,Z1629⟩,⟨(R u36 Z2666 36),Z6310,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3399,(R (R Z7407 u24 24) u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R (R Z7498 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u82 Z902 82),(R Z4644 u124 124),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5369 u112 112),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2731 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3703,Z7601,(R u65 Z239 65)⟩,⟨(R Z1071 u81 81),(R Z4814 u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u102 Z1972 102),(R Z5531 u90 90),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2897,Z6623,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z434 65),Z3879,Z7764,(R u65 Z434 65)⟩,⟨Z1350,(R Z5100 u124 124),Z1350,Z1350⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5750 u124 124),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3127 63),Z6846,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,Z4296,Z689,Z689⟩,⟨Z1505,(R Z5234 u90 90),Z1505,Z1505⟩,⟨(R u113 Z2531 113),Z6071,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),Z7096,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3553,(R (R Z7515 u24 24) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨Z941,(R Z4732 u124 124),Z941,Z941⟩,⟨(R u36 Z1824 36),(R Z5415 u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2778 u38 38),(R (R Z6397 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3759,Z7659,(R u102 Z286 102)⟩,⟨Z1112,Z4848,Z1112,Z1112⟩,⟨Z2010,(R (R Z5579 u90 90) u124 124),Z2010,Z2010⟩,⟨(R u113 Z2943 113),Z6720,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4000,Z7852,(R (R Z485 u12 12) u42 42)⟩,⟨Z1394,Z5135,Z1394,Z1394⟩,⟨Z2338,(R Z5863 u112 112),Z2338,Z2338⟩,⟨Z3191,(R (R Z6918 u24 24) u88 88),Z3191,Z3191⟩⟩,⟨⟨Z712,(R Z4372 u90 90),Z712,Z712⟩,⟨Z1525,Z5265,Z1525,Z1525⟩,⟨(R u113 Z2572 113),Z6143,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),Z7154,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R (R Z7533 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z979,(R Z4770 u90 90),Z979,Z979⟩,⟨(R Z1893 u38 38),(R Z5450 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2801,Z6496,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z331 79),Z3814,Z7696,(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R Z4898 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2047 36),(R (R Z5648 u112 112) u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2986 u42 42),(R (R Z6779 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4135 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1428 76),(R Z5189 u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5972,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3218,Z6971,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z741 15),(R Z4420 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1552 u90 90),(R Z5310 u124 124),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2634 113),Z6268,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3352,Z7343,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3641,(R (R Z7553 u24 24) u88 88),(R u76 Z184 76)⟩,⟨(R u82 Z1012 82),Z4791,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z1956 102),Z5507,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2849 127),Z6566,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z380,Z3854,Z7721,Z380⟩,⟨(R (R Z1286 u81 81) u90 90),Z5072,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u106 Z2116 106),Z5706,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3037 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4200 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,Z5210,Z1481,Z1481⟩,⟨(R Z2475 u44 44),Z6023,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3237 63),Z7034,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨Z1645,(R Z5335 u90 90),Z1645,Z1645⟩,⟨Z2686,Z6326,Z2686,Z2686⟩,⟨Z3417,Z7425,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,Z7450,(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R Z4539 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1657 u88 88),Z5340,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6354 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3661,(R (R Z7562 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1038,(R Z4797 u124 124),Z1038,Z1038⟩,⟨(R u102 Z1961 102),(R Z5516 u90 90),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2860,Z6580,Z2860,Z2860⟩⟩,⟨⟨Z397,Z3862,Z7731,Z397⟩,⟨Z1294,Z5077,Z1294,Z1294⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5731,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3080,Z6829,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z656 79),(R Z4247 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1492,(R Z5220 u124 124),Z1492,Z1492⟩,⟨(R u49 Z2510 49),Z6043,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R (R Z7503 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z4688 u107 107) u124 124),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u36 Z1771 36),(R Z5395 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2743 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z261,Z3721,Z7635,Z261⟩,⟨Z1084,(R Z4823 u90 90),Z1084,Z1084⟩,⟨Z1977,(R Z5539 u90 90),Z1977,Z1977⟩,⟨(R Z2908 u88 88),Z6660,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,Z7779,(R u65 Z449 65)⟩,⟨Z1366,(R (R Z5109 u90 90) u107 107),Z1366,Z1366⟩,⟨(R u106 Z2182 106),Z5831,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3152 127),Z6854,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,(R Z4316 u90 90),Z694,Z694⟩,⟨Z1510,Z5246,Z1510,Z1510⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6091,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3262 127),Z7111,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3564,(R (R Z7521 u24 24) u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨Z951,Z4755,Z951,Z951⟩,⟨(R u36 Z1834 36),(R Z5420 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2787 102),Z6410,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3764,Z7676,(R u102 Z291 102)⟩,⟨Z1129,(R Z4857 u124 124),Z1129,Z1129⟩,⟨Z2025,(R (R Z5584 u90 90) u124 124),Z2025,Z2025⟩,⟨(R u113 Z2955 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4032,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1401,Z5143,Z1401,Z1401⟩,⟨Z2344,(R Z5868 u124 124),Z2344,Z2344⟩,⟨Z3198,(R (R Z6947 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z719,(R Z4392 u90 90),Z719,Z719⟩,⟨Z1535,Z5291,Z1535,Z1535⟩,⟨Z2594,Z6155,Z2594,Z2594⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7307 u24 24) u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R (R Z7539 u24 24) u88 88),Z141⟩,⟨(R (R Z993 u18 18) u24 24),(R Z4778 u107 107),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u102 Z1900 102),Z5459,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2815 63),Z6536,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3827,Z7704,(R u79 Z343 79)⟩,⟨Z1241,(R Z4903 u124 124),Z1241,Z1241⟩,⟨(R u102 Z2060 102),(R Z5657 u107 107),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2991 u42 42),(R (R Z6793 u24 24) u88 88),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u76 Z605 76),Z4160,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1455,(R Z5194 u90 90),Z1455,Z1455⟩,⟨Z2384,Z5984,Z2384,Z2384⟩,⟨Z3223,Z6980,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z746 79),(R Z4456 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5315,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,Z6287,Z2652,Z2652⟩,⟨Z3378,(R (R Z7399 u24 24) u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R (R Z7490 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z4547 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5350 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3680,(R (R Z7566 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1052,Z4802,Z1052,Z1052⟩,⟨(R u102 Z1965 102),(R Z5520 u90 90),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2883 u24 24),Z6595,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z403 u88 88),Z3868,Z7738,(R Z403 u88 88)⟩,⟨Z1301,Z5085,Z1301,Z1301⟩,⟨(R u106 Z2170 106),(R Z5742 u107 107),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3093,Z6836,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z660 79),(R Z4259 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,(R Z5224 u90 90),Z1497,Z1497⟩,⟨(R u49 Z2518 49),Z6051,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R (R Z7508 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z922,(R Z4704 u124 124),Z922,Z922⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5407 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2753,(R (R Z6389 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z273 u38 38),Z3739,Z7641,(R Z273 u38 38)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4832 u107 107),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1999,(R (R Z5564 u90 90) u124 124),Z1999,Z1999⟩,⟨Z2912,Z6703,Z2912,Z2912⟩⟩,⟨⟨Z459,Z3922,Z7794,Z459⟩,⟨Z1375,(R (R Z5113 u90 90) u124 124),Z1375,Z1375⟩,⟨(R Z2214 u44 44),(R Z5835 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),Z6878,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z704,(R Z4348 u107 107),Z704,Z704⟩,⟨Z1514,(R Z5254 u112 112),Z1514,Z1514⟩,⟨(R u49 Z2546 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),Z7121,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3577,(R (R Z7525 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z964 u81 81),Z4763,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u36 Z1841 36),(R Z5430 u90 90),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2792,Z6438,Z2792,Z2792⟩⟩,⟨⟨Z300,Z3773,Z7686,Z300⟩,⟨(R Z1154 u24 24),Z4880,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2030,(R Z5596 u124 124),Z2030,Z2030⟩,⟨Z2965,Z6744,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z525 15),Z4047,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1409,Z5147,Z1409,Z1409⟩,⟨Z2351,(R Z5872 u124 124),Z2351,Z2351⟩,⟨Z3203,(R (R Z6951 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z723,(R Z4409 u90 90),Z723,Z723⟩,⟨Z1542,(R Z5303 u112 112),Z1542,Z1542⟩,⟨(R u49 Z2610 49),Z6163,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R (R Z7311 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3619,(R (R Z7544 u24 24) u88 88),(R Z162 u12 12)⟩,⟨(R u82 Z999 82),(R Z4782 u124 124),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1917,Z5463,Z1917,Z1917⟩,⟨(R u63 Z2826 63),Z6544,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3831,Z7712,Z364⟩,⟨Z1273,Z5060,Z1273,Z1273⟩,⟨Z2083,(R Z5661 u124 124),Z2083,Z2083⟩,⟨Z3018,(R (R Z6797 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4180,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1469,Z5200,Z1469,Z1469⟩,⟨(R u102 Z2394 102),Z5992,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3227,Z6990,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z750 79),Z4472,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5325 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2660,(R (R Z6295 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3394,(R (R Z7403 u24 24) u88 88),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R (R Z7494 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4632,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5360,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2717 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,Z7585,(R u65 Z233 65)⟩,⟨Z1063,(R Z4811 u124 124),Z1063,Z1063⟩,⟨(R u102 Z1969 102),(R (R Z5528 u90 90) u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2888,Z6607,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z414 1),Z3876,Z7751,(R u1 Z414 1)⟩,⟨Z1341,Z5091,Z1341,Z1341⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5747 u112 112),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3097 u44 44),Z6841,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z682,Z4272,Z682,Z682⟩,⟨Z1502,(R (R Z5231 u90 90) u112 112),Z1502,Z1502⟩,⟨(R u113 Z2527 113),Z6062,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R (R Z7512 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z937,(R Z4720 u112 112),Z937,Z937⟩,⟨(R u36 Z1819 36),(R Z5412 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2774 u38 38),(R (R Z6394 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3747,Z7650,(R u102 Z282 102)⟩,⟨(R u82 Z1109 82),Z4837,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2006,(R (R Z5576 u90 90) u107 107),Z2006,Z2006⟩,⟨(R u49 Z2927 49),Z6715,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3988,Z7816,(R (R Z482 u12 12) u42 42)⟩,⟨Z1390,(R Z5125 u124 124),Z1390,Z1390⟩,⟨Z2318,(R (R Z5857 u107 107) u112 112),Z2318,Z2318⟩,⟨Z3175,Z6889,Z3175,Z3175⟩⟩,⟨⟨Z708,(R Z4356 u112 112),Z708,Z708⟩,⟨Z1518,(R Z5262 u107 107),Z1518,Z1518⟩,⟨(R u113 Z2569 113),Z6136,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3270 63),Z7134,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R (R Z7530 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R Z969 u81 81),Z4767,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1885,(R Z5441 u124 124),Z1885,Z1885⟩,⟨(R u102 Z2796 102),Z6479,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,Z7693,(R u15 Z309 15)⟩,⟨Z1174,(R Z4894 u112 112),Z1174,Z1174⟩,⟨Z2038,Z5607,Z2038,Z2038⟩,⟨Z2976,Z6768,Z2976,Z2976⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4127,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1420 u12 12),(R Z5185 u124 124),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5959,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3213,(R (R Z6956 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4415 u90 90) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1549 u90 90),(R Z5307 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2624 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,(R (R Z7318 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3635,(R (R Z7549 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1006,Z4786,Z1006,Z1006⟩,⟨(R u102 Z1953 102),(R (R Z5504 u112 112) u124 124),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2841 127),Z6559,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3845,Z7717,(R Z377 u24 24)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5069 u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2107 u42 42),(R Z5700 u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4192,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1478,(R Z5206 u124 124),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6008,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),Z7006,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4500 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1630 u24 24),(R Z5329 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u36 Z2667 36),Z6312,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3412,(R (R Z7408 u24 24) u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R (R Z7499 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u82 Z903 82),Z4648,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5370,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2732 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3704,Z7608,Z244⟩,⟨(R Z1072 u81 81),(R Z4815 u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u102 Z1973 102),(R Z5534 u90 90),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2899,Z6628,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z437 65),Z3880,Z7766,(R u65 Z437 65)⟩,⟨Z1351,(R Z5102 u90 90),Z1351,Z1351⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5751,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3128 63),Z6848,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,(R Z4300 u112 112),Z690,Z690⟩,⟨Z1506,Z5236,Z1506,Z1506⟩,⟨(R u113 Z2532 113),Z6075,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3258 127),Z7104,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3555,(R (R Z7516 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z943,Z4751,Z943,Z943⟩,⟨(R u36 Z1825 36),Z5416,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2779 u38 38),(R (R Z6398 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z287,Z3760,Z7667,Z287⟩,⟨(R u82 Z1119 82),Z4851,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2013,(R Z5580 u90 90),Z2013,Z2013⟩,⟨(R u113 Z2946 113),Z6721,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4004,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1395,(R Z5136 u124 124),Z1395,Z1395⟩,⟨Z2339,(R (R Z5864 u112 112) u124 124),Z2339,Z2339⟩,⟨Z3194,Z6920,Z3194,Z3194⟩⟩,⟨⟨Z714,(R Z4376 u90 90),Z714,Z714⟩,⟨Z1528,(R Z5266 u124 124),Z1528,Z1528⟩,⟨(R u113 Z2573 113),Z6144,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3274 63),Z7155,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R (R Z7535 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z980,Z4771,Z980,Z980⟩,⟨(R Z1894 u38 38),Z5451,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,Z6500,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3816,Z7697,(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R (R Z4899 u112 112) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2048 36),(R Z5649 u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2987,Z6781,Z2987,Z2987⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4136 u90 90),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u76 Z1437 76),(R Z5190 u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u106 Z2380 106),(R (R Z5973 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3219,Z6974,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z742 79),Z4424,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1553,Z5311,Z1553,Z1553⟩,⟨(R u113 Z2635 113),Z6272,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,Z7349,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3642,(R (R Z7554 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1016,(R Z4793 u107 107),Z1016,Z1016⟩,⟨(R u102 Z1957 102),(R Z5508 u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2850 127),Z6568,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z383,Z3858,Z7727,Z383⟩,⟨(R Z1287 u81 81),Z5073,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2119 106),(R Z5707 u124 124),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3057 127),Z6818,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4212,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,Z5211,Z1482,Z1482⟩,⟨(R Z2476 u44 44),Z6024,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3238 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4524,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1653 u88 88),(R (R Z5336 u90 90) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6339,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3418,Z7426,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,Z7458,(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R Z4540 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1659,Z5341,Z1659,Z1659⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6356 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3665,(R (R Z7563 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1046,Z4798,Z1046,Z1046⟩,⟨(R u102 Z1962 102),(R (R Z5517 u90 90) u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2871,Z6587,Z2871,Z2871⟩⟩,⟨⟨(R Z400 u88 88),Z3863,Z7733,(R Z400 u88 88)⟩,⟨Z1295,(R Z5082 u107 107),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5739 u107 107) u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3084,Z6830,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z657 79),(R Z4248 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1494,Z5221,Z1494,Z1494⟩,⟨(R u49 Z2511 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3521,(R (R Z7504 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4692 u107 107),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1791,Z5396,Z1791,Z1791⟩,⟨(R u113 Z2744 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3722,Z7636,(R Z270 u38 38)⟩,⟨Z1085,(R (R Z4824 u90 90) u124 124),Z1085,Z1085⟩,⟨Z1978,(R (R Z5540 u90 90) u124 124),Z1978,Z1978⟩,⟨(R Z2909 u88 88),Z6672,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,Z7781,(R u65 Z450 65)⟩,⟨Z1369,(R Z5110 u90 90),Z1369,Z1369⟩,⟨(R u106 Z2187 106),(R Z5832 u112 112),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3153 127),Z6859,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,Z4320,Z695,Z695⟩,⟨Z1511,Z5247,Z1511,Z1511⟩,⟨(R u49 Z2542 49),Z6095,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),Z7114,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3566,(R (R Z7522 u24 24) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z952,Z4756,Z952,Z952⟩,⟨(R u36 Z1837 36),(R (R Z5427 u90 90) u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u102 Z2789 102),Z6416,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3765,Z7682,(R u102 Z292 102)⟩,⟨Z1141,Z4858,Z1141,Z1141⟩,⟨Z2027,(R Z5585 u90 90),Z2027,Z2027⟩,⟨(R u113 Z2956 113),Z6737,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z4036 u112 112),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1403,(R Z5144 u112 112),Z1403,Z1403⟩,⟨Z2345,(R (R Z5869 u112 112) u124 124),Z2345,Z2345⟩,⟨Z3199,(R (R Z6948 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z720,(R (R Z4400 u90 90) u107 107),Z720,Z720⟩,⟨Z1536,(R Z5300 u107 107),Z1536,Z1536⟩,⟨(R u49 Z2597 49),Z6156,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R (R Z7308 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3616,(R (R Z7540 u24 24) u88 88),(R u36 Z148 36)⟩,⟨(R Z995 u24 24),Z4779,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1901 102),(R Z5460 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2820 63),Z6539,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3828,Z7708,(R u79 Z344 79)⟩,⟨Z1248,Z5057,Z1248,Z1248⟩,⟨Z2066,Z5658,Z2066,Z2066⟩,⟨(R u106 Z2997 106),(R (R Z6794 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4168 u107 107),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1456,Z5195,Z1456,Z1456⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5986,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3224,Z6985,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z747 79),Z4460,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5316,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2653 36),Z6288,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3380,(R (R Z7400 u24 24) u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3464,(R (R Z7491 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4548 u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5351,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3682,Z7567,(R u65 Z226 65)⟩,⟨Z1053,Z4808,Z1053,Z1053⟩,⟨(R u102 Z1966 102),(R Z5521 u90 90),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2884 u24 24),Z6596,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z404 u88 88),Z3873,Z7739,(R Z404 u88 88)⟩,⟨Z1304,(R Z5086 u124 124),Z1304,Z1304⟩,⟨(R u106 Z2171 106),(R Z5743 u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3094 u44 44),Z6837,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z669,(R Z4260 u90 90),Z669,Z669⟩,⟨Z1499,(R Z5227 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6052,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3251 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R (R Z7509 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z924,Z4708,Z924,Z924⟩,⟨(R Z1814 u100 100),(R Z5408 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2755,(R (R Z6390 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z275,Z3742,Z7642,Z275⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4834 u112 112),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2001,(R Z5565 u90 90),Z2001,Z2001⟩,⟨(R u49 Z2920 49),Z6706,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z465,(R Z3966 u124 124),Z7795,Z465⟩,⟨Z1376,(R Z5114 u90 90),Z1376,Z1376⟩,⟨Z2295,Z5836,Z2295,Z2295⟩,⟨(R u127 Z3164 127),Z6880,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z705,Z4352,Z705,Z705⟩,⟨Z1515,Z5255,Z1515,Z1515⟩,⟨(R u49 Z2547 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),Z7125,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R (R Z7527 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z965 u81 81),(R Z4764 u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5432,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u102 Z2793 102),Z6448,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3774,Z7687,(R u15 Z302 15)⟩,⟨Z1167,(R Z4881 u124 124),Z1167,Z1167⟩,⟨(R u36 Z2035 36),(R Z5604 u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2966,Z6745,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),Z4048,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,(R Z5168 u112 112),Z1412,Z1412⟩,⟨Z2352,(R (R Z5899 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3208,(R (R Z6952 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),(R Z4411 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1546,Z5304,Z1546,Z1546⟩,⟨(R u113 Z2621 113),Z6164,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,(R (R Z7313 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3620,(R (R Z7545 u24 24) u88 88),(R u76 Z172 76)⟩,⟨(R u82 Z1000 82),Z4783,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1923,(R (R Z5495 u107 107) u112 112),Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6548,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z366,Z3832,Z7714,Z366⟩,⟨Z1274,Z5061,Z1274,Z1274⟩,⟨Z2095,Z5662,Z2095,Z2095⟩,⟨(R u63 Z3019 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4181 u124 124),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1470,(R Z5202 u107 107),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5996,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3228,Z6992,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z751 79),Z4484,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1606,Z5326,Z1606,Z1606⟩,⟨(R u36 Z2664 36),(R (R Z6296 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3395,(R (R Z7404 u24 24) u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R (R Z7495 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4636 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5362,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,Z7587,(R u65 Z237 65)⟩,⟨Z1064,Z4812,Z1064,Z1064⟩,⟨(R u102 Z1970 102),(R Z5529 u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2891,Z6608,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z415 1),Z3877,Z7753,(R u1 Z415 1)⟩,⟨Z1343,(R Z5098 u112 112),Z1343,Z1343⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5748 u112 112) u124 124),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3124,Z6844,Z3124,Z3124⟩⟩,⟨⟨Z685,Z4284,Z685,Z685⟩,⟨Z1503,(R Z5232 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z6063,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R (R Z7513 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z938,(R Z4724 u124 124),Z938,Z938⟩,⟨(R u36 Z1821 36),(R (R Z5413 u112 112) u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2776 u38 38),(R (R Z6395 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3756,Z7651,(R u102 Z283 102)⟩,⟨Z1110,Z4838,Z1110,Z1110⟩,⟨Z2007,(R (R Z5577 u90 90) u112 112),Z2007,Z2007⟩,⟨(R u49 Z2932 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z3995 u90 90),Z7820,(R (R Z483 u12 12) u42 42)⟩,⟨Z1392,Z5127,Z1392,Z1392⟩,⟨Z2319,(R (R (R Z5858 u107 107) u112 112) u124 124),Z2319,Z2319⟩,⟨Z3177,Z6894,Z3177,Z3177⟩⟩,⟨⟨Z709,(R Z4364 u124 124),Z709,Z709⟩,⟨Z1519,Z5263,Z1519,Z1519⟩,⟨(R u113 Z2570 113),Z6139,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3271 63),Z7142,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R (R Z7531 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z970,Z4768,Z970,Z970⟩,⟨Z1886,Z5442,Z1886,Z1886⟩,⟨(R u102 Z2798 102),Z6487,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3811,Z7694,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R Z4896 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2039,(R Z5628 u112 112),Z2039,Z2039⟩,⟨Z2978,Z6775,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4128,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1425,(R Z5187 u112 112),Z1425,Z1425⟩,⟨(R (R Z2370 u38 38) u42 42),Z5960,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3214,(R (R Z6957 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4416 u90 90) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1550,(R (R Z5308 u112 112) u124 124),Z1550,Z1550⟩,⟨(R u113 Z2632 113),Z6256,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3328,(R (R Z7319 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z179,Z3637,(R (R Z7550 u24 24) u88 88),Z179⟩,⟨(R u82 Z1010 82),Z4787,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u102 Z1954 102),(R Z5505 u112 112),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2846 127),Z6562,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3847,Z7719,(R Z378 u24 24)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5070,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2108 u42 42),(R Z5704 u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3031 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4193,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,Z5207,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6015,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),Z7013,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4504,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1631 u24 24),(R Z5332 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2669,Z6316,Z2669,Z2669⟩,⟨Z3413,(R (R Z7409 u24 24) u88 88),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R (R Z7500 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u82 Z906 82),(R Z4676 u107 107),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5371 u124 124),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2733 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3706,Z7615,Z247⟩,⟨(R Z1074 u81 81),(R (R Z4820 u90 90) u107 107),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u102 Z1974 102),(R (R Z5536 u90 90) u107 107),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2902,Z6631,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z440 65),Z3881,Z7767,(R u65 Z440 65)⟩,⟨Z1356,(R Z5103 u90 90),Z1356,Z1356⟩,⟨(R u106 Z2179 106),(R Z5752 u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3137 63),Z6849,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z691,Z4304,Z691,Z691⟩,⟨Z1507,(R Z5243 u112 112),Z1507,Z1507⟩,⟨(R u113 Z2534 113),Z6079,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z7107,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,(R (R Z7518 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z948,Z4752,Z948,Z948⟩,⟨(R u36 Z1828 36),(R Z5417 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2781,(R (R Z6399 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z288 102),Z3761,Z7671,(R u102 Z288 102)⟩,⟨(R u82 Z1120 82),Z4854,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2016,(R (R Z5581 u90 90) u112 112),Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6722,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4008,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1396,Z5137,Z1396,Z1396⟩,⟨Z2341,(R Z5865 u112 112),Z2341,Z2341⟩,⟨Z3195,Z6929,Z3195,Z3195⟩⟩,⟨⟨Z715,(R Z4377 u90 90),Z715,Z715⟩,⟨Z1529,Z5267,Z1529,Z1529⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6147,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3292 127),Z7170,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3604,(R (R Z7536 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z990,Z4772,Z990,Z990⟩,⟨(R Z1896 u38 38),(R Z5452 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2808 63),Z6503,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3817,Z7698,(R u79 Z335 79)⟩,⟨Z1181,(R Z4900 u112 112),Z1181,Z1181⟩,⟨(R u36 Z2049 36),(R Z5650 u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2988 u42 42),Z6783,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4140,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5191,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u106 Z2381 106),(R (R Z5974 u24 24) u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3220,Z6975,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z743 79),Z4440,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5312 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z6279,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3373,Z7350,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z194,Z3652,(R (R Z7555 u24 24) u88 88),Z194⟩,⟨(R Z1021 u88 88),Z4794,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1958 102),(R Z5509 u90 90),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2852 127),Z6572,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z386,Z3859,Z7728,Z386⟩,⟨Z1289,(R Z5074 u90 90),Z1289,Z1289⟩,⟨Z2128,(R Z5728 u112 112),Z2128,Z2128⟩,⟨(R u127 Z3062 127),Z6821,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4232 u107 107),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1483,Z5214,Z1483,Z1483⟩,⟨(R Z2477 u44 44),Z6028,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3239 63),Z7065,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4532 u107 107),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1654 u88 88),(R Z5337 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2695 u124 124),Z6343,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3420,Z7432,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,Z7465,(R u1 Z6 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4544,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5348 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R (R Z6358 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3666,(R (R Z7564 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1048,(R Z4799 u90 90),Z1048,Z1048⟩,⟨(R u102 Z1963 102),(R Z5518 u90 90),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2880,Z6588,Z2880,Z2880⟩⟩,⟨⟨Z401,Z3864,Z7734,Z401⟩,⟨Z1298,Z5083,Z1298,Z1298⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5740 u107 107),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3086,Z6832,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),Z4252,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1495,(R Z5222 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2514 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R (R Z7505 u24 24) u88 88),Z35⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z4696 u112 112),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1810,(R (R Z5404 u107 107) u112 112),Z1810,Z1810⟩,⟨(R u113 Z2745 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3733,Z7639,(R Z271 u38 38)⟩,⟨Z1086,(R Z4825 u90 90),Z1086,Z1086⟩,⟨Z1989,(R Z5541 u90 90),Z1989,Z1989⟩,⟨(R Z2910 u88 88),Z6695,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3910,Z7791,(R u65 Z452 65)⟩,⟨Z1370,(R (R Z5111 u90 90) u112 112),Z1370,Z1370⟩,⟨(R Z2210 u44 44),(R (R Z5833 u112 112) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3154 127),Z6866,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,Z4324,Z702,Z702⟩,⟨Z1512,Z5250,Z1512,Z1512⟩,⟨(R u49 Z2543 49),Z6098,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z7115,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R (R Z7523 u24 24) u88 88),Z88⟩,⟨Z960,Z4757,Z960,Z960⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5428 u90 90),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2790,Z6428,Z2790,Z2790⟩⟩,⟨⟨(R u102 Z293 102),Z3769,Z7683,(R u102 Z293 102)⟩,⟨Z1142,Z4878,Z1142,Z1142⟩,⟨Z2028,(R (R Z5586 u90 90) u124 124),Z2028,Z2028⟩,⟨(R u113 Z2958 113),Z6738,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4040,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1405,Z5145,Z1405,Z1405⟩,⟨Z2347,(R Z5870 u112 112),Z2347,Z2347⟩,⟨Z3200,(R (R Z6949 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z721,(R Z4404 u90 90),Z721,Z721⟩,⟨Z1540,(R (R Z5301 u107 107) u124 124),Z1540,Z1540⟩,⟨(R u49 Z2598 49),Z6158,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,(R (R Z7309 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3617,(R (R Z7542 u24 24) u88 88),(R u36 Z154 36)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4780 u112 112),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u102 Z1906 102),Z5461,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2823 63),Z6540,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3829,Z7709,(R u79 Z346 79)⟩,⟨Z1259,Z5058,Z1259,Z1259⟩,⟨(R u102 Z2072 102),(R Z5659 u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u106 Z3008 106),(R (R Z6795 u24 24) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4172,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1465,Z5196,Z1465,Z1465⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5988,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3225,Z6988,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z748 79),(R Z4464 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5323 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2654,Z6292,Z2654,Z2654⟩,⟨Z3392,(R (R Z7401 u24 24) u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R (R Z7492 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4552,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5352,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3683,Z7575,(R u65 Z227 65)⟩,⟨Z1057,(R Z4809 u112 112),Z1057,Z1057⟩,⟨(R u102 Z1967 102),(R Z5524 u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2885 u24 24),Z6600,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z405 u88 88),Z3874,Z7740,(R Z405 u88 88)⟩,⟨Z1307,Z5087,Z1307,Z1307⟩,⟨(R u106 Z2172 106),(R Z5745 u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3095 u44 44),Z6838,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z671,Z4264,Z671,Z671⟩,⟨Z1500,(R (R Z5229 u90 90) u107 107),Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z6054,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R (R Z7510 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z934,(R Z4712 u112 112),Z934,Z934⟩,⟨(R (R Z1815 u100 100) u107 107),Z5409,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2764,(R (R Z6391 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z277 102),Z3745,Z7645,(R u102 Z277 102)⟩,⟨(R u82 Z1107 82),Z4835,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2002,(R (R (R Z5573 u90 90) u107 107) u112 112),Z2002,Z2002⟩,⟨(R u49 Z2921 49),Z6710,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z480 u12 12),Z3980,Z7797,(R Z480 u12 12)⟩,⟨Z1382,Z5116,Z1382,Z1382⟩,⟨Z2300,(R (R Z5853 u107 107) u112 112),Z2300,Z2300⟩,⟨(R u127 Z3165 127),Z6881,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z706,(R Z4353 u112 112),Z706,Z706⟩,⟨Z1516,(R Z5256 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2549 49),Z6132,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),Z7127,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,(R (R Z7528 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z966 u81 81),Z4765,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5439 u112 112),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2794,Z6450,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z305 15),Z3794,Z7688,(R u15 Z305 15)⟩,⟨Z1168,Z4882,Z1168,Z1168⟩,⟨(R u36 Z2036 36),Z5605,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2969,Z6764,Z2969,Z2969⟩⟩,⟨⟨(R Z536 u12 12),Z4124,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1418 u12 12),Z5169,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2358,Z5954,Z2358,Z2358⟩,⟨Z3210,(R (R Z6953 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z728 15),(R Z4412 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1547 u90 90),(R Z5305 u124 124),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2622 113),Z6168,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,(R (R Z7316 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z173,Z3632,(R (R Z7546 u24 24) u88 88),Z173⟩,⟨Z1004,Z4784,Z1004,Z1004⟩,⟨(R u102 Z1951 102),Z5502,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2837 127),Z6555,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z375,Z3842,Z7715,Z375⟩,⟨Z1277,Z5062,Z1277,Z1277⟩,⟨(R Z2104 u42 42),(R (R Z5694 u107 107) u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3023 63),(R (R Z6799 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4184 u124 124),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1471,(R Z5204 u112 112),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6000,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3229,Z6998,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z752 79),(R Z4492 u107 107),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1628 u24 24),(R Z5327 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2665,Z6306,Z2665,Z2665⟩,⟨Z3397,(R (R Z7405 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R (R Z7497 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4640,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R Z5367 u107 107),Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3701,Z7594,(R u65 Z238 65)⟩,⟨(R Z1070 u81 81),(R Z4813 u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u102 Z1971 102),(R (R Z5530 u90 90) u124 124),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2896,Z6615,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z426 1),Z3878,Z7763,(R u1 Z426 1)⟩,⟨Z1349,Z5099,Z1349,Z1349⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5749 u112 112),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3125 63),Z6845,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z688,(R Z4292 u107 107),Z688,Z688⟩,⟨Z1504,(R (R Z5233 u90 90) u124 124),Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z6068,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R (R Z7514 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z940,Z4728,Z940,Z940⟩,⟨(R u36 Z1822 36),(R Z5414 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2777 u38 38),(R (R Z6396 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z284,Z3758,Z7658,Z284⟩,⟨Z1111,(R Z4845 u112 112),Z1111,Z1111⟩,⟨Z2009,(R Z5578 u90 90),Z2009,Z2009⟩,⟨(R u113 Z2940 113),Z6719,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z484 u42 42),(R Z3996 u90 90),Z7831,(R Z484 u42 42)⟩,⟨Z1393,(R Z5134 u112 112),Z1393,Z1393⟩,⟨Z2329,(R (R Z5859 u107 107) u112 112),Z2329,Z2329⟩,⟨Z3185,Z6898,Z3185,Z3185⟩⟩,⟨⟨Z711,(R Z4371 u90 90),Z711,Z711⟩,⟨Z1520,(R Z5264 u112 112),Z1520,Z1520⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6140,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3272 63),Z7149,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R (R Z7532 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z978,Z4769,Z978,Z978⟩,⟨(R Z1892 u38 38),Z5443,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2799 102),Z6492,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3813,Z7695,(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),Z4897,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2040,(R Z5647 u112 112),Z2040,Z2040⟩,⟨Z2980,Z6777,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z550 79),Z4132,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1426 76),(R (R Z5188 u112 112) u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2374 u38 38) u42 42),Z5968,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3216,(R (R Z6958 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z735 15),(R Z4419 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1551 u90 90),(R Z5309 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2633 113),Z6264,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3351,Z7341,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3639,(R (R Z7551 u24 24) u88 88),(R u76 Z181 76)⟩,⟨(R u82 Z1011 82),Z4788,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u102 Z1955 102),(R Z5506 u124 124),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2847 127),Z6563,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3848,Z7720,(R Z379 u24 24)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5071 u124 124),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u106 Z2115 106),(R Z5705 u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3036 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4195,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,(R Z5208 u90 90),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6019,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),Z7018,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4508 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1644,(R (R Z5334 u90 90) u107 107),Z1644,Z1644⟩,⟨Z2680,Z6320,Z2680,Z2680⟩,⟨Z3415,(R (R Z7410 u24 24) u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3514,(R (R Z7501 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z4680 u107 107) u112 112),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1765,Z5372,Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3716,Z7633,Z249⟩,⟨(R Z1075 u81 81),(R Z4821 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z1975 102),(R Z5537 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2906,Z6639,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7768,(R u65 Z446 65)⟩,⟨Z1361,(R Z5104 u90 90),Z1361,Z1361⟩,⟨(R u106 Z2180 106),(R (R Z5824 u107 107) u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3140 63),Z6852,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z692,(R Z4308 u124 124),Z692,Z692⟩,⟨Z1508,Z5244,Z1508,Z1508⟩,⟨(R u113 Z2535 113),Z6087,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z7108,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3561,(R (R Z7519 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨Z949,Z4753,Z949,Z949⟩,⟨(R u36 Z1830 36),(R Z5418 u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u102 Z2782 102),(R (R Z6400 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z289 102),Z3762,Z7672,(R u102 Z289 102)⟩,⟨(R u82 Z1121 82),(R Z4855 u112 112),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2022,(R (R (R Z5582 u90 90) u112 112) u124 124),Z2022,Z2022⟩,⟨(R u113 Z2952 113),Z6727,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4020,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1398,Z5140,Z1398,Z1398⟩,⟨Z2342,(R Z5866 u124 124),Z2342,Z2342⟩,⟨Z3196,(R (R Z6932 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z717,(R Z4379 u90 90),Z717,Z717⟩,⟨Z1530,(R Z5288 u112 112),Z1530,Z1530⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6148,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3294 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R (R Z7537 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z4773,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1897,Z5453,Z1897,Z1897⟩,⟨(R u63 Z2811 63),Z6522,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,Z7701,(R u79 Z340 79)⟩,⟨Z1235,(R Z4901 u124 124),Z1235,Z1235⟩,⟨Z2050,(R Z5652 u124 124),Z2050,Z2050⟩,⟨(R Z2989 u42 42),Z6784,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4144,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1447,(R Z5192 u124 124),Z1447,Z1447⟩,⟨(R u102 Z2382 102),(R (R Z5976 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3221,Z6978,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z744 79),(R Z4448 u107 107),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5313 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,Z6280,Z2645,Z2645⟩,⟨Z3375,Z7359,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3654,(R (R Z7556 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z1023,(R Z4795 u112 112),Z1023,Z1023⟩,⟨(R u102 Z1959 102),(R Z5510 u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2855,Z6576,Z2855,Z2855⟩⟩,⟨⟨Z390,Z3860,Z7729,Z390⟩,⟨Z1291,Z5075,Z1291,Z1291⟩,⟨(R Z2135 u107 107),Z5729,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6827,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4240 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z5217,Z1490,Z1490⟩,⟨Z2478,Z6031,Z2478,Z2478⟩,⟨(R u63 Z3241 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4536,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1655,(R (R Z5338 u90 90) u124 124),Z1655,Z1655⟩,⟨(R Z2696 u100 100),(R (R Z6350 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3430,Z7436,Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37664 ok37664)
