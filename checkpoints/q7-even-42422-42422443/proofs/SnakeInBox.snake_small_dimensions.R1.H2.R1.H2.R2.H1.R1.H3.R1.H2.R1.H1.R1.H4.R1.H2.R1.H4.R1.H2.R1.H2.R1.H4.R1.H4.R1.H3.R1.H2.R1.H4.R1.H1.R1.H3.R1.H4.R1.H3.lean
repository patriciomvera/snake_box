import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s19123 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927827290380009488) (lf 57349) (lf 57349)) (node (lf 92487031319405306755432466) (lf 981894675969933358) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1925349) (lf 14093533192) (lf 1925349) (lf 1925349)) (lf 3227955)) (node (node (lf 13624270987) (lf 981870486713761816) (lf 13624270987) (lf 13624270987)) (node (lf 13490495621) (lf 8043699252721969889338) (lf 13490495621) (lf 13490495621)) (node (lf 110016824881924623630434348) (lf 990873288056274964) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3244397)) (node (node (lf 10182836931262867980292) (lf 1008892084880769052) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 130305886822541) (lf 122604942049292) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056315) (lf 909834881834975268) (lf 2056315) (lf 2056315)) (lf 10939170840)) (node (node (lf 778267) (lf 123151745138732) (lf 778267) (lf 778267)) (node (lf 9224371956933029675162) (lf 129749620351036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 1098986069003108412) (lf 3383707) (lf 3383707)) (lf 119857706909748))) (node (node (node (lf 1204363) (lf 109955994992656) (lf 1204363) (lf 1204363)) (node (lf 11363716796102272647188) (lf 123153356161070) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7852597349) (lf 909804095509135372) (lf 7852597349) (lf 7852597349)) (lf 3227973)) (node (node (lf 112710479093893) (lf 138546786959384) (lf 112710479093893) (lf 112710479093893)) (node (lf 118211393151111) (lf 981894677446475848) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 8707664924895688933396) (lf 16040943823) (lf 16040943823)) (lf 3375481)) (node (node (lf 10330320810210796666888) (lf 918820090991247388) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1728595) (lf 1004410478975811604) (lf 1728595) (lf 1728595)) (node (lf 68727732084845) (lf 120953259130916) (lf 68727732084845) (lf 68727732084845)) (lf 89620667007004)) (node (node (lf 319523) (lf 7516635180) (lf 319523) (lf 319523)) (node (lf 12839492374438441861148) (lf 14764728412) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3490065) (lf 134148204068924) (lf 3490065) (lf 3490065)) (lf 1008908582051905594))) (node (node (node (lf 4630814725) (lf 8053489680) (lf 4630814725) (lf 4630814725)) (node (lf 1126002723126591642) (lf 1008916274136809524) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6912794663) (lf 909804095509331980) (lf 6912794663) (lf 6912794663)) (lf 3162451)) (node (node (lf 13892706443) (lf 123151745204248) (lf 13892706443) (lf 13892706443)) (node (lf 58829979639883) (lf 9298140910026889052236) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577896691) (lf 115458653700116) (lf 16577896691) (lf 16577896691)) (lf 3383707)) (node (node (lf 1286173) (lf 900805695434719260) (lf 1286173) (lf 1286173)) (node (lf 16443400341) (lf 122609640030244) (lf 16443400341) (lf 16443400341)) (node (lf 139105000128748) (lf 93465468174378) (lf 139105000128748) (lf 139105000128748)) (lf 10939170860)) (node (node (lf 32438747504683) (lf 117655261069356) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709890863261) (lf 990868890009567240) (lf 123709890863261) (lf 123709890863261)) (node (lf 3440925) (lf 120959835799626) (lf 3440925) (lf 3440925)) (lf 117660831318102))) (node (node (node (lf 40133852274697) (lf 112158239719440) (lf 40133852274697) (lf 40133852274697)) (node (lf 565315) (lf 123153356161076) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 120955675049996) (lf 16846266603) (lf 16846266603)) (lf 3375457)) (node (node (lf 5570453523) (lf 1008926169741606936) (lf 5570453523) (lf 5570453523)) (node (lf 42336231399437) (lf 1135030259722158176) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 990885382684229668) (lf 8121147479) (lf 8121147479)) (lf 117660831105040)) (node (node (lf 85837127663780156267462668) (lf 8265123215508996046876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430036119) (lf 1004413778987139114) (lf 14430036119) (lf 14430036119)) (node (lf 137455464202462) (lf 11945869362) (lf 137455464202462) (lf 137455464202462)) (lf 10939170862)) (node (node (lf 59926403964941) (lf 7516618798) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843297) (lf 120952453365768) (lf 1843297) (lf 1843297)) (lf 3162407) (lf 3624075280)))) (node (node (node (node (lf 548869) (lf 85769423388688) (lf 548869) (lf 548869)) (node (lf 1089973376418857106) (lf 1135017065582231598) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925351) (lf 990907372917112840) (lf 1925351) (lf 1925351)) (lf 3506487)) (node (node (lf 7453250302387237781643) (lf 3087368216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8412634141899923931268) (lf 9298077849736501100602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127590605) (lf 990873288056291348) (lf 139104127590605) (lf 139104127590605)) (lf 3408241)) (node (node (lf 1677910035) (lf 85765397004316) (lf 1677910035) (lf 1677910035)) (node (lf 1062962225558880396) (lf 1004410478438940684) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8255332443) (lf 1062957271447273508) (lf 8255332443) (lf 8255332443)) (lf 112161125400600)) (node (node (lf 1269911) (lf 3624304684) (lf 1269911) (lf 1269911)) (node (lf 53332555817037) (lf 13153894463) (lf 53332555817037) (lf 53332555817037)) (node (lf 3211529) (lf 1062960569982206012) (lf 3211529) (lf 3211529)) (lf 13087146036))) (node (node (node (lf 1597587) (lf 7516569616) (lf 1597587) (lf 1597587)) (node (lf 1531963) (lf 138546787581998) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 1098955282677268492) (lf 7315693637) (lf 7315693637)) (lf 3293511)) (node (node (lf 112160656171146) (lf 112155286683672) (lf 112160656171146) (lf 112160656171146)) (node (lf 8486466154191170060422) (lf 1008916275747618888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323242088) (lf 990873288056471572) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473785)) (node (node (lf 3959660571) (lf 85769423585308) (lf 3959660571) (lf 3959660571)) (node (lf 12470512451469747699730) (lf 1004418175557320724) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329366077) (lf 1099008059235991588) (lf 68727329366077) (lf 68727329366077)) (lf 89620667072540)) (node (node (lf 1466531) (lf 918844280247222316) (lf 1466531) (lf 1466531)) (node (lf 139103322218715) (lf 15838576735) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227925) (lf 8117477227315245695044) (lf 3227925) (lf 3227925)) (lf 1135009371618508858))) (node (node (node (lf 1105927) (lf 918836583665713168) (lf 1105927) (lf 1105927)) (node (lf 33539064438813) (lf 1008918473160097844) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642343) (lf 1062926485121630220) (lf 66528037642343) (lf 66528037642343)) (lf 3342675)) (node (node (lf 10035172900632860393480) (lf 1135009369000722456) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 99740291233317385788735498) (lf 1135019264605814860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 134150351650836) (lf 16846315731) (lf 16846315731)) (lf 3506559)) (node (node (lf 18143888187405) (lf 8043699236229295472668) (lf 18143888187405) (lf 18143888187405)) (node (lf 2007237) (lf 122606955348006) (lf 2007237) (lf 2007237)) (node (lf 1056887) (lf 108863060230186) (lf 1056887) (lf 1056887)) (lf 107214866432044)) (node (node (lf 90068884532266470469812234) (lf 123152819290156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16980353181) (lf 801722100888010760) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 120960372670546) (lf 3359007) (lf 3359007)) (lf 1135026965952036954))) (node (node (node (lf 1138699) (lf 1008926169741606928) (lf 1138699) (lf 1138699)) (node (lf 1614019) (lf 138546787582004) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 990868890815528972) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 12013707411) (lf 123152819290136) (lf 12013707411) (lf 12013707411)) (node (lf 59929625468997) (lf 122604941836296) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986667575) (lf 11945787428) (lf 7986667575) (lf 7986667575)) (lf 10939727888)) (node (node (lf 86321998758028) (lf 1008892085954936860) (lf 86321998758028) (lf 86321998758028)) (node (lf 1843401) (lf 1004423674591936554) (lf 1843401) (lf 1843401)) (node (lf 8658034801) (lf 1098976173398392882) (lf 8658034801) (lf 8658034801)) (lf 109964249595950)) (node (node (lf 59927477723149) (lf 112155286749230) (lf 59927477723149) (lf 59927477723149)) (node (lf 12987084341976450695200) (lf 990885382684229640) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162411) (lf 113254932348944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490021392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140480991253) (lf 112158239719470) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990891) (lf 666609714691473420) (lf 1990891) (lf 1990891)) (lf 3440955)) (node (node (lf 15944059559941) (lf 109955994976280) (lf 15944059559941) (lf 15944059559941)) (node (lf 56630687883271) (lf 1008908578629353530) (lf 56630687883271) (lf 56630687883271)) (node (lf 1135037413930598604) (lf 7453250299084138692628) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506545)) (node (node (lf 3691175955) (lf 963856087935991836) (lf 3691175955) (lf 3691175955)) (node (lf 1695823) (lf 990868890009985036) (lf 1695823) (lf 1695823)) (node (lf 16980599019) (lf 990902974870536228) (lf 16980599019) (lf 16980599019)) (lf 7516479512)) (node (node (lf 122056126677134) (lf 123151745187884) (lf 122056126677134) (lf 122056126677134)) (node (lf 51133398229021) (lf 1099000917779185732) (lf 51133398229021) (lf 51133398229021)) (node (lf 3178765) (lf 852028) (lf 3178765) (lf 3178765)) (lf 109964249595958))) (node (node (node (lf 1409359877) (lf 102258474123280) (lf 1409359877) (lf 1409359877)) (node (lf 94905178124558541550665754) (lf 8053506100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 765688906493804556) (lf 6778560549) (lf 6778560549)) (lf 3244363)) (node (node (lf 1140973575) (lf 8053440536) (lf 1140973575) (lf 1140973575)) (node (lf 40136939708425) (lf 1135017065582624840) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200706664) (lf 7453367392674450538516) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3219847)) (node (node (lf 10537361555) (lf 918820090991263772) (lf 10537361555) (lf 10537361555)) (node (lf 8929206034056095482002) (lf 14965588004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658419772) (lf 134148203708454) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 900827138327379996)) (node (node (lf 10773348927599370608674) (lf 1135017065582231596) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14832853149) (lf 1099000918718709842) (lf 14832853149) (lf 14832853149)) (node (lf 3375385) (lf 13154189380) (lf 3375385) (lf 3375385)) (lf 963880284506996808))) (node (node (node (lf 4764803079) (lf 102262098051088) (lf 4764803079) (lf 4764803079)) (node (lf 68723570810925) (lf 113257214492724) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196222757368004680) (lf 8117450174931155845132) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490135)) (node (node (lf 1224996691971768328) (lf 1135017065582231576) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8634058124478226456770) (lf 1135024762163953750) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727597867061) (lf 4026843172) (lf 68727597867061) (lf 68727597867061)) (lf 10939105296)) (node (node (lf 33537050976269) (lf 9298077833243826683932) (lf 33537050976269) (lf 33537050976269)) (node (lf 14832672917) (lf 122608834625574) (lf 14832672917) (lf 14832672917)) (node (lf 1007727) (lf 11409358890) (lf 1007727) (lf 1007727)) (lf 119859854393388)) (node (node (lf 128654337392778) (lf 138546787516460) (lf 128654337392778) (lf 128654337392778)) (node (lf 794719) (lf 9932275720) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 14764802140) (lf 3490079) (lf 3490079)) (lf 13087211632))) (node (node (node (lf 2885804043) (lf 1135030259721961488) (lf 2885804043) (lf 2885804043)) (node (lf 1613893) (lf 963882476215304246) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 81366410887188) (lf 1941613) (lf 1941613)) (lf 3195235)) (node (node (lf 14161240211) (lf 138546787516440) (lf 14161240211) (lf 14161240211)) (node (lf 12249124504285601153036) (lf 6375637000) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 66528440393833) (lf 107756703416356) (lf 66528440393833) (lf 66528440393833)) (lf 2953076760)) (node (node (lf 120956816359564) (lf 1134992876326748188) (lf 120956816359564) (lf 120956816359564)) (node (lf 51133398278171) (lf 122607492366386) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195139) (lf 120958225186866) (lf 3195139) (lf 3195139)) (lf 10939727918)) (node (node (lf 11142328850567594852366) (lf 900822184887795758) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 876645) (lf 120952453562376) (lf 876645) (lf 876645)) (lf 3391789) (lf 7516389392)))) (node (node (node (node (lf 1335429) (lf 7516553232) (lf 1335429) (lf 1335429)) (node (lf 64325524299813) (lf 1008923970718318638) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990819) (lf 8707529812508821061644) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 42334217805837) (lf 119852807585816) (lf 42334217805837) (lf 42334217805837)) (node (lf 127007486189767) (lf 7600977402648716738632) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 801722101559345172) (lf 7584211023) (lf 7584211023)) (lf 3277173)) (node (node (lf 14429642887) (lf 1134992876326207516) (lf 14429642887) (lf 14429642887)) (node (lf 999912930287337614) (lf 122605478903828) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315707) (lf 852004) (lf 16846315707) (lf 16846315707)) (lf 10939727896)) (node (node (lf 2214797329) (lf 109955995058220) (lf 2214797329) (lf 2214797329)) (node (lf 68725987057693) (lf 1099000918181838922) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162383) (lf 1062964968028782652) (lf 3162383) (lf 3162383)) (lf 138549404860470))) (node (node (node (lf 2483134469) (lf 117653515960336) (lf 2483134469) (lf 2483134469)) (node (lf 102816283967642) (lf 1135009369000722484) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892455) (lf 8117333081340843999244) (lf 1892455) (lf 1892455)) (lf 3391821)) (node (node (lf 3154239495) (lf 123151745187864) (lf 3154239495) (lf 3154239495)) (node (lf 13490512069) (lf 9298122895628379537484) (lf 13490512069) (lf 13490512069)) (node (lf 7986896979) (lf 108861583835156) (lf 7986896979) (lf 7986896979)) (lf 3473789)) (node (node (lf 14698111123) (lf 8264979100320919928860) (lf 14698111123) (lf 14698111123)) (node (lf 1728661) (lf 122608700391460) (lf 1728661) (lf 1728661)) (node (lf 139105067245805) (lf 7748434245155675324458) (lf 139105067245805) (lf 139105067245805)) (lf 89620667629596)) (node (node (lf 56628003266567) (lf 112157702848556) (lf 56628003266567) (lf 56628003266567)) (node (lf 15101305037) (lf 76968229961736) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 1062957271447568452) (lf 3490073) (lf 3490073)) (lf 109959216431139))) (node (node (node (lf 13355835527) (lf 109959216431120) (lf 13355835527) (lf 13355835527)) (node (lf 11658900734476825231388) (lf 119854284357684) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7315742763) (lf 111060070252556) (lf 7315742763) (lf 7315742763)) (lf 3244381)) (node (node (lf 3422724115) (lf 112157702848536) (lf 3422724115) (lf 3422724115)) (node (lf 8634058124478159274122) (lf 1135026961187209306) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549875) (lf 882798990016725028) (lf 16980549875) (lf 16980549875)) (lf 13086654480)) (node (node (lf 85835946946058649289785356) (lf 8043744272225569259548) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1761367) (lf 122610311200806) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 9003001993354556440618) (lf 2056439) (lf 2056439)) (lf 10939727916)) (node (node (lf 24741897609229) (lf 113254932578350) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843423) (lf 97859890610184) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 134156257230956) (lf 3227941) (lf 3227941)) (lf 85763786211344))) (node (node (node (lf 10403029131) (lf 85764994203672) (lf 10403029131) (lf 10403029131)) (node (lf 11953940559313576148996) (lf 1008923970718318646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930637) (lf 882786895388770324) (lf 68727060930637) (lf 68727060930637)) (lf 3178857)) (node (node (lf 29139004497941) (lf 85765531205660) (lf 29139004497941) (lf 29139004497941)) (node (lf 121509793849485) (lf 778248) (lf 121509793849485) (lf 121509793849485)) (node (lf 1693423836756623476) (lf 120952453562404) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 3087294488)) (node (node (lf 516129) (lf 102258474074156) (lf 516129) (lf 516129)) (node (lf 104576584825608357357895706) (lf 122609103093820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293443) (lf 13153894460) (lf 3293443) (lf 3293443)) (lf 10939187252)) (node (node (lf 30240126951443) (lf 102262098051118) (lf 30240126951443) (lf 30240126951443)) (node (lf 843811) (lf 909835981346619400) (lf 843811) (lf 843811)) (lf 3440943) (lf 85764994203664))))) (node (node (node (node (node (lf 90117) (lf 963856087935844368) (lf 90117) (lf 90117)) (node (lf 102266595197074) (lf 1008916274136809518) (lf 102266595197074) (lf 102266595197074)) (node (lf 1990885) (lf 14764703752) (lf 1990885) (lf 1990885)) (lf 3391797)) (node (node (lf 11476885643) (lf 1008892084880637976) (lf 11476885643) (lf 11476885643)) (node (lf 15369609413) (lf 8265060181606887161914) (lf 15369609413) (lf 15369609413)) (node (lf 110016824868412175078228012) (lf 81370840072212) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3342701)) (node (node (lf 10537312403) (lf 85769423519772) (lf 10537312403) (lf 10537312403)) (node (lf 130306960629901) (lf 1004396184787566604) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389615731) (lf 13153894436) (lf 8389615731) (lf 8389615731)) (lf 13086654488)) (node (node (lf 188431) (lf 7516569644) (lf 188431) (lf 188431)) (node (lf 9224371956933029609626) (lf 129757338239036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408135) (lf 13288128572) (lf 3408135) (lf 3408135)) (lf 119859854393396))) (node (node (node (lf 1335435) (lf 112155286683664) (lf 1335435) (lf 1335435)) (node (lf 11363716799950764670996) (lf 1135030259721961518) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7047258181) (lf 9395535884) (lf 7047258181) (lf 7047258181)) (lf 3260741)) (node (node (lf 85771370446980) (lf 3490037784) (lf 85771370446980) (lf 85771370446980)) (node (lf 8486466157489772093634) (lf 981894677983346760) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911055) (lf 9002812830075578630164) (lf 16040911055) (lf 16040911055)) (lf 3408249)) (node (node (lf 1261025489527685140) (lf 927827290380206108) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 63228026183699) (lf 1004413777510744084) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727732084797) (lf 1062970465587003428) (lf 68727732084797) (lf 68727732084797)) (lf 107212853051420)) (node (node (lf 352291) (lf 8053506092) (lf 352291) (lf 352291)) (node (lf 12839492372788972978204) (lf 14967079004) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3522833) (lf 1099008059235991612) (lf 3522833) (lf 3522833)) (lf 1008913531397734458))) (node (node (node (lf 10000375941) (lf 138546787024912) (lf 10000375941) (lf 10000375941)) (node (lf 33539064504365) (lf 109958679560244) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040911047) (lf 9395732492) (lf 16040911047) (lf 16040911047)) (lf 3227987)) (node (node (lf 13892706439) (lf 918836583665713176) (lf 13892706439) (lf 13892706439)) (node (lf 99739700883462732043010058) (lf 1008918474234003532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443662515) (lf 120956211920916) (lf 16443662515) (lf 16443662515)) (lf 3408255)) (node (node (lf 15944730714125) (lf 9298059818845317169180) (lf 15944730714125) (lf 15944730714125)) (node (lf 1810629) (lf 122610311200804) (lf 1810629) (lf 1810629)) (node (lf 139105000128732) (lf 1062942977796046890) (lf 139105000128732) (lf 139105000128732)) (lf 13086654508)) (node (node (lf 58827026571307) (lf 1008926169741606956) (lf 58827026571307) (lf 58827026571307)) (node (lf 139103322218653) (lf 1062926485121237000) (lf 139103322218653) (lf 139103322218653)) (node (lf 3473693) (lf 129755928952906) (lf 3473693) (lf 3473693)) (lf 1008926176385433690))) (node (node (node (lf 9740205138888510980100) (lf 1135019264605519888) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 581699) (lf 1135030259721961524) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 9396092940) (lf 15906726091) (lf 15906726091)) (lf 3408225)) (node (node (lf 82814444134824463330082835) (lf 119854284357656) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 59929625469003) (lf 138546787582064) (lf 59929625469003) (lf 59929625469003)) (node (lf 8121147447) (lf 93465468026916) (lf 8121147447) (lf 8121147447)) (lf 119857706909712)) (node (node (lf 85837127663781805736230924) (lf 981870488190664732) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9076798001593970114710) (lf 11409285162) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067577) (lf 990889780730888242) (lf 8658067577) (lf 8658067577)) (lf 13086654510)) (node (node (lf 33538124849165) (lf 8053489710) (lf 33538124849165) (lf 33538124849165)) (node (lf 1585337444088922204) (lf 129749620129800) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3211559) (lf 102258473893904)))) (node (node (node (node (lf 155655) (lf 85769960259600) (lf 155655) (lf 155655)) (node (lf 33538661834789) (lf 981896874993221678) (lf 33538661834789) (lf 33538661834789)) (node (lf 1990887) (lf 1062970465587003400) (lf 1990887) (lf 1990887)) (lf 3522871)) (node (node (lf 1155085) (lf 3490021400) (lf 1155085) (lf 1155085)) (node (lf 1630279) (lf 8265105217603160948794) (lf 1630279) (lf 1630279)) (node (lf 138554371817700) (lf 6567806583544469602324) (lf 138554371817700) (lf 138554371817700)) (lf 3441009)) (node (node (lf 1677910023) (lf 837755296490569756) (lf 1677910023) (lf 1677910023)) (node (lf 1062970472097464460) (lf 9396019212) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8255332411) (lf 1098986069003108388) (lf 8255332411) (lf 8255332411)) (lf 112163272884248)) (node (node (lf 1269903) (lf 109955995041836) (lf 1269903) (lf 1269903)) (node (lf 68725987057755) (lf 13154115652) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227913) (lf 1098989367538040892) (lf 3227913) (lf 3227913)) (lf 138549404860468))) (node (node (node (lf 7158066364012550996100) (lf 8053440528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33539064487979) (lf 112155286749236) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 765688905285812236) (lf 7315693605) (lf 7315693605)) (lf 3424585)) (node (node (lf 918820095354028164) (lf 119852807602200) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8486466157489704943750) (lf 9298167929425630068808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657386792662171752) (lf 81370840268820) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3506553)) (node (node (lf 6107144219) (lf 85769960456220) (lf 6107144219) (lf 6107144219)) (node (lf 12470512453668770955282) (lf 990873288056496148) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329235005) (lf 93462515236902) (lf 68727329235005) (lf 68727329235005)) (lf 107212853116956)) (node (node (lf 29140078338053) (lf 1008916274136809516) (lf 29140078338053) (lf 29140078338053)) (node (lf 123709890977949) (lf 15839518828) (lf 123709890977949) (lf 123709890977949)) (node (lf 3277077) (lf 8707773037675025088580) (lf 3277077) (lf 3277077)) (lf 1135014320964337722))) (node (node (node (lf 1006706695) (lf 927843783054671888) (lf 1006706695) (lf 1006706695)) (node (lf 68723570860077) (lf 112157702848564) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500755017) (lf 1098955282677465100) (lf 66527500755017) (lf 66527500755017)) (lf 3359063)) (node (node (lf 1224988445433233416) (lf 918844280247222296) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 120410416455883) (lf 1135020364117442638) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 990873288862040084) (lf 16846315699) (lf 16846315699)) (lf 3539327)) (node (node (lf 33537319477269) (lf 8265060165114212745244) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613973) (lf 122607492284454) (lf 1613973) (lf 1613973)) (node (lf 1056879) (lf 9002920928561263624234) (lf 1056879) (lf 1056879)) (lf 112163272884268)) (node (node (lf 90068884532267569981440010) (lf 123153356161068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 139103053652125) (lf 81367887151112) (lf 139103053652125) (lf 139103053652125)) (node (lf 3408159) (lf 14093713490) (lf 3408159) (lf 3408159)) (lf 123158389522528))) (node (node (node (lf 1006739467) (lf 1135026961187029008) (lf 1006739467) (lf 1006739467)) (node (lf 1630403) (lf 918844280247222326) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 8707854071681992327180) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 12013723795) (lf 123153356161048) (lf 12013723795) (lf 12013723795)) (node (lf 51132458639373) (lf 81368088477704) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880279) (lf 990889780730806308) (lf 16577880279) (lf 16577880279)) (lf 13087211536)) (node (node (lf 990878240020267148) (lf 1008892086491807772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15034138824) (lf 1062972119015325738) (lf 15034138824) (lf 15034138824)) (node (lf 8658034785) (lf 107764085456946) (lf 8658034785) (lf 8658034785)) (lf 117660831105070)) (node (node (lf 11068532857727317475340) (lf 123151745204270) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1585337444088922144) (lf 1062942977795899400) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3244331) (lf 117653515730960)))) (node (node (node (node (lf 1106053) (lf 3624239120) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 1135019264605519918) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925315) (lf 7231790286609372577804) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 24740957921293) (lf 112155286667288) (lf 24740957921293) (lf 24740957921293)) (node (lf 98531217785703672605851654) (lf 1008908579166224442) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 138554371768524) (lf 93468420816916) (lf 138554371768524) (lf 138554371768524)) (lf 3539313)) (node (node (lf 5838659591) (lf 1008892084880785436) (lf 5838659591) (lf 5838659591)) (node (lf 12322920488879339945998) (lf 1004423672578670604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980599003) (lf 1062960569982205988) (lf 16980599003) (lf 16980599003)) (lf 10939662360)) (node (node (lf 2214830105) (lf 7516618796) (lf 2214830105) (lf 2214830105)) (node (lf 68725718605853) (lf 13556768842) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244301) (lf 15838576700) (lf 3244301) (lf 3244301)) (lf 119857706909750))) (node (node (node (lf 2483101701) (lf 109955995041808) (lf 2483101701) (lf 2483101701)) (node (lf 94905178124558541550600218) (lf 900822184887795764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443613413) (lf 7231889365801174908940) (lf 16443613413) (lf 16443613413)) (lf 3260747)) (node (node (lf 3154255887) (lf 138546786975768) (lf 3154255887) (lf 3154255887)) (node (lf 57729259986953) (lf 8043708269816829296716) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990771) (lf 107762072190996) (lf 1990771) (lf 1990771)) (lf 3391869)) (node (node (lf 10537361547) (lf 1008892084880850972) (lf 10537361547) (lf 10537361547)) (node (lf 1810643) (lf 122606955348004) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658288700) (lf 14764703782) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1008913529384468508)) (node (node (lf 10773348923200854310916) (lf 963882476215304236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 139103053766861) (lf 1099000919389798492) (lf 139103053766861) (lf 139103053766861)) (node (lf 3408153) (lf 129755526299716) (lf 3408153) (lf 3408153)) (lf 981894683016511560))) (node (node (node (lf 2617368583) (lf 1135009369000722448) (lf 2617368583) (lf 2617368583)) (node (lf 68723570810909) (lf 1135020364117164084) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925227) (lf 8707745985290935238668) (lf 1925227) (lf 1925227)) (lf 3539287)) (node (node (lf 1204243) (lf 963882476215304216) (lf 1204243) (lf 1204243)) (node (lf 8043708269824413548682) (lf 1008926170815397978) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724936103172250681444) (lf 311332) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3489947664)) (node (node (lf 51129237020685) (lf 8265069172313467502620) (lf 51129237020685) (lf 51129237020685)) (node (lf 16443482261) (lf 122609103093798) (lf 16443482261) (lf 16443482261)) (node (lf 974959) (lf 129753781469226) (lf 974959) (lf 974959)) (lf 123156241842220)) (node (node (lf 1053944578863022218) (lf 3624304686) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 778331) (lf 990873288056143880) (lf 778331) (lf 778331)) (node (lf 3522847) (lf 129757136912476) (lf 3522847) (lf 3522847)) (lf 138549404860528))) (node (node (node (lf 5033287691) (lf 138546787516432) (lf 5033287691) (lf 5033287691)) (node (lf 11953940561512800755778) (lf 1008918473160097846) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 68727060930667) (lf 765693303332306964) (lf 68727060930667) (lf 68727060930667)) (lf 3228003)) (node (node (lf 14161436819) (lf 138546787581976) (lf 14161436819) (lf 14161436819)) (node (lf 12249124504285601103884) (lf 14965587976) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 70926621122665) (lf 111055640952868) (lf 70926621122665) (lf 70926621122665)) (lf 10939105304)) (node (node (lf 270363) (lf 1134992876326813724) (lf 270363) (lf 270363)) (node (lf 50033349713947) (lf 1004410480989077554) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 134152364916786) (lf 3219847) (lf 3219847)) (lf 13087211566)) (node (node (lf 11142328850567594819598) (lf 918836583665713198) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876647) (lf 129749620326408) (lf 876647) (lf 876647)) (lf 3506477) (lf 8053260304)))) (node (node (node (node (lf 1597573) (lf 8053424144) (lf 1597573) (lf 1597573)) (node (lf 64325524299797) (lf 1008926169741606958) (lf 64325524299797) (lf 64325524299797)) (node (lf 8929278100447367282850) (lf 76968364376076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 81000834017446539126980612) (lf 123151745122328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 113812943986823) (lf 8265060189303468556360) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 7231925398996240449556) (lf 7584210991) (lf 7584210991)) (lf 3309941)) (node (node (lf 117657878806662) (lf 85765531271196) (lf 117657878806662) (lf 117657878806662)) (node (lf 1071978770998050958) (lf 122605478920212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846250203) (lf 15838576676) (lf 16846250203) (lf 16846250203)) (lf 13087211544)) (node (node (lf 6509830169) (lf 112155286749228) (lf 6509830169) (lf 6509830169)) (node (lf 68725718491165) (lf 14093639762) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375377) (lf 120953259130940) (lf 3375377) (lf 3375377)) (lf 138551552344118))) (node (node (node (lf 4630618117) (lf 119852807651344) (lf 4630618117) (lf 4630618117)) (node (lf 137451504287914) (lf 918844280247222324) (lf 137451504287914) (lf 137451504287914)) (node (lf 7986815079) (lf 801717703512834060) (lf 7986815079) (lf 7986815079)) (lf 3359055)) (node (node (lf 5301723143) (lf 7516618776) (lf 5301723143) (lf 5301723143)) (node (lf 13490503876) (lf 8265123241897275113548) (lf 13490503876) (lf 13490503876)) (node (lf 8255332435) (lf 111060607123476) (lf 8255332435) (lf 8255332435)) (lf 3506557)) (node (node (lf 12550627467) (lf 837755300114546716) (lf 12550627467) (lf 12550627467)) (node (lf 14832787653) (lf 122609103093796) (lf 14832787653) (lf 14832787653)) (node (lf 139105067245789) (lf 8117369126630537445418) (lf 139105067245789) (lf 139105067245789)) (lf 107212853674012)) (node (node (lf 10847144907794593103878) (lf 112158239719468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16980386013) (lf 765688905285599240) (lf 16980386013) (lf 16980386013)) (node (lf 3522841) (lf 13288407110) (lf 3522841) (lf 3522841)) (lf 109959216431171))) (node (node (node (lf 13355901063) (lf 1135017065582231568) (lf 13355901063) (lf 13355901063)) (node (lf 516155) (lf 119854821228596) (lf 516155) (lf 516155)) (node (lf 7449960491) (lf 8117477196528920117260) (lf 7449960491) (lf 7449960491)) (lf 3277149)) (node (node (lf 5570207763) (lf 112158239719448) (lf 5570207763) (lf 5570207763)) (node (lf 1679437) (lf 1135026961187274842) (lf 1679437) (lf 1679437)) (node (lf 16980549861) (lf 909820588183601188) (lf 16980549861) (lf 16980549861)) (lf 10939187216)) (node (node (lf 85837127537679366701088780) (lf 8265105201110486532124) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12618104422856248672278) (lf 134155384815654) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056431) (lf 1062942977796407338) (lf 2056431) (lf 2056431)) (lf 13087211564)) (node (node (lf 59926403964965) (lf 117653515960366) (lf 59926403964965) (lf 59926403964965)) (node (lf 1827035) (lf 4026826760) (lf 1827035) (lf 1827035)) (node (lf 3260709) (lf 1098999263142936668) (lf 3260709) (lf 3260709)) (lf 2952986640))) (node (node (node (lf 11476770955) (lf 85765396856856) (lf 11476770955) (lf 11476770955)) (node (lf 11953940561512599404548) (lf 900822187572265018) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930605) (lf 909808493555646484) (lf 68727060930605) (lf 68727060930605)) (lf 3211625)) (node (node (lf 29139004465157) (lf 900805692213264412) (lf 29139004465157) (lf 29139004465157)) (node (lf 130305886871693) (lf 1826824) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693419988264583272) (lf 6979813412) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 10939121688)) (node (node (lf 778273) (lf 109955994992684) (lf 778273) (lf 778273)) (node (lf 138003407790235) (lf 778300) (lf 138003407790235) (lf 138003407790235)) (node (lf 3318163) (lf 990899676335603772) (lf 3318163) (lf 3318163)) (lf 102265520603188)) (node (node (lf 63225610018867) (lf 102262634922030) (lf 63225610018867) (lf 63225610018867)) (node (lf 942187) (lf 13288128520) (lf 942187) (lf 942187)) (lf 3457327) (lf 85765396856848))))) (node (node (node (node (node (lf 155653) (lf 981870486713761808) (lf 155653) (lf 155653)) (node (lf 133053390676130) (lf 109958679560238) (lf 133053390676130) (lf 133053390676130)) (node (lf 1876163) (lf 851976) (lf 1876163) (lf 1876163)) (lf 3359031)) (node (node (lf 13624369291) (lf 85769423388696) (lf 13624369291) (lf 13624369291)) (node (lf 13758931077) (lf 918836586081779770) (lf 13758931077) (lf 13758931077)) (node (lf 110016824881924623227781164) (lf 1062930883167944724) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3285391)) (node (node (lf 10537312389) (lf 85769960390684) (lf 10537312389) (lf 10537312389)) (node (lf 1062970472097464516) (lf 1004400582834143244) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389615707) (lf 990899676335603748) (lf 8389615707) (lf 8389615707)) (lf 102265520603160)) (node (node (lf 778255) (lf 8053440556) (lf 778255) (lf 778255)) (node (lf 9224371956382669815962) (lf 134155384815676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457287) (lf 990902974870536252) (lf 3457287) (lf 3457287)) (lf 123158389325876))) (node (node (node (lf 1597579) (lf 117653515911184) (lf 1597579) (lf 1597579)) (node (lf 11437512784544503578646) (lf 8053981230) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7047258149) (lf 990868890009763852) (lf 7047258149) (lf 7047258149)) (lf 3293509)) (node (node (lf 918820095354028164) (lf 3624255512) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7896134315035445444742) (lf 9298140907827865796680) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407344877774) (lf 882786895388966932) (lf 131407344877774) (lf 131407344877774)) (lf 3424633)) (node (node (lf 1261025489527685128) (lf 981870486713958428) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12470512453668972421186) (lf 9932890132) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926889558125) (lf 1098999263142838308) (lf 70926889558125) (lf 70926889558125)) (lf 89620667023388)) (node (node (lf 417827) (lf 900822184887795756) (lf 417827) (lf 417827)) (node (lf 15101305051) (lf 852063) (lf 15101305051) (lf 15101305051)) (node (lf 3522835) (lf 108864805060676) (lf 3522835) (lf 3522835)) (lf 102265521045562))) (node (node (node (lf 13221601413) (lf 112155286749200) (lf 13221601413) (lf 13221601413)) (node (lf 33539064504349) (lf 1135017065582231604) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 990868890009960460) (lf 16577781959) (lf 16577781959)) (lf 3277139)) (node (node (lf 113259295359110) (lf 1008908577555300376) (lf 113259295359110) (lf 113259295359110)) (node (lf 99740291179273090748661770) (lf 9298167931624653324364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880275) (lf 9932963860) (lf 16577880275) (lf 16577880275)) (lf 3441023)) (node (node (lf 33537051025429) (lf 7600977378459460927516) (lf 33537051025429) (lf 33537051025429)) (node (lf 2007261) (lf 129757338239012) (lf 2007261) (lf 2007261)) (node (lf 139105000063196) (lf 1098971775351881770) (lf 139105000063196) (lf 139105000063196)) (lf 10939187244)) (node (node (lf 90067113590792198824411146) (lf 119854284357676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16980353229) (lf 81366276538376) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 134153975529546) (lf 3490077) (lf 3490077)) (lf 119857707090010))) (node (node (node (lf 9740205143286557491204) (lf 1135020364117164048) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 614467) (lf 8053981236) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 129751768203276) (lf 15906726059) (lf 15906726059)) (lf 3440993)) (node (node (lf 10134659219) (lf 119854821228568) (lf 10134659219) (lf 10134659219)) (node (lf 51132458688525) (lf 14965792804) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986896951) (lf 97860561813540) (lf 7986896951) (lf 7986896951)) (lf 123158389325840)) (node (node (lf 86322065875085) (lf 981870488727535644) (lf 86322065875085) (lf 86322065875085)) (node (lf 1843415) (lf 14966669354) (lf 1843415) (lf 1843415)) (node (lf 8658067569) (lf 97863514685490) (lf 8658067569) (lf 8658067569)) (lf 10939187246)) (node (node (lf 59927477723173) (lf 138546787024942) (lf 59927477723173) (lf 59927477723173)) (node (lf 1585320401457348640) (lf 93462515236872) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3227943) (lf 109955994812432)))) (node (node (node (node (lf 155659) (lf 1134992876326060048) (lf 155659) (lf 155659)) (node (lf 33538661834773) (lf 1008918473160097838) (lf 33538661834773) (lf 33538661834773)) (node (lf 1892547) (lf 666609713080860684) (lf 1892547) (lf 1892547)) (lf 3359035)) (node (node (lf 15944059559947) (lf 3624239128) (lf 15944059559947) (lf 15944059559947)) (node (lf 56630687899719) (lf 8265123232001670463546) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307833233612) (lf 765693304540315668) (lf 130307833233612) (lf 130307833233612)) (lf 3457393)) (node (node (lf 3691192343) (lf 900805692213280796) (lf 3691192343) (lf 3691192343)) (node (lf 8707854107422429315212) (lf 14966423564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8255135803) (lf 13288128548) (lf 8255135803) (lf 8255135803)) (lf 119859854393368)) (node (node (lf 1826971) (lf 112155286732844) (lf 1826971) (lf 1826971)) (node (lf 53332555816989) (lf 14966882372) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293449) (lf 14093533244) (lf 3293449) (lf 3293449)) (lf 138551552344116))) (node (node (node (lf 1089541) (lf 138546786975760) (lf 1089541) (lf 1089541)) (node (lf 32439015923739) (lf 123151745204276) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 76969840787468) (lf 7852564549) (lf 7852564549)) (lf 3162443)) (node (node (lf 112160656171140) (lf 123151745138712) (lf 112160656171140) (lf 112160656171140)) (node (lf 1646665) (lf 109959216758856) (lf 1646665) (lf 1646665)) (node (lf 1657395039200723052) (lf 1062930883168141332) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539321)) (node (node (lf 3959644179) (lf 1134992876326256668) (lf 3959644179) (lf 3959644179)) (node (lf 16309248211) (lf 1004423673115541524) (lf 16309248211) (lf 16309248211)) (node (lf 68726792364093) (lf 120952453562406) (lf 68726792364093) (lf 68726792364093)) (lf 89620667088924)) (node (node (lf 55528894341157) (lf 109958679560236) (lf 55528894341157) (lf 55528894341157)) (node (lf 14832853197) (lf 16375513183) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 115461874925636) (lf 3293461) (lf 3293461)) (lf 918844288233209928))) (node (node (node (lf 1543577607) (lf 981886979388424208) (lf 1543577607) (lf 1543577607)) (node (lf 68723570860061) (lf 1135019264605519924) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642313) (lf 7453367388276404027404) (lf 66528037642313) (lf 66528037642313)) (lf 3408215)) (node (node (lf 1224996691971784716) (lf 109958679560216) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 129206509478091) (lf 9298140915524447191126) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 8707854076080038838292) (lf 16309182643) (lf 16309182643)) (lf 13086425104)) (node (node (lf 51129505521685) (lf 918820093407363100) (lf 51129505521685) (lf 51129505521685)) (node (lf 2007189) (lf 14965768230) (lf 2007189) (lf 2007189)) (node (lf 1056863) (lf 115460130095146) (lf 1056863) (lf 1056863)) (lf 117660831105068)) (node (node (lf 102266058326154) (lf 1135030259721961516) (lf 102266058326154) (lf 102266058326154)) (node (lf 9298167940976811278492) (lf 891794094777597960) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3440927) (lf 129756465823826) (lf 3440927) (lf 3440927)) (lf 1135030264486920288))) (node (node (node (lf 2885787659) (lf 123152819290128) (lf 2885787659) (lf 2885787659)) (node (lf 1663171) (lf 109959216431158) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 9003001976861882023948) (lf 16846250155) (lf 16846250155)) (lf 3539297)) (node (node (lf 14161207443) (lf 1135030259721961496) (lf 14161207443) (lf 14161207443)) (node (lf 59928551661581) (lf 81370235961352) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781975) (lf 97863514603556) (lf 16577781975) (lf 16577781975)) (lf 138549404860432)) (node (node (lf 120956816408724) (lf 9298167905236374257692) (lf 120956816408724) (lf 120956816408724)) (node (lf 1794139) (lf 1099000916034355242) (lf 1794139) (lf 1794139)) (node (lf 8657969249) (lf 9002893911361545863218) (lf 8657969249) (lf 8657969249)) (lf 119857706909742)) (node (node (lf 25841409253391) (lf 7516635182) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101313244) (lf 111055640952840) (lf 15101313244) (lf 15101313244)) (lf 3309867) (lf 119852807421968)))) (node (node (node (node (lf 1138821) (lf 112155286667280) (lf 1138821) (lf 1138821)) (node (lf 64324987412501) (lf 1008919572671741998) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925283) (lf 81373255860236) (lf 1925283) (lf 1925283)) (lf 3522875)) (node (node (lf 42333143965709) (lf 113254932512792) (lf 42333143965709) (lf 42333143965709)) (node (lf 98531217821732469624815622) (lf 9298167921729048674362) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211051) (lf 8117333085738890510356) (lf 7584211051) (lf 7584211051)) (lf 3424627)) (node (node (lf 5838921751) (lf 85769423536156) (lf 5838921751) (lf 5838921751)) (node (lf 12322920488879339913230) (lf 122604942589964) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980598971) (lf 14093533220) (lf 16980598971) (lf 16980598971)) (lf 7516741656)) (node (node (lf 2214830097) (lf 8053489708) (lf 2214830097) (lf 2214830097)) (node (lf 68725987057741) (lf 14966931530) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293453) (lf 16375513148) (lf 3293453) (lf 3293453)) (lf 123158389325878))) (node (node (node (lf 4630585349) (lf 112155286732816) (lf 4630585349) (lf 4630585349)) (node (lf 102816351084699) (lf 1008908577555300404) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676933) (lf 7453250294686092181516) (lf 15906676933) (lf 15906676933)) (lf 3293515)) (node (node (lf 5301739535) (lf 102258474123288) (lf 5301739535) (lf 5301739535)) (node (lf 57729259970569) (lf 8265069198701746569292) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679251) (lf 8117450179329202356244) (lf 7852679251) (lf 7852679251)) (lf 3416479)) (node (node (lf 12550643867) (lf 7379535384781250838556) (lf 12550643867) (lf 12550643867)) (node (lf 1728709) (lf 122607492284452) (lf 1728709) (lf 1728709)) (node (lf 114852675792889672121417788) (lf 801734196187250730) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 89620667564060)) (node (node (lf 10773348927598900822020) (lf 981896874993221676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121510733389981) (lf 1099008066416705644) (lf 121510733389981) (lf 121510733389981)) (node (lf 3424537) (lf 134153572876356) (lf 3424537) (lf 3424537)) (lf 1008916280780783688))) (node (node (node (lf 4765048839) (lf 918844280247222288) (lf 4765048839) (lf 4765048839)) (node (lf 68723570745373) (lf 117655261069364) (lf 68723570745373) (lf 68723570745373)) (node (lf 8255283307) (lf 9002893890470824935436) (lf 8255283307) (lf 8255283307)) (lf 3359067)) (node (node (lf 1543675923) (lf 981896874993221656) (lf 1543675923) (lf 1543675923)) (node (lf 8634004080183119200394) (lf 1008926171352268890) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724918087124272316468) (lf 120952453382180) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 10939170832)) (node (node (lf 51131384569877) (lf 927827292662120476) (lf 51131384569877) (lf 51131384569877)) (node (lf 16443285653) (lf 1826854) (lf 16443285653) (lf 16443285653)) (node (lf 909407) (lf 9002956957358282653738) (lf 909407) (lf 909407)) (lf 123158389325868)) (node (node (lf 1053944578863022218) (lf 109955995041838) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 778327) (lf 1062930883167813640) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 134155183489116) (lf 3178789) (lf 3178789)) (lf 138549404860536))) (node (node (node (lf 5033517067) (lf 138546787581968) (lf 5033517067) (lf 5033517067)) (node (lf 11953832472922519257092) (lf 112157702848566) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129722712109) (lf 801722100888141844) (lf 62129722712109) (lf 62129722712109)) (lf 3309923)) (node (node (lf 7748434236364146507923) (lf 85764994334748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130305886871749) (lf 14965768200) (lf 130305886871749) (lf 130305886871749)) (node (lf 13872528070710259515496) (lf 491556) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 4496654360)) (node (node (lf 270359) (lf 3490037804) (lf 270359) (lf 270359)) (node (lf 67626072629275) (lf 1099000916571226162) (lf 67626072629275) (lf 67626072629275)) (node (lf 3227907) (lf 9003001997752602951730) (lf 3227907) (lf 3227907)) (lf 138549404860462)) (node (node (lf 1466419) (lf 981886979388424238) (lf 1466419) (lf 1466419)) (node (lf 942183) (lf 891820483057057800) (lf 942183) (lf 942183)) (lf 3359023) (lf 138546786795536)))) (node (node (node (node (lf 1138823) (lf 3490037776) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 1135026961187029038) (lf 64324987297813) (lf 64324987297813)) (node (lf 1876069) (lf 76969840771084) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 81000834017453136196747268) (lf 7516553240) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 127007083520135) (lf 918844282663174216) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927727) (lf 97866467393556) (lf 7449927727) (lf 7449927727)) (lf 3342709)) (node (node (lf 13745439023113) (lf 837755296490618908) (lf 13745439023113) (lf 13745439023113)) (node (lf 1071978770998018190) (lf 1004400583371014164) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846119099) (lf 16375513124) (lf 16846119099) (lf 16846119099)) (lf 138549404860440)) (node (node (lf 6509830161) (lf 117653515976748) (lf 6509830161) (lf 6509830161)) (node (lf 12839492374438441861196) (lf 14966997074) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3440913) (lf 1062970465587003452) (lf 3440913) (lf 3440913)) (lf 900822190994817082))) (node (node (node (lf 2483200005) (lf 123151745187856) (lf 2483200005) (lf 2483200005)) (node (lf 137451504287898) (lf 927851479636181044) (lf 137451504287898) (lf 137451504287898)) (node (lf 7047274567) (lf 9002812825677532119052) (lf 7047274567) (lf 7047274567)) (lf 3457359)) (node (node (lf 5301985295) (lf 8053489688) (lf 5301985295) (lf 5301985295)) (node (lf 1663051) (lf 981896876469731404) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 8117477200926966628372) (lf 7718199347) (lf 7718199347)) (lf 3539325)) (node (node (lf 14698111115) (lf 7527172387765978988572) (lf 14698111115) (lf 14698111115)) (node (lf 16443400389) (lf 778276) (lf 16443400389) (lf 16443400389)) (node (lf 139104664527069) (lf 11408998442) (lf 139104664527069) (lf 139104664527069)) (lf 1135014318951071772)) (node (node (lf 10847144912192639614982) (lf 1135019264605519916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101304989) (lf 76969840574472) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 134153707094086) (lf 3375389) (lf 3375389)) (lf 1008918479804039244))) (node (node (node (lf 108861718642823) (lf 1008918473160097808) (lf 108861718642823) (lf 108861718642823)) (node (lf 516151) (lf 1135026961187029044) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 8707773006888699510796) (lf 7181262891) (lf 7181262891)) (lf 3342685)) (node (node (lf 5570224147) (lf 1135019264605519896) (lf 5570224147) (lf 5570224147)) (node (lf 51132458688581) (lf 123153356292192) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554908754148) (lf 11408850980) (lf 138554908754148) (lf 138554908754148)) (lf 102265520603152)) (node (node (lf 85837127663781805736280084) (lf 963856089681149980) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12618104422856248573974) (lf 122606955495466) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056415) (lf 882803388063383602) (lf 2056415) (lf 2056415)) (lf 138549404860460)) (node (node (lf 33538124898317) (lf 119852807651374) (lf 33538124898317) (lf 33538124898317)) (node (lf 1827031) (lf 108856349065224) (lf 1827031) (lf 1827031)) (node (lf 3309861) (lf 9003074078436385194076) (lf 3309861) (lf 3309861)) (lf 3087204368))) (node (node (node (lf 13624254603) (lf 837755296490422296) (lf 13624254603) (lf 13624254603)) (node (lf 13758963909) (lf 900822188109135930) (lf 13758963909) (lf 13758963909)) (node (lf 62129722466349) (lf 9932406804) (lf 62129722466349) (lf 62129722466349)) (lf 3309929)) (node (node (lf 10182728842672787832836) (lf 918820090991181852) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 130306960629957) (lf 1004384090159480844) (lf 130306960629957) (lf 130306960629957)) (node (lf 1693423836756623464) (lf 129749620326436) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 4496670744)) (node (node (lf 221207) (lf 112155286683692) (lf 221207) (lf 221207)) (node (lf 9224371956933029675210) (lf 1826876) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 107759119401020) (lf 3326211) (lf 3326211)) (lf 107214866432052)) (node (node (lf 63225878437907) (lf 1135009369000722478) (lf 63225878437907) (lf 63225878437907)) (node (lf 106994141370981130044981282) (lf 990900775847247880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522863) (lf 837755296490422288))))) (node (node (node (node (node (lf 286725) (lf 1008892084880637968) (lf 286725) (lf 286725)) (node (lf 133052920774802) (lf 109959216431150) (lf 133052920774802) (lf 133052920774802)) (node (lf 1876131) (lf 16375513096) (lf 1876131) (lf 1876131)) (lf 3424567)) (node (node (lf 13624500363) (lf 1134992876326060056) (lf 13624500363) (lf 13624500363)) (node (lf 15369543813) (lf 918836586618650682) (lf 15369543813) (lf 15369543813)) (node (lf 139104127639757) (lf 1098959680723779604) (lf 139104127639757) (lf 139104127639757)) (lf 3375473)) (node (node (lf 85771907383428) (lf 1134992876326191132) (lf 85771907383428) (lf 85771907383428)) (node (lf 990904631520952460) (lf 122604942229516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389615675) (lf 107759119400996) (lf 8389615675) (lf 8389615675)) (lf 109964249595928)) (node (node (lf 86441664369572614215221262) (lf 138546786975788) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810525) (lf 1004413780731969604) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 111057654333500) (lf 3178761) (lf 3178761)) (lf 10939662388))) (node (node (node (lf 1335443) (lf 123151745138704) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503480342) (lf 138546787516462) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7852630117) (lf 76972793561100) (lf 7852630117) (lf 7852630117)) (lf 3342661)) (node (node (lf 112159649513604) (lf 109955994992664) (lf 112159649513604) (lf 112159649513604)) (node (lf 8486430125394151096454) (lf 1008916275210747976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 70926084186217) (lf 9932603412) (lf 70926084186217) (lf 70926084186217)) (lf 3449251)) (node (node (lf 1269787) (lf 1008892084880834588) (lf 1269787) (lf 1269787)) (node (lf 12470404365078690807826) (lf 14966489108) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329366109) (lf 129749620686884) (lf 68727329366109) (lf 68727329366109)) (lf 107212853067804)) (node (node (lf 1400995) (lf 1008908577555300396) (lf 1400995) (lf 1400995)) (node (lf 123709890977997) (lf 1826920) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178773) (lf 111063828348996) (lf 3178773) (lf 3178773)) (lf 102265521111098))) (node (node (node (lf 13221666949) (lf 123151745204240) (lf 13221666949) (lf 13221666949)) (node (lf 68723570860085) (lf 981896874993221684) (lf 68723570860085) (lf 68723570860085)) (node (lf 135255904018630) (lf 76972793757708) (lf 135255904018630) (lf 135255904018630)) (lf 3293523)) (node (node (lf 9346855575561) (lf 102262098051096) (lf 9346855575561) (lf 9346855575561)) (node (lf 99740291233316286277107722) (lf 112158240014412) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880243) (lf 129752305074196) (lf 16577880243) (lf 16577880243)) (lf 3473791)) (node (node (lf 33537051025421) (lf 7896125283639350624284) (lf 33537051025421) (lf 33537051025421)) (node (lf 1810581) (lf 134155384815652) (lf 1810581) (lf 1810581)) (node (lf 139104597410012) (lf 107763548586026) (lf 139104597410012) (lf 139104597410012)) (lf 102265520603180)) (node (node (lf 90068884478223274941366282) (lf 1135026961187029036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738461) (lf 765693303332175880) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 8707854105766852788298) (lf 3522845) (lf 3522845)) (lf 1135026963804553306))) (node (node (node (lf 9740205143287027277828) (lf 1135024762163740688) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 680003) (lf 138546787516468) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 134149814779916) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 10403094675) (lf 1135026961187029016) (lf 10403094675) (lf 10403094675)) (node (lf 59928551710733) (lf 14965792806) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798679) (lf 882803388063301668) (lf 7986798679) (lf 7986798679)) (lf 10939662352)) (node (node (lf 121506572181645) (lf 9298140883638609985564) (lf 121506572181645) (lf 121506572181645)) (node (lf 1761481) (lf 1004418177033715754) (lf 1761481) (lf 1761481)) (node (lf 8658067553) (lf 1062947375842558002) (lf 8658067553) (lf 8658067553)) (lf 102265520603182)) (node (node (lf 59926403915789) (lf 109955995058222) (lf 59926403915789) (lf 59926403915789)) (node (lf 12987084341976450695200) (lf 11408850952) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309863) (lf 112155286503440)))) (node (node (node (node (lf 286739) (lf 3087368208) (lf 286739) (lf 286739)) (node (lf 64325524299827) (lf 112157702848558) (lf 64325524299827) (lf 64325524299827)) (node (lf 1892515) (lf 6567707499954620760076) (lf 1892515) (lf 1892515)) (lf 3391803)) (node (node (lf 42333143932939) (lf 102258474057752) (lf 42333143932939) (lf 42333143932939)) (node (lf 56630687948871) (lf 981886980865081402) (lf 56630687948871) (lf 56630687948871)) (node (lf 138554371817676) (lf 7231889370199221420052) (lf 138554371817676) (lf 138554371817676)) (lf 3482023)) (node (node (lf 5838675991) (lf 918820090991198236) (lf 5838675991) (lf 5838675991)) (node (lf 1062970472097415308) (lf 1004418175020449804) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980599027) (lf 13556596772) (lf 16980599027) (lf 16980599027)) (lf 123158389325848)) (node (node (lf 1237135) (lf 117653515960364) (lf 1237135) (lf 1237135)) (node (lf 68725718605901) (lf 1062972120760156228) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326217) (lf 14764703804) (lf 3326217) (lf 3326217)) (lf 102265520603190))) (node (node (node (lf 872488965) (lf 3624304656) (lf 872488965) (lf 872488965)) (node (lf 67623924883483) (lf 7516635188) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852564517) (lf 990868890009780236) (lf 7852564517) (lf 7852564517)) (lf 3195211)) (node (node (lf 1140973579) (lf 7516569624) (lf 1140973579) (lf 1140973579)) (node (lf 57729259987013) (lf 1135017065582559304) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200723048) (lf 1098959680723976212) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3187075)) (node (node (lf 6107389979) (lf 900805692213346332) (lf 6107389979) (lf 6107389979)) (node (lf 14698569875) (lf 1099000914557960212) (lf 14698569875) (lf 14698569875)) (node (lf 114852675792889672658419804) (lf 129749620326438) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 837759151358033948)) (node (node (lf 10773132750418740527108) (lf 109959216431148) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16980353243) (lf 16376389748) (lf 16980353243) (lf 16980353243)) (node (lf 3326229) (lf 120959433146436) (lf 3326229) (lf 3326229)) (lf 927851487487967304))) (node (node (node (lf 2617319431) (lf 1008908577555300368) (lf 2617319431) (lf 2617319431)) (node (lf 33538661785629) (lf 1008919572671742004) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282160193960349040712) (lf 107761535320076) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424599)) (node (node (lf 1224996691971784712) (lf 109959216431128) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 113813212455051) (lf 1008923971792142422) (lf 113813212455051) (lf 113813212455051)) (node (lf 2007157) (lf 93461307244580) (lf 2007157) (lf 2007157)) (lf 107212852920336)) (node (node (lf 33537319477261) (lf 918820093944234012) (lf 33537319477261) (lf 33537319477261)) (node (lf 16443482309) (lf 122608700391462) (lf 16443482309) (lf 16443482309)) (node (lf 1007735) (lf 120957688315946) (lf 1007735) (lf 1007735)) (lf 119857706909740)) (node (node (lf 128655344099490) (lf 8053981228) (lf 128655344099490) (lf 128655344099490)) (node (lf 1826911) (lf 909808493555515400) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 134154512400466) (lf 3473695) (lf 3473695)) (lf 10939727984))) (node (node (node (lf 5033271307) (lf 123153356161040) (lf 5033271307) (lf 5033271307)) (node (lf 1728707) (lf 1135017065582231606) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 1098955282677825548) (lf 15772246187) (lf 15772246187)) (lf 3162467)) (node (node (lf 12013756563) (lf 8053981208) (lf 12013756563) (lf 12013756563)) (node (lf 59929625468941) (lf 4228153352) (lf 59929625468941) (lf 59929625468941)) (node (lf 135805928259798) (lf 1098976173398310948) (lf 135805928259798) (lf 135805928259798)) (lf 107212852920344)) (node (node (lf 120956816408716) (lf 85769960947740) (lf 120956816408716) (lf 120956816408716)) (node (lf 51133398278219) (lf 97862910705714) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162371) (lf 9002920932959310135346) (lf 3162371) (lf 3162371)) (lf 123158389325870)) (node (node (lf 61026049777679) (lf 138546787041326) (lf 61026049777679) (lf 61026049777679)) (node (lf 843877) (lf 491528) (lf 843877) (lf 843877)) (lf 3326251) (lf 123151744958480)))) (node (node (node (node (lf 1204357) (lf 123151745122320) (lf 1204357) (lf 1204357)) (node (lf 33538661720085) (lf 1135020364117164078) (lf 33538661720085) (lf 33538661720085)) (node (lf 1990851) (lf 8117234002149041668108) (lf 1990851) (lf 1990851)) (lf 3277117)) (node (node (lf 42334217707533) (lf 117653515894808) (lf 42334217707533) (lf 42334217707533)) (node (lf 118211393167559) (lf 1135009369001164858) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211047) (lf 9002776801278559600660) (lf 7584211047) (lf 7584211047)) (lf 3178869)) (node (node (lf 14429642899) (lf 85769960407068) (lf 14429642899) (lf 14429642899)) (node (lf 1071978770998051014) (lf 1099000914021089292) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315739) (lf 14764703780) (lf 16846315739) (lf 16846315739)) (lf 13087146008)) (node (node (lf 6509830173) (lf 138546787024940) (lf 6509830173) (lf 6509830173)) (node (lf 53332555702301) (lf 1004418179181199434) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326221) (lf 115455700910140) (lf 3326221) (lf 3326221)) (lf 10939662390))) (node (node (node (lf 1409392645) (lf 113254932578320) (lf 1409392645) (lf 1409392645)) (node (lf 138001260109995) (lf 102262634922036) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547845) (lf 93467883945996) (lf 16443547845) (lf 16443547845)) (lf 3342667)) (node (node (lf 5301723147) (lf 112155286732824) (lf 5301723147) (lf 5301723147)) (node (lf 1477237857281671176) (lf 8043744298613848326220) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7852679219) (lf 8707745989688981749780) (lf 7852679219) (lf 7852679219)) (lf 3441021)) (node (node (lf 14698127515) (lf 7527109337371195686940) (lf 14698127515) (lf 14698127515)) (node (lf 2007251) (lf 14965768228) (lf 2007251) (lf 2007251)) (node (lf 114852675792886373586534460) (lf 7453286339975785627690) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 107212853608476)) (node (node (lf 88255274414894044026257412) (lf 1008918473160097836) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139103053766813) (lf 666609712007053320) (lf 139103053766813) (lf 139103053766813)) (node (lf 3473689) (lf 8707854102468317904964) (lf 3473689) (lf 3473689)) (lf 109964249923656))) (node (node (node (lf 79187223900077411688054791) (lf 109958679560208) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11658900734477227950124) (lf 1008926169741606964) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7315742795) (lf 108861046964236) (lf 7315742795) (lf 7315742795)) (lf 3178845)) (node (node (lf 1812111379) (lf 1008918473160097816) (lf 1812111379) (lf 1812111379)) (node (lf 8634058123378647646346) (lf 9298167939321234718810) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724936101522781798452) (lf 93462515236900) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 4496719888)) (node (node (lf 51131384569869) (lf 9298086840443081441308) (lf 51131384569869) (lf 51131384569869)) (node (lf 1098999269451923604) (lf 122609640030246) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 115457138689183988937637950) (lf 8707854088174666743850) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 10939662380)) (node (node (lf 33538124898341) (lf 112155286732846) (lf 33538124898341) (lf 33538124898341)) (node (lf 778319) (lf 93461307228168) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 16375513192) (lf 3195173) (lf 3195173)) (lf 138551552344184))) (node (node (node (lf 9597722763) (lf 85764859985944) (lf 9597722763) (lf 9597722763)) (node (lf 97926681079912863791333380) (lf 112158239719478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722662957) (lf 81367887282196) (lf 62129722662957) (lf 62129722662957)) (lf 3342691)) (node (node (lf 1220629) (lf 85765396987932) (lf 1220629) (lf 1220629)) (node (lf 112713566560397) (lf 122608700391432) (lf 112713566560397) (lf 112713566560397)) (node (lf 13872528070710259515496) (lf 115454224334884) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 13086588952)) (node (node (lf 270351) (lf 3624255532) (lf 270351) (lf 270351)) (node (lf 104576584825608357357961242) (lf 122608700391484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3285391) (lf 909834881834975292) (lf 3285391) (lf 3285391)) (lf 138551552344110)) (node (node (lf 32439284441139) (lf 1008908577555300398) (lf 32439284441139) (lf 32439284441139)) (node (lf 843843) (lf 13153894408) (lf 843843) (lf 843843)) (lf 3408175) (lf 85764859985936)))) (node (node (node (node (lf 1597575) (lf 102258474074128) (lf 1597575) (lf 1597575)) (node (lf 11363716799950764785684) (lf 123152819290158) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7315726437) (lf 882782497342259212) (lf 7315726437) (lf 7315726437)) (lf 3195205)) (node (node (lf 112710479093899) (lf 8053424152) (lf 112710479093899) (lf 112710479093899)) (node (lf 127008023109831) (lf 9298077857433082495048) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 801722104512135188) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 18143619751945) (lf 900805692213329948) (lf 18143619751945) (lf 18143619751945)) (node (lf 8781650092016033906830) (lf 122605479100436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072701) (lf 1062964968028782628) (lf 2072701) (lf 2072701)) (lf 138551552344088)) (node (node (lf 303139) (lf 123151745204268) (lf 303139) (lf 303139)) (node (lf 12839366271999406604316) (lf 14764703807) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3457297) (lf 1098999263142838332) (lf 3457297) (lf 3457297)) (lf 918836589504331834))) (node (node (node (lf 4630683653) (lf 7516618768) (lf 4630683653) (lf 4630683653)) (node (lf 137451504222362) (lf 981894675969933364) (lf 137451504222362) (lf 137451504222362)) (node (lf 7047274535) (lf 882782497342455820) (lf 7047274535) (lf 7047274535)) (lf 3539279)) (node (node (lf 81605370723237347941498886) (lf 112155286749208) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 58829979623499) (lf 981896877006602316) (lf 58829979623499) (lf 58829979623499)) (node (lf 111830139851395719213236274) (lf 8707773011286746021908) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3359103)) (node (node (lf 14698373275) (lf 900805694897848348) (lf 14698373275) (lf 14698373275)) (node (lf 14161584277) (lf 1826852) (lf 14161584277) (lf 14161584277)) (node (lf 1139548161054703836) (lf 990885382684377130) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 10939121708)) (node (node (lf 1400875) (lf 1008923970718318636) (lf 1400875) (lf 1400875)) (node (lf 139103322218701) (lf 9395339272) (lf 139103322218701) (lf 139103322218701)) (node (lf 3391773) (lf 115462277578826) (lf 3391773) (lf 3391773)) (lf 1008923977362178134))) (node (node (node (lf 13745036271621) (lf 112157702848528) (lf 13745036271621) (lf 13745036271621)) (node (lf 516143) (lf 123152819290164) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 115458116829196) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 5570256915) (lf 113257214492696) (lf 5570256915) (lf 5570256915)) (node (lf 59928551710789) (lf 1135030259722092640) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147495) (lf 945849385739436068) (lf 8121147495) (lf 8121147495)) (lf 109964249595920)) (node (node (lf 85837127663781805736280076) (lf 9298122869240100470812) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14430134471) (lf 1004410480452206634) (lf 14430134471) (lf 14430134471)) (node (lf 2023663) (lf 909824986230259762) (lf 2023663) (lf 2023663)) (lf 138551552344108)) (node (node (lf 59927477723179) (lf 123151745187886) (lf 59927477723179) (lf 59927477723179)) (node (lf 1827023) (lf 294920) (lf 1827023) (lf 1827023)) (node (lf 3326245) (lf 1099008059235991656) (lf 3326245) (lf 3326245)) (lf 3489857552))) (node (node (node (lf 11476787339) (lf 918820090991050776) (lf 11476787339) (lf 11476787339)) (node (lf 15369576645) (lf 9298059835337991585850) (lf 15369576645) (lf 15369576645)) (node (lf 68726792233005) (lf 945837291111481364) (lf 68726792233005) (lf 68726792233005)) (lf 3178861)) (node (node (lf 10182836929063844724740) (lf 981870486713892892) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 121509793800333) (lf 122604942032908) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693423836756607080) (lf 134148203708452) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 13086605336)) (node (node (lf 221199) (lf 117653515911212) (lf 221199) (lf 221199)) (node (lf 8191345281055680184474) (lf 122609640030268) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3482023) (lf 1062957271447273532) (lf 3482023) (lf 3482023)) (lf 109964249595956)) (node (node (lf 92487031301390908245950482) (lf 918844280247222318) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1892581) (lf 1062958370958917640) (lf 1892581) (lf 1892581)) (lf 3162419) (lf 918820090991050768))))))
set_option maxRecDepth 524288 in
private def p19123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c2c945cf8d5e173a05fc6af017d15be357856e8c831abc32045578d8e155a33ac6cb0aad19ce36185568ce31b242ab466f8d8a155a2e9c6bf0aad12fe34a84be87fb19cc1fe45d18ce20ff22e7c66f07f9173633b83fc8b9319d41fe41878ba2061a2d2c5cf030d16662e981868b0b17340c345838b92061a071c5a501c502fe2cc80be80af160c02b457d8b0a015a008c57d002115e62bc80108aeb15d400845718ae200422b7c56f002108c612d82308467096c119437787a60dda1adc3d506b50d761ea835c862b0f5c18a42c384ca0b0a163c265058d0cae133832a87cf0f441f343e387a20f8a1f2c3d107c939ee0d38e7a890b0f6c24243e9833a0fa272cc45d1cb139061368e4085a709b41694e47899a391a71ac26d1c6938461308e109c4710ac7114e2f84b638ba16ac26d05a90a5613182948c5f09a43174581876e160218fc3df063d07360d381cc83a3069c0e841cf834e073a144c26905110df61ed837c85b309b416c42d184da0b426f6c1a91bd90c661ef8318862f0f7c18b431d87be0c72101c1a90405081e0d48206866309bc19842a984d60aa21b1c3dd06c508160d48204841306a410441d5834e0752155c26b05550a9e13582a6854709ac15142a584d60a9216bc26d05ad0e161ed838487030f6c1c0437f87b60dfa1c1c3db070537a61368de887db0f641f641d3834e074a716c1a91c593a0e0918e818cca16d635385b48b97172c0c34e7f807e09e2328c66b0ca1181e35386069cfb189434d4e7b80fe074273cc5ad0d3509e613082789cef144c1db85429ceb065c336815d0b8f186c2e34e738a2a08ea1f5c3d107d539c633286a58d4e1a925dbce711ce605540ab8bb69ce72f4c0a88bc09ce32f2c5de815317e13226130803f01fe179413c4c2f991230bc0a88d2c8bdf18642f741ff834a07fa737c51504793806032867d0b1b197c2c645f59c0217d2736c515047d39ae09a816e83a711bc04381d29cd3158c26885329ccf108c22841c5834601b40e24e65834601b40e44c5d90de024c4b54c4d989a317462882df18d531766268c5d05ba314a731c2b5084609e262ec2e3189b317462d82e91899398655e8ac907162b0a72fc5650a65397617282e11b6d396e01d827a9cb3068c03a81c884f710a413d46258cbe1892715c0db007a08747068df501fd16b632f85ac8bd7098417581531c2238ac2f2c6270b5f18642d7459f833a15b41e8849b04be02cc11486610cce1b0434785c90bea1afc2cf868d1cae07cc06680cf095a12bc0df843f009e01b40178459083e07242f685eb0cbe1a7c2bc86730bca00441fe81bd022213940c38557024e140411f4e578936097c05981f09cab15942828479071e14d42568e538d661ad43444e51893611ec25643e987a215b41f44e4f884e14a42414e4d885611640d1806d1c46071c6fe85d49c9709ac1ef83dd055517fe35785fe9c93392423d847d158939264db84791399391e0798330844b09741124e458b12187a721c03504ed0b4e03e82d29c8304dc09982d29c7f1b042fa4e3d8cc616fe35a85be9c6f380431d40ad8a22143c20d40a98152005405642d580fa0b526e1cdc31b6638dc6d34dc39b860b8416f8c649b87370c1768c589c7705fc0664e398a260edc2a2437982560de271bc2e705be313a71ac07d05ad38ce7198db305d63192719c2e905de313a718cc611ba60bb46d746698cd619a2717c50d025e08c2716c4cd01e6081a715c21501b20402358c42503690a5622080550529175e03185d70b131ac42c44e298c3a09e2713c6810bb1389629382ef090509ce13082729c47067c01c81e7036d3886130827a9c3f120c70ec6210d031a7c3404e1b8432385e29484d68bd3385c2f4457b8c4a15ec70cc5dd036515de2bb869909ad18b63168e178d5e187270ac1530139384e31686af0ba93846216803f04f5383e06d81009c1b10bc10e81b69c13065c0c383e70b921b043304dfb84ce12d406d832a9bf304046fac5db0b571a142d5462f808a0a222f1c4fd0ae716e433586aa890b144c1c0448180f6028a1f8c48507e21202073c45705c6120a072c07b03a1002607380e50321000602f80b3000237d46fd80331bfe00c40168c7d014e01f403c80ad02ce0cfc59f8d0f1a2e34541bf836f1155000605980b5006600c46fa8c7d1bf237ec01980090006382416d82f71a1e115c162862f0ae6178c0008cd29c1300b41aa8471015a029c0b3807b00fa151c68b8d1d19ba33d47048d0e9c17077c6704e098a52077c17189bc9c0f016c015431b87be0c6a702c5e70c53197c3144e038aae12bc35f8e018d821a1a003c6af0c5900060038001087e06ea6ffc3011a3537f635785e89bf700d40198d028c8b15dc322467b8ae619ea6fcc0331a3137de318869f0c8537d6019802f184518d62bd86348bc31abc2f046018c0237ce34f85ea9be303446f7c66709271a3c2cf4117822e0464015448f8926100424745818a2604dc1c0457f893615b41e980b3033a0fa433086670b0215fc32a859f0d1a0de406682e7095937b607482069bd706240b74de9826604dc16b4de785da35da6f2c18b02dd378e6f18c4905d636726f1c2ed05d231120d9c19f0365378661d8c1d0426312a13ac26104e930366f08de3005e00cc6064de39bc22f1401c8bb69bc300c401b803d1771) (ReplayFast.packedGroup 6 0x12a27a5c60b0cd939267a58e4913913d3e0cb812b071a3a327a6c10d09c6089a7a5ce4915be11fc56149079e92271c1c689069e930e2c1cc88fe9e8f11ec29b4f458716221a7a1c5051c993d0627084f8933b0434087899c9b8f043479e4da9826205a2078cc4d0d3236a41768dc681db03c407681909e7f0e541cb838912cd3cf62b58e8183363a0279dc13503213ce609a823e9e6f0f1c0508285061d3bfe0308efe93c7070479b44e983a212844f140898182022208ac11509d13cde0fb8d349e6b01ec7584a5b94b609da758c46503a13a5609a8e6e9c7714342fb499584fa0f1428982cb132a3a541be830503160cb42438eb106311b061cd84790aca065c36286c11c9917160ca85a10b8a38ea798c0951e613cce05a8f31832a3cbe3628f2d9bde0332784c56d033a3c2277dcefb019938361e8810f1c1a0faa790cf210272080a795c04f03793ca603081249e4338b479082049e4f03e40c9815c9e4b141429a4f238b72182275cceb902c53c8626583808c7b18f43334f1f83ee38ba78ec0e9040538ce1f38e330a653c6e112860b0ce93c6619883569c9b159c7264f1784de09b41bf45f78382395c2fb82329d17070472b44e989d208920acce8b02b13c5604986c89e27171c0af45f78c1e17da35ec1290a0e1af40af4ea78b6a161274ec47b1d391b0633385510d8129a6027843f1c11299602180a2825b04b41184a618b2e189a52dc451146f19ec30f4a319c660f9a4f1c46f063526562898ea692570d542a348bd8c9e1992420c8bd10823aac530484194ca21044ca8ef513c522f645e8a64877f0efc1f648bd9e2629a44ca88411256024c0ca89e304be02cc76280cd146e166c71f8e57037e39b4093813f14b60f4c45e8a31021a160a789c995108224ac0498255188602a453289951082024c12a8c431d8211ec5308d9306060fb2788cdef1dc13c3e05a80cc9e1b0f141874f0b9d9209e2784c499016a1b22783c4791dc53c16325866107d53b6e0948eda9e0717d42564f01826204cc0154edb849a3b6a77fc10d02493bf609b816e9df7124c2d24ef9826a39b277bc131020605b2773c62d04f118fe24d80b30c7e18ec2d185fd0d0e3b9a77ac56d033a0fac779c49b016619843338e3f09261a34773ce571dce03322bfc12f0a1a15fa778c5590a893bbe2cb86829ddb13ac2b04eeb893e0c4a28cc519047a131e26385609dd3127c0f84ee783c212b2772c56f0baa06da771c0b309361b22770c0b301993b7e0df8e569dbb04a476dc50704653b6623281ce9daf07041194ed580c2033a769c1371d4d3b460ce80611d030fac74081249d9f0284082816a9d9b0cdc29f4ecb81263b12764c5df0c4d3b1e03080d11bde0faa762c0b30382033472b8e3f0b350c5605e83149d8711ec3644ec187323a4a1c2c51d07093a4e0cb809307d23a4c333817f0926033275fc4e9022a0d72748c4991d213af615e830a9d77010c0524eb98b8216d40914eb78b7e172a35ec5350b8f171c35e4eb583ce30da759c12f0a1a08ca72dc15f1cb60332758c29908353abe165837e9c7738ec0af4ead821e0492755c3bd07d90e0e09b83829d5312641894ea785960e0a752ce2709053a4e0cb8e9281130b3c0444e899d1212b274ec5651d3a0fa2743c5070d62126c0e086871c7e183474381f09d4738fc0f84ea187820fb274fc3b907d9152e16584b1827e14741c144ab8962152c2554e9d8cc6199c342868d1d3714d42a884ac9d3309f41874e978cd20faa1e1c3c307d93a5624484db0a7d3a4e1f48e3d02bd3a4605a83129d1f04a40af4e8d82be38f41f34e8b8b7e16ca744ce8507d53a1e0bf82329d0b19a434846c78d8e033a731c49f03e539760af80d11cb7124c2e14e518c8a188a726c3e71c8714d4719c6850cc538c61f48e2b9bde033a714c6850a6938962f785cc9c37174c3304e0d8b0619826f8c19d012e37c41f34e098af21722365c1870ce11b2606684ad0d8f168c34946c58ace1b0e1cc83e68d831a3425646bf8c2a19b2079c0f3099a082235ac42d1c511ace1e88e088aff0e242bf46b18aca3942357c42f1c351a9e2138e248d3f38cc718469985ce397234ac2ed1cb51a3e01a8e628cd7067c715427b84c209ea32fc1e71c99186e1308e428bd700fc2f5437987a60de230cc03d1c190b260cf86b081cb069c07241af833e06ba0f8c25f03e107260d181c88397068c0e541c78346071a162c2650591089e12e8226837b06840de41bb834206ea0f9c25f03e5080613282c4836b067c0da41b1833e06c20dbc19f036d06960d2820084ef098413b432984ce0ca2149c26305250c961338324864f099c193431387ae0c4a2ccc61b0b31038e30d80e28c2b186c30a460b8c36182a2fec61b0bf916ee30d85ba8b47186c2d141878cd6061a2e2c66b0b89168633585a08b7319ac2dc40118c3200422efc6190bbd165e30c85968b1f18642c745798cbe15e22cac65f0b29191e32f86468afb1a3c2be468d8d1e1a3231ec68f0c7917ee34785fa897f1a9c25f464f8d4e193a315c6a70c551a1635a86b28c731ad431c460f8d6a183a301c6b50c0517c635a85f08ba71b042e945838d82160a32ac6c10ca9192e360864a8c771b0431d460d8d821832302c6c10c0919de34286988cb71a1432d46178d0a185a32cc69f0cb118c634f86308b27)) (q (ReplayFast.packedGroup 6 0xdbc25e4afd81d20822578c4311f7129867bb8a6104f52bbe352866e8b5312d42d48e0e95db39c427e4aeb8c9e1612574c10f0336159c74183e69573066c54cc1230b6a220633283ea80070b7c22b86430c8a18c431182c7000609ea357c2e11c411a9e0f08fa08d370f6c1ef808708de0b6205dc0b7017615ba339c3dd07b60a3a300c2eb1c4116a673c84d6834b06942d488e10732239a2d4c38d072623b22bec0bd1dd113361ee83db156e0e2c55c42a9851e0d5a148c56d07d20a0674284ae81a72c541408423160e0a4457e803f04f2189c2d785df01a60aa458b834516260554080821715fd0aa6583821b036a2bfa069c3dd07b6034c06d80d9161e2c14266833085232c54583828108460d1c1a6833916262c5c587852b096a0a4413c86230cee135c10c8afe8523010457f428f84de391a146c21d03690a1e1ed83df08c60b42140c2b515d1071e28e813f047d06964408f451105044e1398057946e113a016cbdf180e044c0d28057043a00b47e981530686300a02bc02d0226301c21781a51f86087402b84b5050a0a1c0228047038e16b47078343176d071e217869b09ae147c2488bf2834b00540238057034a044c603842f096a0a1401681b30baa1904195836d05ae2f3c1b7834317a5044e0238112834b078c5e54057808e015c089c0db17a1015e6038057096a0a04023802d0026044c5e28bcf033e10bc03781c70baa069410c8bca838f102422982670c82173c2b7832906b20a445e641a59c4606dc5ea81d908ca2f1a089cc070afa2f7c217821d0226071c02b840908a612d41428281005a004c13386490b9a0ca41ac82a9034a0a44147828d036a3e2454c84a1062d0696140801308120d64154821d00ae00b45fc8fd7034915f60168bdf085e08747c044e780de0b947cf41c7833e068c5f1846517ad044e01684271f7e044c0cf8bda8227109c22984b504ce071c08985ce838f00b42138fbf0baa2f6c0dcc1e70c31044e01684271f7e015c20484b50502004c133864106520d6415481130ade0a445ee8bf9043a3f440d2c34317f9044e0378bec80af114c25a8281008e00b4009826708c611bc0d281f509ce2f145f18bd701b6109c0f081a300da3efc3008e65038e044c02b85ce822719fc2d4405784ce19042b7832b0652044c05c81b9052238bc307805689cf06940fa8017005a011c7ee846f08c6114c25a8267033e10bc2738aef01b6037c2ea85db15da2bac5ea8bc71bfa173c33b81e70d5e197c73284d709aa1274283856309be19cc3078230834b011c0d284e701c2036c5e444e7885e004c00b802d008e0a047ee84b508c611bc57785db0cee135426b85630bb21a040cf845304ce17542e7864108120cac19483d306b214141548af103ce1a9c273834317d1139e273819f00da197c2b7825f093a044c05c81b9052215f42ab4af197d62ffc03682910add2bbe71181b70aeb07645f541a58026005c016804705023f74237846308a612d45788bc515de2f8c5eb8bd901b6109c0f081a300da06941168601038e15d434085a98d4e0d0c5f0457581b612d413386430b520ff42ba83291c1e044c05c81b9052205247ea46018812114c13385ed1be6191c2bc83fd06520d641488fda834b06943008fbc9fbb3f747ef8213042a2f127efcbc9043a2f627eec411040d3f6e1548bdc9fb33ef46fe85d503653f5e03780db02a60b941b781010b4e001c32082c707f60caa70cc1e70b2a38627e1c1e31f853f562be85a49fa737e47114fd1896a036c0a9836f1c1e0cac32085a6979b0aa45e64fcf8432078c0db4fcd843605447074fcb8a260df27e4c46509213f1e232848c9f8b10940d94fc3842e05446fc81b69f0f11bc16b41bb887e013c0dd4f4d896a03847c38f4c9f8310f4159805105253efe10d8e1702a21a6c2d68e0e9f7b11640f08e649f7714542a04f2b887e3caa7dcc041036d3ede7288e209f6b10c402081b4897b038425e832a9f6700340d24fb186de0caa7d7c14101553eb600b8021014d3eae00e80a69f53005c01080aa9c2f12d470b4fa79f021a727d2c04f00c938d617d8e349f47079c0d94fa188b21a9a7cfc36f058d3e7621e844e9f0714b47c14f9b836a3b2413b4f998c52172272cc61d04f1389622e8e251cb1023e047856e9f2f181c2c24f9587fe10242464f93821e3d042b9c57302453e4620884dc9f1f0104785cf0b03693e362ef81b29f173c2c0d94f879f0e0ca27a6c03304260b22100c45d04013a5e7a68e970c113e262ea85dd0ade16b404781009f0f191c2ee4f858af2177271ac4631c693e0e21581b71c4e039a7c0c5df03693dfe03785dd0b2a02727bec07508ba0b1a7bdc30105113de626182049eef01b404e4f7580f607326fac03d01fe37d40da4f739ede06d27b8c1b71edf135433b85da9edb126c256457b808215ec13944c78996131a29ac5070a693dae01e81ae886f10dc3174f6989c213d2775c0bd1dd53d9e270810f06b93d9635d866907c53d8e518852e9c0f06440768e069ec31384087819b024616c4325835d1ebf0a2c15d4f5d827e14741c04e338ace38ca7adc56707160f9a787c19d1e1d3d6613e83569eaf06741f54edd84aa070476e4f55821e13841ad46118c0e184235ec39b0d791ad62e786b49ea710c413c46bd849a1af27a8c6650cce1a9434684fd0aa6) (ReplayFast.packedGroup 6 0xec35741b9833e06e258fc0371f99180601d860096270f1c7674b0f84aa3b0257ac43115e92c0e0198fc48d8b065c3624b01876a3b4a34ac2610d291a3e130868e8c33067c30c458187b6160257ac04104ed2bce2118b2095d7138c1124ae7826e0e0202cc05903212b5e5758ad715ce0acc6d84ad795ae2fda575caeb15ae2fd2575cae71b492ba66de82af1bad2b9e15a82b11b752b5e60282af17f52b362638208949f0e341f349c785ba0dbc25e83a312b319643214947928e0ba416f8d84928f35ec1718d768d6b330c68b821d1ba9191e250841a874f0e9c1f6462d81663cb41f445f388f6159425645af80f607522d4c55b0a7d16461c483e88b1f04ac05d456f833a3d6a05dc19702bd026e05a80bb0b22026a273c56b1e8112ce01e821d0b51112e2b5819b1e0a3d5221dc21d042a2cd21fcc3dd07b60e5c1c68ab687ef0f641ee83db128e25641c4895a87eb0e2c46e43ef81b63ec21b8c4c309b90b0601e8df903690a8e2f28100851b3d0432586a0844f15ac7a7411f9686055459b40fd81fa2cd410b8b7081fb08441068b36801f115c00740178042005c05140b7843602da069c69b0aba06341ed83df0a8a08fc231820900420b62038c03d1f85019e01e828c809310fc5798049087e019c5ad8af504322d32033c43d087e034c58982b5006a2b9c21d83ef07ea0fdc1fc83cf069a139c1a2833704f22c3c5ab861d01b61904194832b06de0dc4316869b00ce047c08e835d0ca61664025856f00e22d22033c43f087a0cdc5ab8345161e0fd41a684e701b6034c58982b5006a0fbc13c861d0c820cac1b883290c4e163c2d78ae708760f3c07e806700ca0654026804b15d60d72069c1ff087e034c1a48b5a81a7012410e8af4809310f421f843900922c4c0698b5083ff0d2c59340d387ba0f7c15c82a2816f055429585a88093112c01f843d087e2b9c21d83ef07ea0fdc1fc8439079e0b045ad8b1504f2187431386410b5e089c725804915e607fc5a5867316ae036c1958329191204042b7812b021e0d7408f80d3016e2baa113c43d087e2d420ffc03f04f2187432085ff01b232240ff811d044e182419b865116ae0d7419442c1889600fc57a83ef0581112e21f83ef164e2bd41a6804116b60b0678583ef07ea112c7b940d387b20f7c5278345071a2c3a002c33d174e001421f8b01000a2cb42f98b271662010c5d3843f16b60fdc212807b169a2bcc10c8033036a177431280a706021a3c5894005974e17cc2128b2701d219cc596833d07b6034c58b8bb1008638d45cc810702ce2ecc1b78f35170a19cc5d88267033e15740c68b6d047e11740eb82090966173c2e485d50c8e06cc002832a81a717cc3398b2701d2034c5d38425165a0cf44e386b50581034e593833d01a51ad607486730aba06341ed80431c6a041c0b3823f0a8608242598411080612441808acd16fe099c35a4acd87b20f7410c81d7159a222c4c789910a562ba235ac425033e2de45bb845d00821ad2566c21903ae265a160c19f0aba0f6c5818b67008612d4083816716d2150c5ae82190a5638d41608b60938f2c9c074833d031a119479a81d1163e00545a740d381a60d2c58442c184ca0f6c1ef84d714ba294c34b82c10b9d17ce59380e90ce62cb4238833d0aba0f641ee83db15fe2d1c5a080431c6a2cec59881bf166e041c0b38b430a860dbc29589c7159a2b5c47381eb021e066c09185b90be52cc62ae818d047e3c72596c34d164d2ca621a80451ef52c8e1ed83df00fa0b6258fc0d306a22c2258dcbb5176614b45c24ad995b225c219ec33d167d28de51b8e6689a7149c26944d5896a135219ecb1f067a2eaa341c021020d0cf65938b2d067a2c7c598869b16462e9c34182ef05da2e8c1a88b8c8d07116401c842507b20f6c59485dd0bb2165431286811eee2c6c2418141171a147c1e68682969f05bc0834b31965a0cf434d8b1f164600e45d3842505b62cc40a08b4e96630b6c596833d0d362c7c5918039174e10945988b4f9c323dda598c33d163e2cc45964ad995b20e3456f4683807210945d186830d4e0d545d74b31974e0d1c16d84590d362c8c2128b4f09062cc45d14b4f807210943414b3187b20f6c1c98f4913852cb6596833c8d071a0c2ef8fa2965b1a6c5b24b29807210947d14b2383ce07645b54b1f867a1a6c58f81d916c92c7e19e828705ea0b6c01c8ba7084a2c8c3138b1e964700e45d384251f192c8615a861a867b0cf41a38b26963f2e3458dc277162b0ad457d4af5887e2cc2191c56f0646173a19ec33d164d139e21f8b1a87e725041c68aa8867b0d2c5d1833d174e0ce45c68261084600ec17583f309ce2e5c5cc84b51c42187431685cf033e2cea316c43f16a5139e5d3842315ea0bac01d84e70c5a38821f9c33907e62e7257ac33917390fce5ca833d175e0fec5d18b8d05d600ec5d384231c421874320836f064a187c33d86230cee0fcc0458b1509a614ac57a8423056a114258ac3d907ba0dac18383d907b62aec7b088d4801f0dbc13284e70c6618d432285c9001e0caa589c43f169d2c3e21f8b58960b165c1f248ff8ada3a222cbce8509590cf65d3834d165a2c8c172806f160a23fc19e8b21084600ec30086270b2e2c3c04e48ff965a022c0c6816b16520dbc1ed88ff161f055c58f4b05869a2c7c0f18b18897b))) (q (q (ReplayFast.packedGroup 6 0x10cc1eb4fbf827200aa300c3170632157c0c78362870b04fc1c2445d885a18021ebc463083501d61eb83d300ea11741624fb983ca393a7d8c07d0086029a7d1c2fb00fa029a1eac21d1e890b0e1eb83d305850c9625a83d307aa0c924acc3d307aa12d47d0895906493e861e983d11f4139461e983d5096a394413d4fa18a4e0e72728ce5106493e7e03b807d06350b0e03782c29f0f39441e983d501b60c9a32bc0070cad2ffe18080a8917b2ffc45e835c9ee3021c7c34cbf898e081265bc42f1ee113266668cb705ba32fa262c4c9098a15827cdc21d0581145e0ca82550126057a196c51706593c560ca8f149cc702f47314f8d8aa613f2112c4650b5d07e60fc82249e5306647944f898ada3d5a7c2c5691eae199433386a50d1a13d42a984ae94c30bb45304f8188c60b627bdc4450ac139a62268e691d9d3d26226849b1e923da2767c5691d9d1a8e3518530997332e46624f7384da09a4209840509160c121ffc3ff0812122a7a7c1df19f53d265b484ae82e7065412a809302e53d1e1e485469da315a476841af9f0a06ba65cccb3055e32e2693cad315be0e4c4b44b4b884e2d2a24fc4311a4d0c5624f83149e8b00cc1644b2188562c823a9c5170ea50e0e28983828647099c1914e0784d6381a04dc06b01353d0e5538aa1071a24fa774c56b07cd3ad675a8ee89db73ad476d4621873a19643104c5985ba3162704c1d91a79336621880411f35333e60d81dd199d30ce66c81d703c630ca5fece091839165e2b6859717f929e6086810f14f12c162b68b049d6b3d0c0ed8eb49e87308c0f081e919ad2f0e5e181e103ce2f5a706c19b1c19080603a820099b333640ee8c1e9857078c0eb8c2a9777075c5dd4e0999e20b846794af583ba2f5a02ac0551c112bc65788ec915e9349e21484231a4d36e6212842b086236e26a8c4b509ad02ee0cb80ba97cf35445f34f0b97de364415a8d7897872eec0ed8bb88aeb2f0c2ba8be28baf00cc2eb81b49e0b079c7524eff885606d2774cc491a86076467e4edb98ca364c0ee8d529da707042be4ed197fe11341404ecf889a12ba259c42f02a612ca2bdc4310af53a1674284aa9d8f066c47f45c18c9e170209dce73027639ba35fc6c50d7e3b6a17cc56b05f2139a30ac25b09c607dc33a860b0c2a3b06575817d046136ae1d7853e989b0674760469987362172078cc4d01e21a6417782eb1b553b0604a83971d1906f602a81bc8d87158c3614eb98776150a753c2171991032606483e685430a8402e4e9782de0d1c0b44a31873228c26b9cd7304163472747ccf51ac2084c6ca4b9784b62e5a51fca4514820e2c51f407980f201dc0c84e89808a028a743c46903a13a0e0fb81149d03020c0c84e798ac60e541f34e7581f2064c2b184d11c952e5e1e88b97149d0576282839302560572523c3950716291a1f2c4d10ad60f92359c38d02561aca734cb6909f5399e23481ce8ae71384087857309f92f1e23d847d14991d4e1d887528b8f04342718bc68817102c20884a482bb05742e38e689c9704342718e169b4b181c6d2413b82760742723c56701f20e645f44d898ac63622354c56909a211e435484f69b13065c6c4432d865a0b2c1be4e3d8086041a712c3c702e1388e23480e49b13094c6c44be983260f9c33286630b6a16fc5f481229b130e6426883e587ca0f9a323c45f09190dd6251864686270dd41894b599b122d646bf4755803600940554753865a2b9a379c6f30dee106a2a4c7590eb6106a27fc7530eaa106a27dc4ff0a9213ea1f1c567072a0f8a1f2c6650cc61a9434284f90a9e39a205dc0bb07c9388604c8f4e8c1f066c0868e0c8b97183c2e54a31946214d25fcc09917f1386e06d82c09c330f2c2a24383876e0e0a70bc57309f1058604c80f908fe0e6c0b085c70a6d384e2b583ea9c1b3a0c1f24d519aa20ad46a34df99cea0f9a05dce3d0175375e5df8c63056a313a6dec0f706ad2ba65748db49b7704347404589821a2baa2b8c5890ae136960fa8aea9a27065c644c2491d1d30162b58c04980f04340acc0f902b11a8e34286a2980b066c74b4bff8ada0faa5fec56d07c505660c9815902452fee5ef8d03056a34625fcc0f902c12fd60208e208013002408d4bed9d4e048a064cdef019105ce0958f131e49058e70982c682c305840b9816297d305f40ae4be19a4e2f8c15a8d0897bb3a7c1b54aed8ad62bb254fc47b08fa2a7a5ecc3b30a7d2f4e09f824096d72dac6898d0905ba348a2f1c4e30bc62cc25e7c4d11e812f2e0cd8bca979b04347684bcb89c604342b583eb0cca2f1e2da86070d4a2bac091821509f12ed62b184d109f12ece271810d0d9518a62b585ed83360faa2c6c58d0bd90a562f3862905292ec64cb847913192d9600481068d532d943544b99878a0f240544b978a1a386a5c2c44b131d2dc60c98eb881db03b41984aed95da0faa5b6c4e309f92dae5b58d0505c634025b5c2df05d23442031c03500c6186e722861a85f339c41f542d585f20b525b4c6a50d152d9634684a896b7310416f8c3e96b30b846244b5780f6029a13bc05704ed2d4e080800d01392d461328e24969f066c7064b4d83323b1a269c42709a52d2e10d8e1696930e2c7a14b438aca3d1a598c1991dfd2cb61258e86949f065c527462d833a18b22c7c38d0b1d2c8601c8fa28d5f) (ReplayFast.packedGroup 6 0x2eec38340c59f961c342b58a4f0cca1a94273402581261bca00fc0570156105c014801f080a0094209840d00360f241dd83c5075e1bbc38787090e1a15ac379824f1c41015e1ac80ab004a006c02b83c9018a05c4053826904d60aec5ee40c58156015c1e48359069a150c2ae855b0356059400f802504d609b40048317018906ae055805707920d3401284130a86156c2a384051e2e09a4135826d1bca0c7c7e2848c82bb15a47a44057821e138405580290036041c113837300ae064c0ae873280af1384087801b0052041c1b9802508260744202851f082e09a4206826f024616c42d985b90c9616fc30186ab1eaa3d9c24883571f96133c7c984fb0ad2015c0d5872309fe1d441c883bf0e9506ae134826d044206b40d5821f191e324416e82af04f20dbc310422184d209b4110822318f631e412789c6843f09a413581ad0356075c10f8cb904d209b47ce86790cfa190431284bd04f232c202bc43d04d232d464082af0846010402b82788923105c2028413081a0e1c1dd83c509fe1ccc3de824f17f10dce134826f0ad6066c70b8123099e16d41ab8665070e3ba2113c0f902ba1ccc07c87270e461b3c77a873682bb0da43988723004a104c0e884050036028c3678061178615d474f848c815702ac3af840501561e343eb871f082e13740148025082609a413781d10f36081c1b98357070e0574113849101f21cf41de87cd0ad63ba42e38664892331cc6458213192d089e012841303a21ddc7f9826d04de07043d583850f920f4c7f5873d1fb603e45b881d9044d0dce012841303a21ddc00d878d0052041c78b87c9068e0dcc0e08feb0f550dce136826f06e614dc361836f09211b0e6aa82131a7114de6a582131a6d124669d82131ab10dce136826f19be336c1a3836f19c1089e12f826d04de31ec6388c7f06e607b45f6415d8336064c3e683bd0e7902ae3a48417080a1374014841304d2103400d826f0efa041c1ab80ab0e861bdc2a487231b12064c07c84ff02ba0e943a840ab84d2105c20284dd04de006c014877d020e0d5c3a4871b01560ee411387cb1082391c39d422784d2105c20284dd04de006c014877d020e0d5c3a480ab07720eb4248872b0f06089c3c244918ac609a420b840509ba09bc00d80290efa041c1ab83870e921344361849108e214dc35b86a5176a153c7198ff489231df4012801b0e92104c0e880a31d6902ae012841303a2101400d849101563ad2361c405082e1374134826b06d20ee43618ae90f591c6e1348417080a1374137801b00521df40838357004a007c38d87030dde362438783b90d861c223bec77d1faa0f1c7b94a61833639e23bec4050e92009420981d10282105c26e802904d2103474b813504121df475a87430a9237842688d811a8a368c01d8a608efb1014209826904da3f742484749882e00a4012841303a21d243a1824b04aa1df47fb872a8e93009420981d1082e00a41298251048e1c8c3a48ff7826a081c11c4ff589c61e522f1c44d0bc51da612f87688edf02cc3b746c385b61014209826904da12443614ff3821a1e6a789c0b5169d38ce7898e3303361bba7f8c25f0edd362e1708d8a995f00e46574d6f812a18b261ecd6f187a0b846b64fef84be1d8a7f6c18d0ac13ede020843105ba3edc25e46af800e18743574feb826a08e27f4cfd31f113f9e008863705893b960cf803900de3b9236cc76301661b6230dc61b00c93f961b78f7c837b11040de4fe3875e3f2a7f0c0b31fbf06740664fdd878e0c1a796c19d1e4b3cb41f34755833a2c12361c7551b85089e0cb86c30cc61a141cc856704d209b4113808b061211c47924fdb84a6093c3af4f27878a0c1278bc3b11e2d3ade64c8ca2977b043412e8eb71e4d1b7e36f8bbb84d209ac56b4bb9977a2eec5dc4fcb84da09bc7e54fd7893223fa7eac0250036029a7e9c66709263c3a7e7c1e91e1d3f0624986671f11382e0c4816c9aaf355c6ce8d3f03b633e26abcd571c16348a6abc1d703ca355a78bc1371e2d3e4623c8b049f1710cc2464cef995a33f410e8da2990f321c10c8ca2990f33bc643820f18e933be106821b19dd36e60948397049202647464d078732065c726446188be11842b04ced886233b2242c4011f210ece1d98484893f36e424f8d09083e341a676c0411f1509de641820d19d90516211843f04ed035e0a280d702013ece1158fb303913e3e2188f8e85470364151463d8c7a3e22709c3cb061d38160ce8e12946f0ad451b8af283773f0470281ba9ad3021c23781d0995f12d465b4c998426086410e8c989947328c10882171ad1328e657820b19453e5e0868f970b113bb60ca80951dc50cbe1a7816c82ef0f74776413982720cbc1bf40d1885e3f3a065c0cb02ee03427e8c25d021a16627d8c5150a893a161288e9c9c733a141f446a1848e1a821dbc13707060edc71c816d02de0bec7d84e81839a01fc7404281893615b41408f889d970654765470b9fa2319a384c70b0e1200aa4a3c9471b253f466da82ed1bb13f3623182d6801300240c84fc5860e3e041874fbf85da346a7d3c459090501560d080549d8310bc7d38d508fc31f843f181f70fbd1a860fb84e30a0e3b043508bb49d8318143068ec09e270e640cb8e329df702cc77d4e8d832e3a3209ec13d1f7d14ce78985329f870b2c18243d784da)) (q (ReplayFast.packedGroup 6 0x144c5ec45b18aca11e47b6443d816610f22bac3971add15c624d88fe837b043408781bc80b716fc28b405980b601620b9c39302e5152604a85c48a6f04d40b644ff9c6a0b5c235854489f734d467281db1acd124667f821519c9110e1918e588883030c015443d833a38c220dc07d008a0bdc05342939f320a4a16acf5d05aa0e120d7c19f035d10661ca8f90852b066403086c71d9d06f614a81bc827b110c7bd401b803604f220bc01b1e010dd600d8374882b006c4ca40ad803602b208bc01b022d00ae00d802a881f006c20d4407889a3da21f8c4a90aa613d2196c52707e10abe1e38e988303065c0c042218aca3c1a0fcc5131b55044608881f881a300e406841a9875a0cb20d3c1971bf106062b38a3082c309440b0402783462d4200cc407004e00640c082af0352069c1db840f04421e5c4f18786881f103c00c8181076e101c01382af0352069c11081c11a6a104c3c981f70f01104e0978e3a881f0abc373849b081e15a4374440f880e00640c083b70dc614341e980270dd21b6c30a86d4880f06a40d381811ce61e943a386dd055e1e3c3d3870501561e7477a83690f4108ee16d817102de37a449580f0804f00640d481a7030239cc15780270dba1e94059849b0e8e1e9c38285690332088c3cf8ea11dea1e82111c09708fa1b22013c01903020edc013824304430abc12f8419080e105420786d10eae1d3c2a486f30e8a02cc24d83d3082d009e00c8181076e0abc12f86d50f0e1e04059849b07a604bc28688410e02104c3bc40238ada088200cc43d0352069c0c08e7300461cbc15780190e52009c0d481a71a6a08ec66b402783821c8200cc0270032041a011c4410352069c0c08e73055e008c00c86d10dba028c1114441855e097c20c81a9080e008c20a840f003202cc0ca843d088204a405184910e8a1d042a486f303ee2dbc7cb449184460aba220c43d0352069c0c08e73004e008c00c80a30e8e024c61d8c1d020e1dec1088c10844707041114379871a0de221ec1a9034e0604739844086e7144c2a2423b84223232116c49b0ada3c0c72b42238352069c1248d351862024c36d81f70da9060615781a9080e10540d3849103021e5c1118feb0f1e122c3a2847b049607046a14223892206043968407004610540d380190916028c3a282551d69060624882af04be13fc24d856506e61b5442087010166138c0cc843d04461dec283823b0302155c33a85fb0c16395c116858884770abc24d80b30332088c3bd85f70e81088e157825f0352069c111823b047213ec3c0443d892210f439482550e8110f60d481a708790dce203841909ba06a401381a700320dcc6438107087b3fac21e43738922101c20c84dd09fe06a420a81a706e63fac29b86a109a2122c3a3847b1b4514de15781a9034e1e9c0fb8d3503821d621b9c1a9004e0064083837309a2326439c871901f231da27fc7870dce0abc05981a9034e1c4c3e781990d421e941118feb04721f1439a812707a60e4c1298bbc89231bb43cc87d30e3a06643ea82af016613fc3d484910eb913fe2b482af0936097c0d481a7044608ec11c87c709f7140409383d31765124638e87d5055e070472b85f90c0e16240fb878a888311042488747049e1cba248c243048a1c82220c7410ef60924394443d887a1d043bd824b0f1510f621e824704a21d1a21ec75d04861ea220bc50d025e104e0cc8569176510367048c428723367c67c82131ac50c4e2898542855f1cfc3b2877107220abc3b381a9034e1d840fb86a119ca34d43ba831303b21db461d802300320edc05144058aca11ec2984391855e1d9c3b082430e7d0c4e15787670ee21bec3b281f71e3e18442c442af8352069c7f587250832101c3b08e7304721dd40c5818d04a60abc18984dd06e706a46518cfe862700645b242af8ec213443b84223827e088a137c56b16d909b611e823908da0392135c1351fd608fc265820684d3059c03e8eba848310fc212845080ab110402a42279886363c0a98ca6844706a40d3851d048103260cb8397012a0322110c19d1dc5087e2ad854283eb00d430d41ab8ab2150a0aecc3f05ba3102062c57100c902ae2b485e280af30ac667401f833a381404b8f10803702ac00d801f0f9600961dd83ec803f006c3b986eb0fa23bd43ad401b84d609bc00d8025003e02ac7f1826d00ae18042b583d104d209ac06286df15ae19840ce87070f6e1ecc3b487910f5e18ec08684e3093202d42c183130ba503163148e050d99015e1b3801b80361f04012801f0e9a1dac77a86e0804b006c1b2836917761ec200fc01b01561efc3878795021a3f8c3e186e50332007c2d88b3106ce1ed200fc6e50ede0f4c7f886050b06007c575812f03ea3a543d1401b8156015c00d80c50e1e1bbc366815d082e1014209840d004905763668fe30e1a1bbc01486670926065c77086fe818b006c0d540298ad6293a00fc7331fe21b94095876f0b05006e0878057003e02ac7f1802900363fbc083872b0f0603143c2856b0db21aca062c0ab04d209bc1dd835706d2133c3bf876302ba1e2202bc01f0e0602ac1e4805707861e1202bc10f04d209bc2b5819b05f22a642678dbc803f015c00f870f0dfe1b3437b8ef50e2d007e00f83c30155007e02b80ab003e00a4134801b04de041c3778357099e031438781ab86d2) (q (ReplayFast.packedGroup 6 0x17a604989288bcb09f415d455d8aba21022ebc44b107915de6118f8f189d05de0bb84ed081d15861cc8920854f04f4153446b88d605aa08dc0210235157645d8a550896297a299c23d1bd914665f78d910566360a284c36105750b660c5816c85ab0d9c78c407b80f611bc0e982d505b1139e06d8f9a898f08747c7443b8876365225ec0450602029a1b8ccd719f233cc6728cf706e237dc25e44c5806202da152c361054912de10e8c4a89430874760449f80f2029a248c12b0a0a14ca01bc5dd006e16b42ca8b5288c314b42958dd880cf10bc033432d9c4e0cb2228c4b51edd058e22b8162887708746534431847a081a1fbc46b05b10fbe25a83ee87e7345c0a98c2287bf021416b43dd9d6e124463b43db88622fd21ecc18b1c8237a4250831c879f10b473f437185ba3f9219ec5150a850c9e041814c85a704d40b44059953e2a7423f8aae800b001402c413d800a04f2154c005197d0a8e0028460801300140044279800a3a0213ac005159901e6002807884e70014262423d800a131a112c0051c0d06460028f3a831b001428c416b800a15820a6c005032103b600284c501d900fe79f82d2800b2bec0028ba3068600fc5d38b8d004e2cfa01fc00517460d1c01f8b2681fb00cc07e8f52807f00fc5d7821d167d03f672280fc823f079c176857a81fb00cc7d240d38bd209e2024c02103a900fe00283451745009e15a8f8e800b0014154400b87e62a8a002c23d164e2d540d08ba702d609f4156800505b60e1c1ee83db004e10cc0058b39023e108c13986230cb600fc07e828f09860dc428f80d307ee0e8a01fc16b04fa0ab41128673007d002e0028b55034208f4013843308e20e1c0c6816d164e2e9c15684250016109402484cf02d60b6c1c383dd07b609cc7c7861d0c46187c07e82170c82196c33d828f09860dc45bf84510a3e034c06d8b7906de0e8c1ce8327029a0be2005c16b04fa0ab41ec83df16ee055410b88f71246249c49482c103c63c2400585d715ed009e1c3818d02da2c9c5d3804902d609f415684cf0aba151424f8485004e09d45bb8b8f042e0794296899684eb15741c38545031a05b4024816b055a0b6c1ec83dd07b609cc2bd8f8f0c4e187c07e82170bbe19ec1478b7f1706113c590847b160e069459180f916f20dbc4b340278aba0e1c2a2816b05b60f641ee83cf07b60f7c5728b39166e047c5a2826104e614b4013861d12da257c4ab896712e625c42e7856d09ce138424c850915dd08f61a68004807f05ac16d838716722cd408f842304e600fc151422582d609f415682db070e2c6459c8b41023e036c01f81010bca09d20ffc039196d03660198ec0804f115c22c8b3b0d362cca002cba70bee2cfc00280f7007a009c0ff816b05b60e1c1ab86730c020cf40da8b91171e2dcc2ed8527096e15da013cb3f000a03dc5d380d90bee01240b582db070e0c0417d83570ce6180419e8b91170e009c5bb4005974e17dc06c8b3f16fa05ac16d843b0602001410c833d1719009e2ae818d16e608f425b822516be075c1158026800b2e9c0b582db17220cf458a820b000a2dd221dc3870c0605ac16d8baf175608640f281b10bb6176433b868109ae0fec727433d97ea3b247da40d983fe0362154c3d907ba0daa06ccba70bee0e1c30882a917222c2419e815301ee08741ab82c10ce60362154c611174e17dc0b582db070e0f741ed8bf50c4e177c7da861b162e0cf407b82a90875186e10c821d067a2c1a308c387168e2ce457f833d01ee17ac1ab86731669182e40688050716201a301c52b163517fe7da84311d922fd22e5c4990ada3a4471b84ac8a7f013406244cd816a126476143f796760dbc5a042878b963b5a0b5c3d9050e05ac4db83f7091e39245628a4904a22e0a0b5c16b050e0f641ed83f71cc105ae0b580f7050e0f6c2b683f7099a08fc1fa43f782d60e1c2ae834d0a850fd61fa88d4847f043c55c416b850e0e1c2ae818d047e05ac2ff86030c22182c4a6849907ee14fc2388ec710fd0fde14383f7099e253c43f861583360be2305c23f0c162c9a308cb27070e063411f816b050e0f644a5860b82a62c32301c28707b20f6c1698ac515760e4c4a542d38c2225441c58948847f2c9c1c3823f05a6180c30583370ce610ea308c38d07322b02305c28707b20f6c302c38f1499180e2ae8ecc85a7180c1ed83df05a62e52301c23f173a0a1c1ed836f157a26d43018ac108f62eaa301c3870aba151211fc3870aba123c11f85428c0310ec5978b1904262c7221dc43b16ea08445a343f98822100c246423f87b60f7c1698287070e15741ee818d086612340b6841108ca3ea411f8331164e0fe45bc8b6102aa180a1fcc6010aba063411f828707f20dbc1c68b670c0724dc47e81c1121d18062ae818d047e0a1c1ed8949136a2a04505815503822d722ffc28707b20f6c1ef8ab3156a0e344a243f9850e0f641ed8abb12960dbc0aa8b7e850f0a1c5ca82dd171a07fe57d834903fe2e9c19a8031175e2e7421080b716f90a1e14383f881b303645b9401380263eaa2fbc421084a2d1a1fcc3db07be0b4c5d582ef16190fde1fc83f680af015c6958c2d03b233422f1c5671eca397a1c2c4b7084e14a422c84d70d2e37f42ff8fb2827f04fc28e81c7047a35a47168384871f291c524838f14ad16e60498f2e8b67) (ReplayFast.packedGroup 6 0xd9c19c834b01ee11c4137814d01521d941c882ad081a015c12287611bc21d741b886cd0e9e06ec3b48571121d09161228243126d10364be89b713720ea624d81bb11fd05360a6811b1f9909be2328ed91cf61cf409d420586d2142411b84710193122c0dd8367019106ee0cd874881932104245856b0eea0fac13787930f1e03241d48665180a3f5c2b8864f03763afc4ed40ef840e08140778e6c875320fc4f0801f132507760ee879708190c4e1d483128d9f024c4c643df812e1fea0a6c3df029a3f32284c78106961b3c3c08043014e01dc0b28013093e142400447818d9e3eb41fc848f1cee1e0425e8133079205b23c0c3c905a9102620484ee8d9f123c1db83690d9d1b6636c86d08ecb1d943c087048d9f123c1fc86cf1bda1e640d5816f05460f7c24684350d561bbc4eb898d1492292c77a88348c1f222c4c8860f13111e661e4848e8d9f1b3c247479783c6075c61b41dd984633740ee8cf48f2b0e244734793917615c445147919a2e37546308caf1b911e3e4e98571145d1e366548cf9043a367a052c2d901491e2e060837506350a36270810f051a0d723c4c4211a311e1e6648c7d1d8233023c2c0ad1d711dee6ea8dc91ae237446018f4d1a2d089e3bd82268bff35ec2ff8cf8863b030418e4783994a08746c040c98f06210424587851e7a060c064478590f6249c6dd891a8f0720f46dd882e8f0308641058c3c859f00ac06082ce8eff1094038477d9966331415a8bd08def0664771426f9082122c2b583eb0cca1bdc352826f145d1dee0aa815718290f661ec816c8e371c6c10b820b19391de62a88b048baf20e42eb87de8e8f1d1c57047779af60b846c247758916292c2b889d6895b15a4256448b9082277c4938a5f1492122c41e44f98ad613e23b9c6e3075e06aa3b8c18b02d113f622684ab16d213f233ec1570a5619f23aec75d1b2d08361068c7c8ecb2ff46f0876105c21d941098d5e8ea31d441ab476f996633b463e4671893619c23b6c52b1d81110630885670ada2b8a060c0c108811dae11b8afd0ddd1da61c688d5156e3d8455f4245848a055c5428a8313e6008c424476782a2320a14fc29f09d91d966c58c4a8ddf1bbc747426184c2099c6d64763815a150a3b0ccf11aba084c6c044cb89963ce23afc15118d11d766c38d651afa3edc67d475b85ca0bac6bb446d871e298a1bfc13706fd0e4623683908eb3097c77d4757812a032a154c20508160aa23a8ce2d07b91c4e01d8c228ddf1c4c6b9446d8dde34941058d7482ef15642af817687bf118c1ef443b827a103a11bc43b0dda347410d8c7c809311b411b804904e9113e027843f089d1d3e42e8093129516e60ce85b889eb15ac27a432788fe135a03fc07f064d1b1e0ed8c928cfb30a45788c548bdb0d140b842a180c2067471585ec82331b1c33e40c38232030c150414d810205323a6cfd307d500160818165000a00aa3a5c1950fdd1d260ce81970fb10f8e23f850707c51d1e1c98ad48e8b0d142a0444f9c02113a3a1c4d909b6103a3a0c2b519d90cb6215832d03651cfe29e848e8e7b03ac103473b860602a239cc07d07ed1cde43e8b2d10f11cd607582088e6711ec2b281728e630e4c434472d84a21cb42f9472f88f612aa396c55108091cae128847b080a394c25547298126163a393c375062d1c9660d815118e11c8e1088d5c88071044201471b9ac20844653471784963932376c2191d4d10ee21d8cf48d571bb438d87168d371aac34d81e703d233d2390c42f1bbd083e1078219041635b2107cd0b041e339a1eecc8707b91c7e3838cfa8e3b1c74628815518251c760ab815119691c6e1758c58831306240b440eb81de03ac0a6471988ce0b5a235cd031f7e308a233c46708d51c5e62782e51b4d15ee6da857b1a391c4e107821919d11c3e6c78c6102a2330a245c5691dd9100e201848a8e1b0dd418e470988660a8c24647078e0e085c1058c9e8e0f35941088caa8e0b1c143838d0505ca307a383c2dd05c23092382cc211a020bac688460387c2180a1c2c20f07091c0e5e38bb0880f15a420346118ad21842380c4c3040d1bfe1328fe68df7099477246f78ad23d42379c25d1f2d1bbe10c820f19d51bb66e08c6105c236ba30fc8b911d6231430f88ec8dd7247c375894089ef158c26884f687c70e541f146eb926a250c350892e87c7159c72183e28dd3159c7b1417782ee05aa0c0c24d03011b9e44889af133226ac5e5898a8dcb26444208b8511151b8e289816a8dc3156c2a246df85662f7a36ec35906d5006e00d837e83b307645f246db984a077467046d983c6075c61c46d59e162fec0eb8be68da334fc62281d919f11b3e1e4817089db13b422346c38d86079436181db1a8119f65f1867d17d519ce33981db03ca34f2366c04102891b1e3638bd703be2f6a363c1db03ca2f92361cf4f19c51aae6328d1b03c6364a34dcc2303ca310a33ec1d717e519e66a981d71b2519ce66e81df19e9147628e8f5c8c97351c68181db1b65015613180548c4b18945ad4627839a046c13c42a5800a0a940a6462585ce379a30fc6a11181186e0cc88068c03180452f40838106075228ece2d0a3913f62b484fc8c2315ac2b18ade8c072b641cc838b12c5180647480f912d1147628e8bd2890b10cc242848a8237007408d42cf859e0c6a2fbc19b07c9))))) (q (q (q (ReplayFast.packedGroup 6 0x10e21580428323065c27f418f84960f8a0b4cb13018105960bf8c4c82c709742b184e30aad01fe03f81d081030b5c04082d0828b15a42b28ab0822f346436f8d0c820b0d0c1f640c383ba022c2478471153a02a442a83c31536008c4ff407b88be1292031c033007a2f4201ac04f006a10a457982b5087e18740a2806303ea28dc2f084a70332392c795404385ce01bc590816308ae0b9c0f380df07260dea00dcbbf0322318a004c1710aed00160028043002e041a002c34d067200640218009013e001400d807b1e8e121c244801d014f0dac08b856080f7006c00c8009013e010c00283471dee0d3419c807b1f46100c1bf801d06962b5c1a6834706720dac1ac82070dde28fc3bd407b8032002404f8043000a0d2c15d800906960d1c182801b0032027c0828043000a0d3419c836b0186045c03d8363047208142ac84eb0ed60e143918ae7147e192c08c82b102d1006e1a383ec8013002400d83c3091d006e00484710086029c2858347093e063c5ab8165069a0d2c045801b1df2087c7cf82a507f21dac56b8a43106628f47848a408037123c004c34d1e8e010c053807d068e006419c801300362d5c0048365040a1b42285c3670013004c0b2849f031e0022276c6031a4d1326121841287ff0e6439843f58c1e26ba18cc3f5072a1e52096c50b03fa04b20b4cd831a92075c68640838b5e020c0b44239826a081411c4317862e0ffc18c44a18e4a3342231c2270e190bd623182f480ab21044c88055131d046e08d807e891b00c4250416782ce0fb217ac43505ea123204ec06d1be6164c3408fbd013a09347d34455842e0b0216fc4c905be32d41718cb08503157c10f87090dc1037e01c8f7f09d9017e7bb8eef1f4d01564c9888b12ea126c12f810f09c20d640cd856b07c20f4431486e5117a19843338e3f0ba6124c34688110976126c12f819b1eda02cc1408e57019e3f7c0f98455169e107c036805f01be0152391c8411116264c4c58975052a2042390c96f12e63a144b547179c5a3d74790470d90ee241438b870d120108be1178e568e3f043c794471786d223ec48288f50fee240c14ac0b309360a52387cfdf0926199c702470d90ee23e45e588f68e0f118c7c546e3843239a236dc45903910a1e12d80b3050d16266f780ca89db00e40d9435f96623c8c2c4424586be13b2016cc09005a2f020eccbb9048a078c0ec436186c20daa36cc3cb0a8d1b461c286ef071d1a0e2b586828d9b0d1c1a5830e8d430d1c1a5830c841f083c4c642799bd639ac13c44b7982212dc60e46838ada273a33ec55315d918963c18cf089df13bc18541918566315a0c4c18904f206240c8460f931626c44cc86a1134918162ad854086f710ac7828b20810b02141bd8fec8bff126c5cb437b86f60b5a2bbc1dd044e08dc47b456182ee0d8a205c4c301dd03ae075840a8abb15643a28ef08907109c2418e1d1c21112e3918cf083ab157422581d48abb29342b08a4888171cf4205843084ef1c1c13b871e8a3718945ac437d884a108420f8d2883ab24b41cb8a6283a73d740e981d50a360df2297c1b51dfe1c82167c907059d083638d8ce9041a33d2284c64f1ebe3d9a27fc1930e9513be6b48eda899b06643ac44a398ca331c0a88d92870b363c6ea8dd31ae20e146a742df85d20b7c65e420f937626dc4498bcb1335028e1b38019003a121429c84d90146121c3a1813d057503d6107876081473e5427787088057006401580f50145127e021849e826304c40b6446d8a0e1c5a1c7c38f08d912461cc839710c5122e40387ff072a2032234c5630a5d0e3e302838f07122972225c3950736249a040c0810e1903d620b80f488831594266438583be0e1214fc4a3053d10361f0844087ff11a473d4293832a396a131c26305250dc61c98490866301f427f431d892a125c2e742cf939a270c1c9890080933a1c024429b85360b3a16ec33112d625cc1c5896485370a6c18e42ab8db21b6c368424595ea2f6a00ec36900ae09f416e8057003200742448245068e04cc10f81ab14ca1b8c2a180ad1f8a0a6415d429d8126249a122c05705ba00641228043013e00142f2424580320b7400e805709120f2c0d5821f0a8602240568447053a041200ec2dd003a04cc53282dd003a04cc02b82ab1d620d1c07b82db055a11c412285ff03ba265c47b8399132109161ff824504aa0dc21ffc99711ee19f430742ab85ba100c6f686ee82670054341401d85ba007402b809f0086006400282ba811304cc74b401d803a0b7402b8019068e0c1c0438088803b0b7402b8019003a02261a38105060e179414d8efd1f0100761ff8057003a04cc1b3808905561792082c105020600aa198c74707320e3456d42dd80ae09f4225805705ba150c28783671eb20c8419887510819112e16e805706ce3d643a8832108060cc420642dd80ae0c0c2388333078e0ab411b82dd0489103642084710aba175c2b48245032a089c0458ee31146277c22589da844f089c387433182da04c409b833087533bd4451437193ca299c4218ef514c50b76606857705ba33d47c78d7885bb05443b782550f0d0916493892907522422102c0e91bda132c101413b83c630cc0eb82dd18690326232813b1db10126024816a80af11c4284805706d2032202bc20507f214241a3848f067a2bf410f877306d2) (ReplayFast.packedGroup 6 0x2c842ea85dd0b5a34cc35a8c031986383c02780db011d0f4e17783d1982a319c0bb8c22806f079c01b43a1869237646e98335069637340bb8cc6873f1cfc02b437599fa05dc6cc42d7994e14a416b43419b26149c6c742338252061c309823281bf10ac0f380de86371b7419442698bfa09a217dc44d13510b666e985291ba90aa64a7887f0ffe0aa44a6890f052a0da449e42a992961c344a687ff1dea243a153c5f304a2394c5a142a38e5e1c3213ac5891c090826002835680eb01d440941fb9036204c03a881683eb363c6ca8d8d19ea05de01e8176839b182c1ff886b071a21c20bbc0670bba16b42ea8641043a3b046fd83931c1d05ae24584910d3221c2053ce6704ea00840e6407b8792130c7d88ef7041101e63be8bfb042e3c2a015c53d00f214e4015816b0866191c1808337014614e4015816b0866191c04f80a100320f0c03d84d906e901ee0b582a300f604f4053402b805614f403cc34d02e100ae1a6802b086614f470582d903f638d429c80131f8e3be42af8079097a028c18d82a715ae05dc154820c82ef0f0c076c72313aa29044198ef5148500ae29e8e0b05b207ec260855f003210cc29c848703ea027c050817701da14dc39a805d005507ee26080190a7a0e0c2c083d7088a0d040b882fb07b1000e00181fa870b000c1c241638006058a1cec00309990a1e0018286867f000c365433b80061bca192c0031c050bd60018fd085d7000c33742e580061612171c0030b49061e001818685c3000c2c142df80061662161c0030aad09a600186748373000c2e9407d96d60b7c10b894680eb15ac3ed819b110215ac0cd85c71021000e03e8af900062e9403a8b2503723e1c34741f58866121c21d41b9866e2e6a0bdc0970e1901f60018349171501d61a6800380fa01d45d48bad00062e2c0bd8b9b064a190434b8351164a2d2c5bd417b80fa000c19d8b8a800701f45d68075175206e45858b3d05d601041e983251ca2000c16d81f5172609a4592407d975a01d45d48ba100fa2e2c1748fa10cb6188c1ed407d974201d45d48bad00fa2c941e98b3d058607d40bd42c392b205ea03ec1b9161601145d0807517522eb429383d307a20cfc5cd8959064a0b6c17186431726196403e8faf074106e65d6807517520b0c5d082e1167900de0a981b9043a00da170c2e10cba177c0688b7a85872eb403a8ba905d60b945c582c305de2562172c03b05da3942170c2ef1f4106160f38b0282f70cd45cd4075830a0b8403a8bad16162e4c5c5842d02f506161708075175a2c2c5c9818505870d0c5d0418587a60f44172818505850b8603a8bad16160b8417a8b8a85c32e941708ba1073a188c3478af8873b191419282eb86662e6a170c2e10a562dea170c3d307a211741758620830b18cc322865b064a0e7c5cd8153067e2c920bdc2e10d5e0b0a03acf35011611c41e983d107c606141fd851f02f602a439d82db16c62e845c980750cae0e721fdc48f05b62d8c5c98075000e18741edc3db167906160458471030a05ec2478301171506165ff8b8a82f715541e9817b030a15341e883c307062b4c364886887c738d417d848f1cee02a20fdc1fb0a063c6a1c8c7031326292c23f8a6686e306541b8412580c2066433286670b6a124c092818303b10d7e2b286bc867b11ec58241b388563a940d9432f9de2111c0564327859214ba18bc24f050303e4653425d984e1d9c67d420f935a024c49f41d983323b5207ac0ef1ce5030e768844d0cf900a61078029108a29dc53a88bf145606642b480c314e60f0c49880f906d20d945358a71089a15ca061cef513d100a6107802911b21f9c45b80c3076e22a446a83c91dee0a042188e950992230a061c029116e1f9c107887f0152024c1278c428053083c01480c3015221044a7824f10c2024c62140c390822b1c430820f076e284455f83c91dee0a042188e9509922a1a014c1d9021a097410780c310be292c07a8ac307a215ac2e3866507ce0e1c014894d076e3bdc1408a0f157a10c40598e950b0a04bc54240299496024c1278029180e2af409381290e2e39bc54240f58186292c42f820f07860c5c12780f9194e0da41dd8a9d069a0cf41af81f71509030e0ec80c301e90c5e0ec894d018624820ecc19b0332064c42e83c30ffd03d61078835015628ec1b48a491dea275a061c4e3021a0c5c1078569078602a41b480c3121e1ffc14a893c81870eec14083690786093c07c8e17194e133c099834b067214cc2a38313072206ac758871901ea1d7406182b503b10c5e2b4820f179621745068317076e0f2455d82811dee10c474a84c915050c5e42e80b3093602a44a5874f049e3c547708c1d0b36076c751420f9372266c44989bb102a02ac4d48369041d0b4620b832e8557086c176852905a105766b4831682771c14155813b064e05721c2c25f0ce10dee2118a5a82af0dec6568c1902ae33321bfc3451f610dee1bd815502a231aa1bdcc4902a636721b1c36302aa054c62343638ebe366a1acc15502a231b2168c2d107f6120a193c75b0eed0b5e2958ccc85a3109c26b8e7d0d2906263b8818885770f147d842b18cf2346a152ccc70d8e31f2018c06318fa00c45ef4239931a094c4de4205824e39b20f9c49b03e502b620780ad054615120fac21d084e12d46fd86490c82177c34b83270c31)) (q (ReplayFast.packedGroup 6 0xd0c0a8407f88ca01fa0d5c17718bd06860b88462830b09f4051417d8daa0c040ee417b84a60a020b2c1910376186a0afc27d028d016e1cc805a82b70f1c735412393623bd45044113868a36ba06cc113016d033e00c876280eb0824183401d81b201d400e89b9113a033c4e0881906d226b4030871f0b6e124c3ab40d99326272403a801d13720e5c06789c1113a043c07c8e0c80eb273c38680751d56272203ac9a100ea27442b5889d033600744dc80cf1382043c1db89c50712383409180d9042a264a03ac56b113a033c4e0801d1372298433286a5179e264a00ec01d13a23a7c4e489cf0ad6033c4e0889d1326134403a828d135a00b614585e4803b056c4e283c5139e227474f89c9019e270400c801d005a26b200ec27d0ad614243328a4f0e1a057c015801c82bf3bdc13e8f0d0a8a3cdc3708305013e0a6c1fb415b9d3e27244e7856b019e270444e83b70e1a264c07c823e822b14dc0028e6a81bb0e6c2a440cf913a0d9c40c836513921a0c0cd89ad00c23d5c3338493019e02cc4c140d9822a3d2c77440318062036406e41559dea27920a9c2db01521aaa0a8c0190a8e150c28781ab086a02b20a7c195012a023a0a5c1371dfa00140b64147875a3f0a099c56702ca3cc2092c3411b29048e7a08e711dd1044e4dc8815135225f414a89ba81bf0b9c06f408588ce021203dc02b00f504062118112813b077c04e4089811204ca07fc0190f090376367883481b300c401b80991021016e2dc86c502fe016c33140d782563132068c6650cc616d42df812302fa056a05bc8a9112602dc46b802911ba23643f3847b093608b45968755037e230c0e38318819309540cb839908f60cf42a88d06817f0e9463540b7817e00a446e88d906ca236c46984e1016e13f205fc369119502de23d889280433ac406480210861029633982b0813710bc2158dd8811f11e41af4077979625da020c077008200e462740778e26340a03ac56700ee01d440d4077824a3d5a039c81b1396268c44f8683179901c61e0816c80d707dc19d406788f21594268806b0d5212a42a7806680d713442a985510d4613da033ce530a61017e166872680bb1144033404b85c617ec0f84037812a05ea018c2a907be1c32016c19b0ad60fac332864f1ece16d42708ead05662bb2007c153055100360548343001a0d2c705400d86860114006834b001e0174022834301520d2c00c841702d9005610184cb040d003e03b80a4801b0ae41a4800f066a0d2c0068343165218bc20e8015020a00b46ee8cc91b460554018402d805a00dc02f804b190a0554691405f97aa0554605404b805a086425a8033064e3b042ea82d70c82036c18d4037806e086410d8c84806f00dc6428bd505ae036201bce1b1a4613145f140319a5233246d180db08a900b66ce8375194d005619a800f057200345948d1f068600da006c34300d60ae402f834b181a0cd40078349001a0054016803104321db2018ccc906b2036c10b81010b56176c10b8f6b0592078c637402d86920ae41a5805f00d6003c19a800d002a329c06d8177189636840a98425046e0b0200acd1d19ea303400a8c83084200c200ac789016d00360b88267086a0a2400a8c0d005a00346128cf9190234946908b1f02a2036c25a84210b4e0aa43208dfb06da3f346888cd500de0afc0d0400d801a1bb43c6400d981a0a2c0068ca71b3e366c06d80671d8212d421785d50bb637d432086771bf60ca426a85051ece13cc714864c801b00346648ddb18da036c3bf400d981a0a2c217800d01b6012c03885ab18d2176c7a2400d896a05c46068c171996078c0ff84f309e21c3476085230a3e305c06885d50c8237f40f18b2b029e051c1268073001a03747e48c950392071422d833f03da30ba039cc17085e12d4195836d1f9a32f4617804f0df5012e25a826701b6383c58f80d701fe0d8c0a58b11023a3d1424685d504aa190465b8dfb06520db47b38fcd0ca6316c02582de80d70cd46e4833518be0d2c19a83491b9634546e78c011982054c10e83d50bb6185c0fa81e30a56096202fc00f1a3600de1d0800f869200dc68e8343006e345c19a800f006e345415c862f083a0d2c018c03118fa02dc67a40378572003c1a1834b066a0d2401b404b809601cc0d74053807a079410b8f82806f00dc6608dcf180237246e5821d0a4e0f542ed861703ea07940aa8258806f18bc20e808b051600dc0298cc901b608dc16081551b29014e145808b0c5e107401b80630a4e08dc760403780c61ad46018dd5198606d424684b501b60b042ea85db0a5237d40c986410cee37ec19484d502563d9c2e0815e801f0d0c1a5833508e20ae41a4828b181a023c01b8267001e374435a8d17180637546308cc3173e0df40c2819f03ce123425a80db0baa0b0433587910a4a1484320814302920474278832906ba194c32782df05d634cc063806b00a6026c0f780be801f0f44606832d084e12d429382fb1a3231f41f9805f010e334c687843f001d017e2388edb00be3372043c08703a63dc217dc527096a079c2598bd105f63312196cd1d199210ac06d80711b290bee0c285db065a19dc17d84d283430684534403786860cd46e48349066a0d2c0478c5f1982345401b8dce811f0d0c19a808f1b920bbc62f408f86920d2c606834304ce0f4c6308d17033e) (q (ReplayFast.packedGroup 6 0x27201dc3c5075e02041e4834f06a6114c7b8853d0a3e02a409e870d022e00e4251803b05da08b209ec53d1db5020626d853b09b205c409e8080845b10a470f827a845308e412a824f149908961a685ec843f050c60f40ff85ea0b8479580ff0bcd027622c806d005e019406285870b1637f42e7809d025a1b6a10ec2bd1e4d086e226856904361a4c3568f8d1d9d086e2d185bb03b2060c7944037815200dc08b42198ff624a477a89088177024c05d42158b3e0f9a109c42d1aa1015e2b38056841f002470942098756052a00cc4010031081e0048fba83ff002436c41f5801238620c2c0090309000e272800281a3064c06841ef84b608ca0f6c42f09cd00662088018831707a41554169831605a20f0cfc11fbd02ee095838d0175077e77a89d483a702643a741c982823a220e2c83d1b8e20ba0dbc25f01660b7a0d5c6e1035506d61058c9a835f22b447084c91189017e1748c808033006402f41ad803210520d5c019065d05a600c8168815b00640564081803202020d0c019053505f600c878a81830064060417180321d0a0a4c0190449044e29b8f7481f70c1439c830e8107109420f8cfc80fb025c01540598292044c0be8059127e3d0c4d688571486083c1278c45000a329c67c8bf101f203ec0d68d91089e34b202cc17d0356020c54e817d029206840b880590662290c004807d086e151a02cc17d02922a840898aa701062a741c48aaf003a0164125848f1b39068646681a11486090c00e41a1948605245508113154e020c54e8389155a17dc557834d020300247a3408382fa00644d681a1155e01cc521800914f6386436c82430a2201ec3a18439069a002416d8ca7010613ec1088349020106864d68a4302fa06840d5c11514f506860898aa702922a8412888570a0a04bc0d08ed71409068630986690add061674a807b0a8d05f60be8aaf02262a9c42b819d030a2a7450280b30056025c00e4185878e24fc42b817d155e044c0a88aa682fb215c1e4893f078a2a7404a81538152045a089ceab02922a8449f8113004a2aba0a4c149154e05f4557815310ad05f628983af02bb00242a24153829a24fc0a8c05b003905361d8814a82930e941f6414383ca078c629413b897212ec0dc412581921cda080ccfb020233c2037c06f0249006e33f864107de006a08bc009022e308c138869b1bae33b208bcc4f0692308c6338c4f069630546278343066a06ac630411390ae00741c9812b0282065428b820f0b86124c7708a048097097c025410b84be02f476985fb05c502fe1cd80be821320fc2f4801c80bb330c6ea8d171b9210bc02e40ff8212042c2bc40f5998e37340bb8dd281e7308c68d82ef1a2d03be3bc86e881bf060436286630b7e0e6468981e10d7d036e1d684b0817302dc07c82a880df118416c40438a420c92020c34b007300246d98d030172313c02081e71642175400380391b4e0c246e18457008601bc06f82c7036636bc0a0836d0a3e0f341b480d8807300e46b48d46817302e46bc8d03042e001465940b98072351c06d846f1a0600246d98d7903ca2fdc0198da701723e0c6d740b9801236cc6d384571af202e407784791a062fdc01983451b6a340c76080f481df340c0048db31b622fdc7a285d90d023ee41a28db481b700e40728d46817300246d98d03003a07946bc4039807200246d9403997ee02e401c8005189d00e668180330072076c2158fd8817335e46598db11a06076c5fb8b030072176c30b821704ae14a429681131b6900e601c8c4f000a32cc06d8db5017208a468181db01de03cc6d640ef9a0618642ed8677169635e206dc0b904523de205ccd6b045635e201cc0b91b6a036c659806d1a06076c2388b210bba16541a28d030072022c6d7869f1c29036e1a68db4817308a405c8cb301b63c746b540db817232cc681803903b610ac10981b70bb21a0435380ee8173340c21581db08b200e4036821d0cbe03fc0a18149017218642ec86810d4e0ccc6d740b99a0618642ed86770baa19042ef85dd043a067c5c482611b5a12d433580db1bf613542e685791aa214142b184df093a042c05c833e81ff340c0ed821d0c32176434086a71b5e00e42ee85ad1c1e03d61998dac81df0d1c6d740eb82ee36fa067c0a501ca1a6a051c019008a0b4203fc49b0ad212ba039c0091f61015e1ca8df08057159c1ca8f248053022c75e402186020032004c0210012028c015800d005100ae1aa805680530024051843500423f1c0ee839f034100860c2800880370cd468a4009803600240108471005600a40ee8b29060600143a8820d08161212014c0211e6a01fc1b08028805700743738073089a13f46c88d190aa61b8a014c021003600a437381dd08ca39ec758815d011203ac106402995ae146408b834906961bb200dc009004203b4391817d1e6a01fc1b085190036078c08b400980520d24004848e8053123c0148009005614f4383815280eb10fc1bd40219d3e00842478435014610cc0044021891e008405180090a7a0fb2010cf95091e0d2407f40098012008403a83c3015200a41fc831304de03bc1dd8365029a04ec3b2872280eb002401083f904de03d43b587230daa03b2010c00909120efc1e280cf0a86087c289836b053e09141ab8075000a02247c040098696054417e821f1652008400441519f2a) (ReplayFast.packedGroup 6 0x1fc43ed86b10fb9009e39587da8033126c3ee4007800e0fb41de8019000e0fb41b483b9074a21ec01488ba8033001c4208019004e24a41b4891f052a2422013c00707da0064013836507720e940148a5514962964087809502560e744f04029800e006401280310e46279439989dc804f0da400340199082006412f881c8033001c41f802510861594408881d105e126c358803d09c61a3409f82c30a0a20ea003c0071116204400c884100aa086c1b3898a80330074003c007107e01144f088410032007c5254019800e22ec0228841000e20fc4f08019004e06747888628804f022c08483cb04f2077200cc841008a15ac003883f13c202cc0ce8a6700b60a84314821900b219843338e3f09260334045801914a215f40df81dc8033001c022800902be0abc1e38f3714b2027c77b80c1071613a46ab400780ae207401480271082011402b87df0c52199c34686610c7638fc0cd800708fa20d412f849b1d9e006441b83150afa398c05e8ed3037e06f41708205106100a60138841008a015c3ef86290cce1a34330863b1c7e19943278669000e11f441a86d70da600a423a84770ada20e42eb810f09c23d9c028881d04be126c03f83851d9e04ec224850107fa098c0fa86310afa02f477587fb0d663df202bc0451dea228c02280571f1219943278ef500522104003847d00c2275c4ed8f670516179407640578052001c23e80451f123bd43338493075201844eb801913b23c3c7e781e719e9006600480ed052e00640674029805221040e287de80532104003804504ea07a45f74027804e00a40224007808a009c003802982aa210a003c007070e00242a384cf008a0174420819d1c0a23fc33285530d4a13e2003c04500ae0fa40ce856d1de6001c4eb8045004e015c0ce856d07d23bcc4f280090051015e00380270012210c41a8029878a374a003c045004e001c031402180420e0a003c56d033a0fa43aa8e39012e37c433286610cc619b477985530aa2126424b84951e5a183432a85f10c7205fc0c180af0162000417882f304ca0ad4211805700d20ddc16286ff0c6e18d401485c903fa04b400384be80d3110c77382c480af067c0d181ea800f108c15a826500ae177c0148f4503d6068c115801100d20b1431980070cee187410983cf01c501a61bb83230d2e084a02bc6370d3a0b141098376805317bc2ef81cb1e8a07aa013c0450ada11ec0148069033a01b41f48e9d0eaa38e407786631de6092c24a84210be218e44eb809700ae01f417980af00020ad4042802703d5021606981ca80db147c1c381d502960e3a034c045005220d41ca847b00c7165c24d881c805311ec022851f0052017602e819b0fbd01762b8881c8053002423d8029055a0b6c13e803919b2346a014c47b005201140048d9310820174031852b1f09018e0228841089a077a02ec009078e374a014c045033a002402e892d08f6018c1c380691246110401485ca80d3011402e892d00d2018c1c3847b0012152c48e824b1b25018e2b6819d00c60fa2034c05d125a01142b6819d124a3d6c031cef3121101760228093161e017452e838d0c5a279202ec05d008a2c3c165806301b628e2031c045161e3b2c4f2405d808a2c3c04980fe80a72c042ad83b5026e3abc1658b13027205a40a4831e808b26440228a5f107a22e442089df033215a47b68ee30d0e022c71f8edf03b901160228a5f08fa292413e8a5f08f6298c02280531082297c41e88b9145a277c0cc810d1d8a0e747708a35024e16746d28e6e80a7297c23d8a6308fa2924004808b00da0f2c010830c808b290452f883d1172086c42040438b8a1a42018c0250166126c1c888410e4615a42568f150d0e38fc72b8e8b037e010c02280310dee21ea022c26b1f5a0772021c8b5052a28ca01ec831165a204201dc25304a21c32010c101076e002401d815d0dc2006c010841b0142001407d81310341008613e820e8037002477886e1076e0cc4042816e801b0d241a5801b199200846ec800d05fe375417b8dc51a3a014c6ca401b8696003417f80450042006c01e8d571a2e330c240814103da0cd46e4403d8036003417f8045004200f402182a4807b006c00682ff008a008401e833502ee37340ed8d4d0087044c240403d801a0bdc16d8dff1a1e149c22b83351a2a0fbc1b786430c62196416383a300d2072200dc00d05ee0bfc01e8dff18fa345c68784270a4e006c073403d866a003417f802101ea003417f802101360bdc16d801d007a149c021845700c606ca021c0eb197500f60cf86b500ba37245cf8dc1198606c42b48267096a115c01e85d5063a173c0d9844909be010a07fca671086298c7f48a52813b1fd423d87f0810301ac23d805880db0a7441e406b91a2216c50480b3148a01b4552808114fe04bc42d819914de01ac558408180da2a945048a4510b602cc02c849b04be06645378ab1028a138c08685c70bf20bac1728e570a0204ac0df8f39128501b6504808114fe291442d819900da2aac02c8a6f156205142e385f91cae0e940df851c81032824522885b0166016424d825f033229bc558814509c607dc2e3833b0bf208bc175406d90b6048c02c404d8ada293c333868d092619843068e3f0cda04ac1c6819d04be126c2ba80b3036e07cc72b8fe1087a3db4148804d087e01b4048841f01fe)))) (q (q (ReplayFast.packedGroup 6 0x11ec049825500123124003851f000a009c0bd861e806311ec2b28021144221bc62e8ee2804300840048edb00620622010c0271eea0082020c009014a010434d40538012328463a81e7181d00ce004814300a607a46844011801233d461f81e71afd000e0018051004e0042018c34704f100ae0c481dc802300247ba800d0055002e01382d28007002c012806b000600dc5f7400380161eec3dc885900b2009403585650102002401b8d911a5e2e0467e8007140e29b44678083087e0904019849b016604340cc867b0006088c2e8807508a6070c6bf8d43069203940e8808919dd002e0188055070e0044005851302b900460188055070e061453e801110b201641db8aa30826281a018c06b010200240184055955221640ce80590ada0fa47798a0680a7087c61f405180121a6a020c0271ee900ae08c864b056a1b0c6c88d5b03ae2f82009c013016d00a64f58a1f0156280a013c027026a09b40148fad0862388c1354029800a0f1c29b402781523a7c09f80171c7a001c01580270052006400081a50082220c7428886808300641278e9311da1ccc470402982ca0c5c0148807101a202c0e6825107c900a618b800900521844022825109a2010465384ed08f633f41088da30e02359a022c91912da3bd44b8404182ca094426885f712d224cc5a185c70d6d00a616e8720804f00ac045870d004e07ec16780288057002428a8b990a8900a600e80f902f603441f489cc804f022c0098889016e009c44d80290e1a2224013889b004a228400e889f0ad20064003813f04a613441b88898805304d40b38070804f0064059801d093606747f0862d0012166c24983871f6238fc33388a103e23d6c0df81c71131006e00d8013016e00241e3830f04e20104712401b802602dc74f80010032022c00d889b111202cc0f0401b802602dc00483c700360c146b480218012029200dc013016e00241e382710082044c0524001802602dc00e801b0042238c0008885078e23a401388f10716363c01b88f0804f007400d8013016e00844718001110a23a40ff802701160892013c8ef003200a438740118486001a000c8e90032024c095838d0002237c05a803d05250006474800906220064049838d025606743888715016e016c47883c5007a3ec42c782930b8a397446385bd015e02c400086130a1a38bc759865506f208041bb863701c20042010c01b0012004c05b8021004e005c01581a9028e0b2c141828502f900ae00980b700360084013888501160eb447480090032237c799837311e1009e045801911d2067404f83b711e2014c2b3874d11bd008600980b7075a0024277801c8037004c74f80b68027008401588f1004e23a40098397071222141db88e28027008401588f10012007416d804507920614463815d0036001c0808511048608ec4a38013000a028a022c021005623c400c802711d2007404b82db110a02a401e8c4511de0ebc2b580d711c500f6127800680570064010802711d2067400e8097005600a605988ae804f0064010801d012e0b6c012848f11e211fc47785631d562214054839b02e631ac1d288e28047037434886bb1d35008600c8027005215a4011847d003200f40108025008a23244598f6d0bea3a2a022c021077a0452010c03d004223b40228e9500f6081a022c03d004223b41db8023003206bc003403d85b6147c247802308fa00c601b8d928053008c0108029006200de1288006806322c4475849b04123954472402991e600944754023913e008444d8025114208244448899093616c444685050d1a058a010c0190042025c37886f5005206742b688890936106445083b711320e242bf8215111d008600c819d006211f401188b10042030c4534021803200c423e8023005200dc45988b1114a138c00386fd0df215b4156802111560e242c88df11e5a199405780b10002181c08880c4806f00641ca8e85000d00c600c819d006222841108888806300640ce80311122030c44f4031805200640108899071218b444440298032009e16d80368033009c3ec8019016e1f6c0548099022d00663ed80270fb200643f6812b0fe23a7c00487ef0ada293c06486610fea18341e28fb10fc614341248ed70fb9006600c83a70fb60064012809d0fea009c3ec80b70152123c04c80be80331fc43f7856d004e1f640c880090fb600a43fa83af00321fa41f586611c7e3ec43f18ed30fb9006601487f5075e00c43f980270fb206443f787f1035a1f9400c8ed080631fbc00487db004e1f643f880b70152026423e839718d500a63ed80270fb21fbc06487f0804f1fc475587ef0ada001c3f980290fea134401880b708f20e5401387ed0a0a3d9423440279d561fbc01487f5006202dc1ca87f108f2001c3f984d1004e0ab400487530762377426e827f1a4636dc6768019054d00c601487f51d561fbc3f980270fe215b400483c700621fac270803d0fda04dc0af87db0fd2027424c8fd70be605d40bc868b0d0e06e4327850106b60c841c0403d8fe63aac00380290fea13443f787f10a0a0e2c3ed82510bc500c61b380268053001c1e481850fc600240ae81010a2201ec3f081cf0fb6090c27d4027800e1fc43f280270fea1fcc2268d91079206143f182430fb5009e0148eab0fca1fbc00387f10d161a943f984d1089a13d42a780268053) (ReplayFast.packedGroup 6 0x8c50f800908f611f401882bb141900de011802713020024005813502de040c1e383c906a20ec4003826b141a3dc451182510a3500c601b8a228047008c0188888806f012c0284031804600c40128041115900c601080310046006445788ad11662c3c43c40318042008c4598029803222bc00988790e660e9c4554023804601040148a29105a289c4c389ef015600c40354029808200944c08041004a28844138029008200c2011c049006e209c0cc804300c2092c02a847b0aca00242838a2100c6244c049802302e611045068a1b142a057c501805b00ba1012031c02100c300dc024898080ab012450f4037808600dc4148a250332158c00e8e9f141e025c23f86bd0042245201bc037130a0f840188002806f00dc23c847b1d3e25f201bc04300c60da4036803700aa016c4bd890d0e66053c50083a713fd016e0cc85650a0e113403084ab0d161a4434386890b6a18ac2d0860d0d0a0adc0ec80cb0a6a05fc02d85eb046101563fc880f00aa3a7c4118099011d00de1b283690aca018c2838531006e1adc352806f104a101c410406f8aca018c283853100ba053c74f89fe80db0084034c80f12f602ac4bb4063848e001a02ec6b90d1a1adc352844d07e100de1f0870d006e101401886b9121a1a34226872e8087010c485802112f1010e02189f113f6012c01889788087018c4fd805d13fa27e440f844d12f200dc04980430e5d018e4fd805d009627dc4fe8393073627d41d389f280bb27ec012804b13ed016e0c180c7024101460248a288083012c02089848097012c02480510ad6261c02d8919012622cc5a6801f00d5016e02480510042261a028c0070096014402d805d00ee001418b405d8e1a245410d801f1219016e010807680a3014400d887880a3012c00488af002622241e2824f1d260e341b988aa8097203c415804b0ff2065c414801f01862082025c021101d0126024880f004220a406487f88093012402580211309012e024819d0096001c268801b0c521854331866701861a14346872d12fe0d9c4bd404b80420072024c049122e2454025890d003e1c32025c567089a3d5c333868d054501260038151161e36244c240458ad2158c513403f833a066c00c4005800a002401f801f01ee0d2c1a3836706d21b34009869f137626cc7b089b6807f0d2c1a38009000a00fc34f805101b100fe004830e8047159423c839b004500b606382e1023a035429f401f80620f8400f802700420024016834b06920d0c03782271f760112016c01f004e0084016834d068a0cdc0ee802700120c3c009808701e20aa418b8006805b007c018802d068e0ce47ae80f700123eec2068027004207741878013007e021c07882a904522fa2016c02d07ba001a016c01f06ce009c0ee823502363a1c0e88049031a102200fc02d003e008400481f900960034002801717320d5c16a85a904e5012e1b3862703b900b600f84db06920d1426c8021001215742a280ad0356144c14c805101f602a200fc03106ce008400481bb081a012c016800100b6017449d896f1012257448a85070496043c00f8287055204bc0af896280bb002412a86c507321984331860d0b7e017404981330e523224542815f151d01764288edd1051016e02e805b01be214202ec93b101225547ab86611c7e3b4c48a402d809600c40168f890cca193c5878ef506ce00840928917121624447b3818f05161794154402d806200840dd804b08f63f5c20683e106ce006402e80630ffa202c40187f90a0e11b4016816a80c711ec004825503021b045a4884902be213202ec84b03022002025c031081a00840dd836700c60174025887510ce006442984e1021e04a40348865021620b2034c40d10a636e4431800902be20b42ff886a809700c40108367081a018c02e8f891dea024c33081e11c7e02d450b89fd081a00241248db90176012c0af8a1c80c70f84004897110e62b440008a970126096c12481291b723a3456484ed02be3c4c565405d87c20084022c045101900c61b4803080972a2450988631d162b22018c05d0062018c0258a2310e23b2c56f404b80c6012c45683671432043c02e8827012604a41248021001201b40a9404b86ce018c02e812903220924010800900d2012c0c180b310da01b405481d310ba11f4624406d878a09f4187800701160562034c0191d960002025c1c10492012c2a8849b03de043c567404b838204a453c804a80c7018c02e803106ce2a4454a884f152627dc0ca8569093602cc1118a8315222a4c2b4884f032a024c5458009118a043c003824f01f205647c9812b099e16cc546406380ba00c400480630322009c0048a2310e22b7c57088ed093602cc3088223158a07740038d690d420c5a02ec031004200244b6805d1272018e1bf8fba80bb00844038913016625a424d836712b600c44b68e8b038217e4327888312d605940878f550ad2088c02583210552049c09783b312c1015e24d825f0aca141c1348e8a806300c40108369100e244c0598969093615941b3895b0012220c4b5816504460aa401685070a0a24e44b08027075a057c1858953057a18fc754402d89c20e14328802c80630da40184055832a064c00c4031832200c456e8367159e13842b18021000e13440008601021e385a018c03100aa001c4238e75003100b60168f6680ab)) (q (ReplayFast.packedGroup 5 0x3a7c02c803b002633f400d8ca680030044006808b003e001c002800f06d20d9c005834502da14dc093801d03f6000c00080b30332078412f899d030e267c4df89a70c123a0a005c14d07ba0a3c1ab83c70016029c7d680148023001c0078005044a0b4c6d4820307b9003e009800f001a007c0038005055a004426780a900460b6c5e28c7100563212008c00507ba005c0138202801f004c0078007000a007c1568029099e0d1438680110046128412e8157176e1c7400c80348053003c002801f005100ae641803518f1003e002834304fa004c68b811718fa03cc007402980262fec015846b005100ae0098d1a8053004c01c8cf5022e31f40c5857a8033004c02f8c848027001c0148013000a00b2009c007002600cc00c800504ed00660038031000a0024003801300321d0401580271eea00da015c007001200ac0088013042e00ba019c3550066001a01bc2a5042e084427d403380261c6a018c013056a0d3400c402f8416014a016c01317de085c1058bc88053001411b80068027004c0068029000e004c11b804701d23c7408383511cd500a61a480138052004c0028009000e3de4013800b0022085c01681e303ca3062016c0050e1a33b41a2871c802300140038ca70046004476d83451bc635a418680b880471c3407c80228027001400386ed0c4a329c2638d31000a002400386ed19de047c25b8bef19da03f4010801f00260c5c01386ea8053001403c8006802300cc00840238002224200dc4790171006600c8217089500660da8ca68027150428880ce8003006c1b48003003e227c00c8001113618f437a86f10026002415680230e1a013444c81ad04fa225410e8e90804700fc00981ff099e0be41b3889680370da4156800300320004016889b11421bc437a803f0046006c3864023873200a41268022805b000400c80031dea000424d80190166004c47688eb0aca11ec46084e300ae2314013815b1e2a220a014c56d0166097c1cc86c5004610f4796866102520244046802d034d008e24d80b30eaa10f431683e908e600bc3308e3f03e607c40278e650b1a0192001c00306d200c2001c0031112000c0188021005200c401288b28007000c0188007004a008c268803c8007000c4c240238062009401b8023007900de74f80308047010c0118007004e01047358045017200dc41140458062001c0218251004a01140b08915121a1134033404380d20072020c0310046002401383bd000e04141a383450e1602e4664403d944e01ac10d882c806f066401880250006011472589e7043627b2018c0410062008c0138981104e002401b8913012600f462440319302) (q (ReplayFast.packedGroup 2 0x8dc1a48bfa80030004001800b004a0084373400b800e0004001806b001600341de86e6801b001c000800300d6002c08a83f48007001c0028003001a0d1430283dd1f7608f43b5400d8006001c00280730a8e3de41064003800e0004035800b00061b9a005c0130102094467e40038002001c012806b000a) (ReplayFast.packedGroup 0 0x12004c0008007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19123 : (runProg 6 (evenMask 217) (s19123,get4 s19123 0) p19123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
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
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h84 h86 h88 h92 h96 h104 h106 h108
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u96 (R u92 (R u88 Z1643 88) 92) 96)
  have u80 := (R u96 (R u92 (R u88 Z1649 88) 92) 96)
  have u128 := (R u96 (R u92 (R u88 Z1650 88) 92) 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19123 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4760 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1260,(R Z5468 u87 87),Z1260,Z1260⟩,⟨(R u113 Z2526 113),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3557⟩,⟨⟨(R u65 Z233 65),(R Z4916 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u106 Z1753 106),Z5675,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2777,(R Z7049 u82 82),Z2777,Z2777⟩,Z3813⟩,⟨⟨(R Z484 u42 42),(R Z5084 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1969,(R Z6040 u83 83),Z1969,Z1969⟩,⟨Z3124,(R Z7249 u82 82),Z3124,Z3124⟩,(R (R Z4066 u76 76) u90 90)⟩,⟨⟨(R u15 Z734 15),(R (R Z5323 u86 86) u87 87),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2344,(R Z6525 u94 94),Z2344,Z2344⟩,⟨Z3341,(R Z7696 u94 94),Z3341,Z3341⟩,(R Z4402 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4803 u72 72) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1312 u28 28),(R (R Z5504 u87 87) u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u49 Z2543 49),(R Z6909 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3635⟩,⟨⟨Z291,(R (R Z4951 u76 76) u86 86),Z291,Z291⟩,⟨Z1809,(R Z5780 u120 120),Z1809,Z1809⟩,⟨(R u127 Z2846 127),Z7105,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3858⟩,⟨⟨(R Z587 u44 44),(R Z5106 u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨Z3182,(R (R Z7287 u82 82) u116 116),Z3182,Z3182⟩,(R Z4126 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5349 u86 86) u91 91) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2371 u42 42),(R (R Z6639 u40 40) u104 104),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3397,(R (R Z7731 u94 94) u116 116),Z3397,Z3397⟩,Z4498⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4824 u72 72) u90 90) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1499 u95 95),(R Z5547 u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2610 49),(R Z6984 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3697⟩,⟨⟨(R u79 Z341 79),(R (R Z4987 u76 76) u91 91),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1885,Z5810,Z1885,Z1885⟩,⟨(R u113 Z2940 113),(R (R Z7152 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3881⟩,⟨⟨Z671,(R Z5155 u124 124),Z671,Z671⟩,⟨(R u106 Z2172 106),(R Z6212 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3225 u94 94) u128 128),(R (R Z7441 u94 94) u116 116),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩,(R (R Z4258 u86 86) u90 90)⟩,⟨⟨Z1025,(R (R Z5405 u86 86) u120 120),Z1025,Z1025⟩,⟨Z2389,(R Z6727 u68 68),Z2389,Z2389⟩,⟨Z3454,(R (R Z7799 u40 40) u104 104),Z3454,Z3454⟩,(R Z4684 u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z4874 u72 72) u124 124),Z159,Z159⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5582 u90 90) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3758⟩,⟨⟨(R u1 Z426 1),(R Z5047 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1931,(R Z5871 u124 124),Z1931,Z1931⟩,⟨(R u63 Z3024 63),(R Z7198 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4028 u72 72)⟩,⟨⟨Z696,Z5183,Z696,Z696⟩,⟨(R u108 Z2224 108),Z6320,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R (R Z7581 u40 40) u94 94) u104 104),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,(R (R Z4314 u87 87) u90 90)⟩,⟨⟨Z1086,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1086,Z1086⟩,⟨Z2454,(R (R Z6760 u68 68) u82 82),Z2454,Z2454⟩,Z3498,(R (R (R Z4738 u72 72) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4765 u72 72) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1286 u90 90),(R Z5472 u87 87),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2530 113),(R Z6870 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3578⟩,⟨⟨Z244,(R (R (R Z4937 u76 76) u86 86) u87 87),Z244,Z244⟩,⟨Z1761,Z5679,Z1761,Z1761⟩,⟨Z2796,(R Z7064 u83 83),Z2796,Z2796⟩,Z3827⟩,⟨⟨(R u15 Z513 15),(R (R Z5088 u87 87) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1973 u104 104),Z6064,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z3136 63),(R Z7255 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4086 u76 76)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5327 u86 86) u90 90) u91 91),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2350,(R (R Z6541 u40 40) u104 104),Z2350,Z2350⟩,⟨Z3352,(R Z7710 u94 94),Z3352,Z3352⟩,(R (R Z4412 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1447,(R (R Z5508 u87 87) u124 124),Z1447,Z1447⟩,⟨(R u49 Z2547 49),(R Z6916 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3649⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z4957 u76 76) u87 87),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1815,(R Z5784 u124 124),Z1815,Z1815⟩,⟨(R Z2880 u40 40),(R Z7124 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3862⟩,⟨⟨(R u15 Z621 15),(R (R Z5112 u90 90) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2107 u42 42),Z6148,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3195,(R Z7292 u82 82),Z3195,Z3195⟩,(R Z4134 u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5373 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2377,(R (R Z6647 u40 40) u104 104),Z2377,Z2377⟩,⟨Z3415,Z7744,Z3415,Z3415⟩,Z4510⟩⟩,⟨⟨⟨Z88,(R Z4840 u72 72),Z88,Z88⟩,⟨Z1508,(R Z5555 u90 90),Z1508,Z1508⟩,⟨Z2652,(R Z6990 u94 94),Z2652,Z2652⟩,Z3706⟩,⟨⟨(R Z375 u40 40),(R Z5001 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1897,(R Z5815 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2955 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3885⟩,⟨⟨Z682,Z5160,Z682,Z682⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6236 u83 83),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3233 63),(R (R Z7454 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4268 u86 86)⟩,⟨⟨Z1048,(R (R Z5412 u86 86) u120 120),Z1048,Z1048⟩,⟨(R u106 Z2393 106),(R Z6735 u68 68),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3460,(R (R Z7819 u40 40) u104 104),Z3460,Z3460⟩,Z4708⟩⟩,⟨⟨⟨Z194,(R Z4894 u72 72),Z194,Z194⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5586 u90 90) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),(R Z7031 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3762⟩,⟨⟨(R u65 Z440 65),(R (R Z5051 u76 76) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1941,(R Z5956 u68 68),Z1941,Z1941⟩,⟨(R u63 Z3037 63),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4042 u72 72) u124 124)⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R Z5187 u120 120),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6336,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3269 63),(R Z7587 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4332 u87 87)⟩,⟨⟨Z1096,(R (R Z5434 u87 87) u91 91),Z1096,Z1096⟩,⟨(R Z2478 u40 40),(R Z6789 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3517,(R (R Z4743 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4785 u72 72) u86 86) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1296,(R (R Z5479 u87 87) u124 124),Z1296,Z1296⟩,⟨(R u113 Z2534 113),(R Z6890 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3593⟩,⟨⟨Z258,(R (R Z4942 u76 76) u86 86),Z258,Z258⟩,⟨Z1785,(R Z5702 u120 120),Z1785,Z1785⟩,⟨(R Z2804 u86 86),Z7074,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3831⟩,⟨⟨(R u15 Z524 15),(R Z5096 u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1977,Z6085,Z1977,Z1977⟩,⟨(R u127 Z3152 127),(R Z7268 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4109 u76 76) u120 120)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z5336 u86 86) u90 90),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2357,Z6568,Z2357,Z2357⟩,⟨Z3372,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z3372,Z3372⟩,(R Z4432 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4814 u72 72) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1470,(R (R (R Z5519 u90 90) u91 91) u124 124),Z1470,Z1470⟩,⟨(R u49 Z2551 49),(R Z6935 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3665⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4964 u76 76) u87 87) u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1822,(R Z5788 u124 124),Z1822,Z1822⟩,⟨(R (R Z2885 u24 24) u40 40),Z7129,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3868⟩,⟨⟨(R u79 Z645 79),(R Z5118 u91 91),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2135,(R (R Z6172 u82 82) u83 83),Z2135,Z2135⟩,⟨Z3199,(R (R Z7352 u83 83) u94 94),Z3199,Z3199⟩,Z4152⟩,⟨⟨(R Z886 u20 20),(R Z5381 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u106 Z2381 106),Z6672,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3432,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3432,Z3432⟩,Z4568⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4846 u72 72) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1518,(R (R Z5563 u90 90) u120 120),Z1518,Z1518⟩,⟨(R Z2671 u20 20),Z6997,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3722⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5020 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1918,(R Z5861 u120 120),Z1918,Z1918⟩,⟨Z2978,(R (R (R Z7177 u82 82) u83 83) u94 94),Z2978,Z2978⟩,(R (R Z3986 u72 72) u86 86)⟩,⟨⟨Z688,Z5164,Z688,Z688⟩,⟨(R u106 Z2180 106),(R Z6260 u83 83),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3238 63),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4296 u86 86)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R (R Z5416 u86 86) u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3465,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3465,Z3465⟩,(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4900 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1712,(R Z5619 u91 91),Z1712,Z1712⟩,⟨Z2753,(R (R Z7037 u82 82) u83 83),Z2753,Z2753⟩,Z3767⟩,⟨⟨(R u65 Z450 65),(R (R Z5055 u76 76) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1948 u40 40),(R (R Z5963 u68 68) u82 82),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3073,(R (R Z7238 u82 82) u94 94),Z3073,Z3073⟩,(R (R Z4057 u76 76) u86 86)⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R Z5191 u120 120),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z2302,(R Z6408 u94 94),Z2302,Z2302⟩,⟨Z3319,(R (R Z7614 u40 40) u104 104),Z3319,Z3319⟩,(R (R Z4362 u87 87) u124 124)⟩,⟨⟨(R Z1153 u24 24),(R Z5444 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2510 49),(R (R Z6835 u68 68) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3528,(R (R (R Z4748 u72 72) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1306,(R Z5495 u87 87),Z1306,Z1306⟩,⟨(R u113 Z2538 113),Z6899,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3613⟩,⟨⟨Z267,(R (R Z4947 u76 76) u86 86),Z267,Z267⟩,⟨Z1797,Z5753,Z1797,Z1797⟩,⟨(R u63 Z2814 63),(R Z7096 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3847⟩,⟨⟨(R u79 Z556 79),(R Z5101 u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2025 u104 104),(R Z6104 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3163 127),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u15 Z763 15),(R (R Z5342 u86 86) u91 91),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2364,Z6628,Z2364,Z2364⟩,⟨Z3382,(R Z7721 u94 94),Z3382,Z3382⟩,(R Z4466 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4820 u72 72) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5531 u90 90),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2594,Z6942,Z2594,Z2594⟩,Z3672⟩,⟨⟨(R u15 Z317 15),(R (R Z4975 u76 76) u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u108 Z1846 108),Z5806,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2926 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3877⟩,⟨⟨(R u79 Z657 79),Z5134,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6196 u82 82),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3208,Z7417,Z3208,Z3208⟩,(R Z4182 u124 124)⟩,⟨⟨Z936,(R (R Z5387 u86 86) u120 120),Z936,Z936⟩,⟨(R u106 Z2385 106),(R (R Z6714 u68 68) u82 82),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3437,(R Z7766 u116 116),Z3437,Z3437⟩,(R Z4581 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4866 u72 72) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1526 u32 32),(R (R Z5578 u90 90) u120 120),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2707 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3745⟩,⟨⟨(R u1 Z414 1),(R (R Z5026 u76 76) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1923,(R Z5867 u120 120),Z1923,Z1923⟩,⟨(R u106 Z2997 106),(R Z7192 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨Z692,Z5178,Z692,Z692⟩,⟨Z2189,(R Z6280 u83 83),Z2189,Z2189⟩,⟨(R u127 Z3253 127),Z7485,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4306 u86 86) u124 124)⟩,⟨⟨Z1082,(R (R Z5423 u87 87) u90 90),Z1082,Z1082⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6751 u68 68) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3491,(R (R Z7832 u40 40) u104 104),Z3491,Z3491⟩,(R (R Z4733 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4906 u76 76) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1736 u42 42),(R Z5639 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2767,(R Z7043 u82 82),Z2767,Z2767⟩,Z3793⟩,⟨⟨Z471,(R (R Z5075 u86 86) u91 91),Z471,Z471⟩,⟨Z1959,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1959,Z1959⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7244 u82 82) u94 94),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R (R Z4061 u76 76) u87 87)⟩,⟨⟨(R u15 Z729 15),(R (R Z5315 u86 86) u87 87),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2319,(R Z6504 u94 94),Z2319,Z2319⟩,⟨Z3325,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3325,Z3325⟩,(R (R Z4370 u90 90) u91 91)⟩,⟨⟨Z1238,(R (R Z5451 u87 87) u120 120),Z1238,Z1238⟩,⟨(R u49 Z2517 49),(R Z6848 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3539,(R (R Z4753 u72 72) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4762 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5469 u87 87),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u113 Z2527 113),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3564⟩,⟨⟨(R u65 Z237 65),(R Z4917 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u106 Z1755 106),Z5676,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2778,(R (R Z7050 u82 82) u116 116),Z2778,Z2778⟩,Z3817⟩,⟨⟨(R u106 Z492 106),(R (R Z5085 u86 86) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1970,Z6044,Z1970,Z1970⟩,⟨(R u63 Z3125 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4068 u76 76) u90 90)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5324 u86 86) u87 87) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2345,(R Z6528 u94 94),Z2345,Z2345⟩,⟨Z3342,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3342,Z3342⟩,(R Z4404 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4804 u72 72) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1314 u28 28),(R Z5505 u87 87),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u49 Z2544 49),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3637⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R (R Z4952 u76 76) u87 87) u90 90),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1812,(R Z5781 u124 124),Z1812,Z1812⟩,⟨(R u127 Z2849 127),Z7106,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3859⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5107 u90 90),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z2102,Z6140,Z2102,Z2102⟩,⟨Z3184,(R Z7288 u82 82),Z3184,Z3184⟩,(R Z4128 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5350 u86 86) u91 91) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2373 u42 42),(R (R Z6640 u40 40) u104 104),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3399,(R Z7732 u94 94),Z3399,Z3399⟩,Z4500⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4825 u72 72) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1505,(R (R Z5548 u90 90) u120 120),Z1505,Z1505⟩,⟨(R u113 Z2632 113),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3701⟩,⟨⟨(R u79 Z344 79),(R Z4993 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1893,(R Z5811 u120 120),Z1893,Z1893⟩,⟨(R u113 Z2947 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3882⟩,⟨⟨Z676,Z5156,Z676,Z676⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6220 u82 82),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R (R Z3226 u94 94) u128 128),(R Z7442 u94 94),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩,(R (R Z4260 u86 86) u90 90)⟩,⟨⟨Z1027,(R Z5408 u86 86),Z1027,Z1027⟩,⟨Z2390,(R Z6729 u68 68),Z2390,Z2390⟩,⟨Z3455,(R (R Z7801 u40 40) u104 104),Z3455,Z3455⟩,Z4696⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4875 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5583 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3759⟩,⟨⟨Z429,(R (R Z5048 u76 76) u120 120),Z429,Z429⟩,⟨Z1932,(R (R Z5872 u120 120) u124 124),Z1932,Z1932⟩,⟨(R u63 Z3025 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4030 u72 72)⟩,⟨⟨Z697,(R Z5184 u120 120),Z697,Z697⟩,⟨Z2241,(R (R Z6323 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u63 Z3265 63),(R Z7584 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R Z4316 u87 87) u90 90)⟩,⟨⟨Z1093,(R (R (R Z5429 u87 87) u90 90) u124 124),Z1093,Z1093⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6762 u68 68) u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3500,(R (R Z4739 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4766 u72 72) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1293,(R Z5476 u87 87),Z1293,Z1293⟩,⟨(R u113 Z2531 113),(R Z6879 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3579⟩,⟨⟨Z247,(R (R (R Z4938 u76 76) u86 86) u90 90),Z247,Z247⟩,⟨Z1765,Z5694,Z1765,Z1765⟩,⟨(R (R Z2801 u86 86) u120 120),Z7069,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3828⟩,⟨⟨(R u15 Z517 15),(R Z5090 u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1974 u104 104),(R (R Z6075 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z3137 63),(R Z7256 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4088 u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z5330 u86 86) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2351,(R (R Z6543 u40 40) u104 104),Z2351,Z2351⟩,⟨Z3353,(R Z7711 u94 94),Z3353,Z3353⟩,(R Z4418 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4811 u72 72) u87 87) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1452,(R (R Z5512 u90 90) u91 91),Z1452,Z1452⟩,⟨(R u49 Z2548 49),(R Z6917 u83 83),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3654⟩,⟨⟨(R Z298 u86 86),(R (R Z4961 u76 76) u87 87),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1817,Z5785,Z1817,Z1817⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7125 u94 94) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3863⟩,⟨⟨(R u15 Z622 15),(R (R Z5113 u90 90) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2108 u42 42),Z6153,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3196,(R (R Z7296 u83 83) u94 94),Z3196,Z3196⟩,(R Z4136 u90 90)⟩,⟨⟨Z881,(R Z5378 u86 86),Z881,Z881⟩,⟨Z2378,(R (R Z6648 u40 40) u104 104),Z2378,Z2378⟩,⟨Z3417,Z7746,Z3417,Z3417⟩,Z4512⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4841 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1509,(R (R Z5556 u90 90) u120 120),Z1509,Z1509⟩,⟨Z2655,(R Z6991 u94 94),Z2655,Z2655⟩,Z3716⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5012 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1899,(R Z5836 u120 120),Z1899,Z1899⟩,⟨(R u113 Z2956 113),(R Z7167 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3886⟩,⟨⟨Z683,Z5161,Z683,Z683⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6244 u83 83),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3234 63),Z7467,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4280 u86 86)⟩,⟨⟨Z1049,(R (R Z5413 u86 86) u124 124),Z1049,Z1049⟩,⟨Z2394,(R (R Z6737 u68 68) u94 94),Z2394,Z2394⟩,⟨Z3462,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3462,Z3462⟩,(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4897 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5608 u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z7032,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩,⟨⟨(R u65 Z446 65),(R (R Z5052 u76 76) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1942,(R Z5957 u68 68),Z1942,Z1942⟩,⟨(R u127 Z3056 127),(R Z7223 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4044 u72 72) u124 124)⟩,⟨⟨(R Z719 u80 80),(R Z5188 u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6344,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R u63 Z3270 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4348 u87 87)⟩,⟨⟨(R Z1099 u24 24),(R (R Z5439 u87 87) u91 91),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6791 u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3521,(R (R Z4745 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4786 u72 72) u86 86) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1297,(R Z5480 u87 87),Z1297,Z1297⟩,⟨(R u113 Z2535 113),Z6891,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3595⟩,⟨⟨Z261,(R (R Z4943 u76 76) u86 86),Z261,Z261⟩,⟨Z1788,(R Z5703 u124 124),Z1788,Z1788⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z7075 u40 40) u104 104),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3832⟩,⟨⟨(R u15 Z530 15),(R Z5098 u87 87),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z2001 u40 40),Z6088,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3153 127),(R Z7270 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5337 u86 86) u90 90) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2358,(R (R Z6603 u40 40) u104 104),Z2358,Z2358⟩,⟨Z3375,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3375,Z3375⟩,(R Z4450 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4816 u72 72) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1471,(R Z5522 u90 90),Z1471,Z1471⟩,⟨(R u113 Z2572 113),Z6936,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3666⟩,⟨⟨(R u15 Z308 15),(R (R Z4965 u76 76) u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1828,Z5791,Z1828,Z1828⟩,⟨Z2912,(R (R Z7130 u40 40) u104 104),Z2912,Z2912⟩,Z3874⟩,⟨⟨(R u79 Z646 79),(R Z5123 u91 91),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6176 u82 82),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3200,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3200,Z3200⟩,Z4176⟩,⟨⟨(R Z887 u20 20),(R Z5384 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2382,Z6700,Z2382,Z2382⟩,⟨Z3433,(R (R Z7752 u40 40) u104 104),Z3433,Z3433⟩,Z4572⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4848 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1519,(R Z5565 u90 90),Z1519,Z1519⟩,⟨Z2700,Z6999,Z2700,Z2700⟩,Z3724⟩,⟨⟨Z406,(R Z5023 u76 76),Z406,Z406⟩,⟨Z1919,(R Z5863 u120 120),Z1919,Z1919⟩,⟨(R Z2986 u42 42),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R (R Z3993 u72 72) u90 90)⟩,⟨⟨Z689,Z5168,Z689,Z689⟩,⟨(R u106 Z2181 106),(R Z6264 u83 83),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3241 63),(R (R Z7472 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4298 u86 86)⟩,⟨⟨(R Z1074 u86 86),(R (R (R Z5418 u87 87) u90 90) u91 91),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6744 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3467,(R (R Z7828 u40 40) u104 104),Z3467,Z3467⟩,(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4902 u72 72) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1733 u42 42),(R Z5621 u91 91),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2755,(R Z7038 u82 82),Z2755,Z2755⟩,Z3769⟩,⟨⟨(R u65 Z452 65),(R (R Z5056 u76 76) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1950 u40 40),(R (R Z5968 u68 68) u83 83),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3082,(R (R Z7240 u82 82) u94 94),Z3082,Z3082⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u15 Z726 15),(R Z5192 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2313,Z6412,Z2313,Z2313⟩,⟨Z3320,(R (R Z7617 u40 40) u104 104),Z3320,Z3320⟩,(R (R Z4364 u87 87) u124 124)⟩,⟨⟨(R Z1154 u24 24),(R Z5445 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2514 49),(R (R Z6837 u68 68) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3533,(R (R (R Z4749 u72 72) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4797 u72 72) u86 86) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1307,(R Z5499 u87 87),Z1307,Z1307⟩,⟨(R u113 Z2540 113),(R (R Z6901 u82 82) u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3620⟩,⟨⟨Z270,(R (R Z4948 u76 76) u86 86),Z270,Z270⟩,⟨Z1798,Z5757,Z1798,Z1798⟩,⟨(R u63 Z2815 63),Z7097,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3848⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z5102 u90 90) u91 91),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R Z2027 u104 104),(R Z6108 u83 83),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3164 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u15 Z765 15),(R (R Z5343 u86 86) u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2368,(R (R Z6631 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3392,(R (R Z7727 u94 94) u116 116),Z3392,Z3392⟩,(R Z4468 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4821 u72 72) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5542 u90 90),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2596 49),(R Z6960 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3680⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5807,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2929 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3878⟩,⟨⟨(R u79 Z658 79),(R Z5135 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z2167 106),(R Z6204 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3209,Z7419,Z3209,Z3209⟩,(R Z4184 u124 124)⟩,⟨⟨(R Z940 u20 20),(R (R Z5388 u86 86) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2386 106),(R Z6716 u68 68),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3439,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3439,Z3439⟩,(R Z4583 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4867 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5579 u90 90) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2713 49),Z7012,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3746⟩,⟨⟨(R u1 Z415 1),(R (R Z5027 u76 76) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1924,(R Z5868 u124 124),Z1924,Z1924⟩,⟨(R u106 Z3008 106),(R Z7194 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R Z3998 u72 72) u91 91)⟩,⟨⟨Z693,Z5179,Z693,Z693⟩,⟨(R Z2212 u44 44),(R Z6292 u83 83),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7486 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4308 u86 86) u124 124)⟩,⟨⟨Z1083,(R (R Z5425 u87 87) u90 90),Z1083,Z1083⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3493,(R Z7850 u116 116),Z3493,Z3493⟩,(R (R (R Z4735 u72 72) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4907 u76 76) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1737 u42 42),(R Z5669 u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2768,(R Z7045 u82 82),Z2768,Z2768⟩,Z3794⟩,⟨⟨Z476,(R Z5078 u86 86),Z476,Z476⟩,⟨Z1960,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1960,Z1960⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R (R Z7245 u82 82) u94 94) u116 116),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R (R Z4062 u76 76) u87 87)⟩,⟨⟨(R u15 Z730 15),(R (R Z5317 u86 86) u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2341,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2341,Z2341⟩,⟨Z3326,(R Z7693 u94 94),Z3326,Z3326⟩,(R Z4374 u90 90)⟩,⟨⟨Z1239,(R (R Z5452 u87 87) u124 124),Z1239,Z1239⟩,⟨(R u49 Z2518 49),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3540,(R (R Z4754 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4763 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1283 u90 90) u91 91),(R (R Z5470 u87 87) u120 120),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨(R u113 Z2528 113),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3572⟩,⟨⟨(R u65 Z238 65),(R (R Z4918 u76 76) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u106 Z1756 106),(R Z5677 u120 120),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2779,(R Z7051 u82 82),Z2779,Z2779⟩,Z3823⟩,⟨⟨(R u106 Z503 106),(R (R Z5086 u86 86) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1971 u104 104),Z6052,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z3127 63),(R Z7253 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4074 u76 76)⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5325 u86 86) u87 87) u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2347,(R Z6532 u94 94),Z2347,Z2347⟩,⟨Z3345,(R Z7708 u94 94),Z3345,Z3345⟩,(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4807 u72 72) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5506 u87 87) u120 120) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2545 49),(R Z6913 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3639⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4953 u76 76) u87 87) u91 91),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1813,Z5782,Z1813,Z1813⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7118 u94 94),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3860⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5110 u90 90),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z2104 u42 42),(R (R Z6143 u40 40) u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3188,(R Z7289 u82 82),Z3188,Z3188⟩,(R Z4130 u87 87)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5353 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2375 106),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3410,(R (R Z7734 u40 40) u104 104),Z3410,Z3410⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4829 u72 72) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1506,(R Z5550 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2634 113),(R Z6988 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3703⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4998 u76 76),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1894,Z5813,Z1894,Z1894⟩,⟨(R u113 Z2952 113),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3883⟩,⟨⟨Z677,Z5157,Z677,Z677⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6228 u82 82),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R (R Z3227 u94 94) u128 128),(R Z7443 u94 94),(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩,(R (R Z4262 u86 86) u91 91)⟩,⟨⟨Z1044,(R (R Z5409 u86 86) u120 120),Z1044,Z1044⟩,⟨(R u106 Z2391 106),(R (R Z6731 u68 68) u82 82),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3456,(R (R Z7802 u40 40) u104 104),Z3456,Z3456⟩,(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4882 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5584 u90 90) u120 120) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3760⟩,⟨⟨(R u65 Z434 65),(R (R Z5049 u76 76) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1933,(R Z5886 u82 82),Z1933,Z1933⟩,⟨(R u63 Z3031 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4036 u72 72)⟩,⟨⟨Z702,(R Z5185 u124 124),Z702,Z702⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6324 u40 40) u104 104),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3266 63),(R (R Z7585 u94 94) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R Z4318 u87 87) u91 91)⟩,⟨⟨Z1094,(R (R Z5430 u87 87) u90 90),Z1094,Z1094⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6782 u68 68) u94 94),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3501,(R (R Z4741 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4767 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1294,(R Z5477 u87 87),Z1294,Z1294⟩,⟨(R u113 Z2532 113),(R Z6884 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3589⟩,⟨⟨Z249,(R (R (R Z4939 u76 76) u86 86) u91 91),Z249,Z249⟩,⟨Z1773,Z5698,Z1773,Z1773⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z7071 u94 94),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,Z3829⟩,⟨⟨(R u15 Z518 15),(R Z5092 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1975,(R (R Z6076 u40 40) u104 104),Z1975,Z1975⟩,⟨(R u63 Z3140 63),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u79 Z750 79),(R (R Z5331 u86 86) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2352,(R (R Z6544 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3357,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3357,Z3357⟩,(R Z4420 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4812 u72 72) u87 87),Z35,Z35⟩,⟨Z1464,(R (R Z5517 u90 90) u91 91),Z1464,Z1464⟩,⟨(R u49 Z2549 49),(R (R Z6921 u83 83) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3661⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R (R Z4962 u76 76) u87 87),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1818,(R (R Z5786 u120 120) u124 124),Z1818,Z1818⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7126 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3864⟩,⟨⟨(R u15 Z630 15),(R Z5114 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 Z2115 106),Z6156,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3197,(R (R Z7349 u83 83) u94 94),Z3197,Z3197⟩,(R Z4138 u91 91)⟩,⟨⟨Z882,(R (R Z5379 u86 86) u120 120),Z882,Z882⟩,⟨(R u106 Z2379 106),(R (R Z6651 u40 40) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3418,(R (R Z7748 u40 40) u104 104),Z3418,Z3418⟩,Z4556⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4844 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1510,(R Z5558 u90 90),Z1510,Z1510⟩,⟨Z2664,Z6993,Z2664,Z2664⟩,Z3718⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5018 u76 76) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1900,Z5856,Z1900,Z1900⟩,⟨(R u113 Z2958 113),Z7168,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨Z684,(R Z5162 u120 120),Z684,Z684⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6252 u83 83) u94 94),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3235 63),(R (R Z7468 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4292 u86 86)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R Z5414 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2398,(R Z6739 u68 68),Z2398,Z2398⟩,⟨Z3463,(R (R Z7821 u40 40) u104 104),Z3463,Z3463⟩,Z4720⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4898 u72 72) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5615 u91 91) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z7033,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3764⟩,⟨⟨(R u65 Z447 65),(R Z5053 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1943,(R Z5959 u68 68),Z1943,Z1943⟩,⟨(R u127 Z3061 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4046 u72 72)⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z5189,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z2295,Z6348,Z2295,Z2295⟩,⟨(R u63 Z3272 63),Z7596,(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4350 u87 87)⟩,⟨⟨Z1141,(R (R (R Z5440 u87 87) u91 91) u120 120),Z1141,Z1141⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z6831 u68 68) u94 94),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3524,(R (R Z4746 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4790 u72 72) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1298,(R Z5484 u87 87),Z1298,Z1298⟩,⟨(R u113 Z2536 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3596⟩,⟨⟨Z262,(R (R Z4944 u76 76) u86 86),Z262,Z262⟩,⟨Z1789,Z5704,Z1789,Z1789⟩,⟨(R u63 Z2808 63),Z7078,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3837⟩,⟨⟨(R u15 Z531 15),(R (R Z5099 u87 87) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z2002 u40 40),(R Z6092 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3154 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4111 u76 76) u120 120)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5338 u86 86) u90 90) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2362,(R (R Z6604 u40 40) u104 104),Z2362,Z2362⟩,⟨Z3378,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3378,Z3378⟩,(R Z4456 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4817 u72 72) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1490,(R Z5528 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2573 113),Z6938,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3668⟩,⟨⟨(R u15 Z309 15),(R (R Z4967 u76 76) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1834,Z5792,Z1834,Z1834⟩,⟨(R u49 Z2920 49),Z7133,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩,⟨⟨(R u79 Z647 79),Z5128,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6184 u82 82),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3201,(R Z7412 u94 94),Z3201,Z3201⟩,(R Z4178 u120 120)⟩,⟨⟨(R Z888 u20 20),(R Z5385 u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2383,Z6712,Z2383,Z2383⟩,⟨Z3434,(R (R Z7753 u40 40) u104 104),Z3434,Z3434⟩,Z4576⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4859 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1520,(R (R Z5574 u90 90) u120 120),Z1520,Z1520⟩,⟨(R u49 Z2705 49),Z7000,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3733⟩,⟨⟨(R u1 Z408 1),(R Z5024 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1920,(R Z5864 u124 124),Z1920,Z1920⟩,⟨(R Z2989 u42 42),(R (R Z7184 u82 82) u83 83),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨Z690,(R Z5169 u120 120),Z690,Z690⟩,⟨(R u106 Z2182 106),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3244 63),Z7478,(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4300 u86 86)⟩,⟨⟨(R Z1075 u87 87),(R (R Z5421 u87 87) u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6746 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3488,(R (R Z7829 u40 40) u104 104),Z3488,Z3488⟩,(R Z4730 u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4903 u72 72) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1734 u42 42),(R (R Z5622 u91 91) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2757,(R Z7040 u82 82),Z2757,Z2757⟩,Z3773⟩,⟨⟨Z455,(R (R Z5073 u86 86) u87 87),Z455,Z455⟩,⟨Z1956,(R (R Z5988 u68 68) u94 94),Z1956,Z1956⟩,⟨(R Z3092 u44 44),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4059 u76 76) u86 86)⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5313 u86 86) u87 87) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2315,Z6448,Z2315,Z2315⟩,⟨Z3321,Z7629,Z3321,Z3321⟩,(R Z4366 u87 87)⟩,⟨⟨Z1235,(R Z5449 u87 87),Z1235,Z1235⟩,⟨(R u49 Z2515 49),(R Z6839 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3536,(R (R Z4750 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1308,(R Z5502 u87 87),Z1308,Z1308⟩,⟨Z2541,(R (R Z6906 u82 82) u94 94),Z2541,Z2541⟩,Z3632⟩,⟨⟨Z272,(R (R (R Z4949 u76 76) u86 86) u120 120),Z272,Z272⟩,⟨Z1801,(R Z5758 u120 120),Z1801,Z1801⟩,⟨(R u63 Z2824 63),(R (R Z7100 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3849⟩,⟨⟨Z567,(R Z5103 u90 90),Z567,Z567⟩,⟨(R Z2028 u104 104),Z6120,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3166 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4118 u76 76)⟩,⟨⟨(R u15 Z767 15),(R (R Z5346 u86 86) u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2369 u42 42),(R (R Z6632 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3394,(R Z7728 u94 94),Z3394,Z3394⟩,Z4474⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4822 u72 72) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5543 u90 90),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2597 49),Z6970,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3684⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4977 u76 76) u90 90) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1871,(R Z5808 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2932 49),Z7148,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩,⟨⟨(R u79 Z659 79),Z5148,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z2170 106),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3220,(R (R (R Z7437 u40 40) u94 94) u104 104),Z3220,Z3220⟩,Z4188⟩,⟨⟨(R Z941 u20 20),(R Z5389 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2387 106),(R (R Z6720 u68 68) u94 94),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3451,(R (R Z7781 u40 40) u104 104),Z3451,Z3451⟩,Z4608⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4872 u72 72),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5580 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z7014,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3749⟩,⟨⟨(R u1 Z421 1),(R Z5028 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1929,(R (R Z5869 u120 120) u124 124),Z1929,Z1929⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R (R Z7195 u40 40) u82 82) u104 104),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R Z4002 u72 72)⟩,⟨⟨Z694,(R Z5180 u120 120),Z694,Z694⟩,⟨(R Z2214 u44 44),(R Z6308 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3255 127),(R Z7578 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4310 u86 86)⟩,⟨⟨Z1084,(R (R Z5426 u87 87) u90 90),Z1084,Z1084⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6755 u68 68) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3495,Z7851,Z3495,Z3495⟩,(R (R (R Z4736 u72 72) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4909 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u106 Z1749 106),(R Z5670 u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2769,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2769,Z2769⟩,Z3799⟩,⟨⟨(R Z481 u42 42),(R Z5079 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1967,Z6032,Z1967,Z1967⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7246 u82 82) u94 94),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R (R Z4063 u76 76) u87 87)⟩,⟨⟨(R u15 Z731 15),(R (R Z5318 u86 86) u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2342,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2342,Z2342⟩,⟨Z3327,(R (R Z7694 u94 94) u116 116),Z3327,Z3327⟩,(R Z4376 u90 90)⟩,⟨⟨Z1254,(R Z5453 u87 87),Z1254,Z1254⟩,⟨(R u49 Z2524 49),(R Z6852 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3543,(R Z4756 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4764 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1285 u90 90) u91 91),(R (R Z5471 u87 87) u124 124),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R u113 Z2529 113),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3575⟩,⟨⟨(R u65 Z239 65),(R Z4920 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u106 Z1758 106),(R Z5678 u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2787,(R Z7052 u82 82),Z2787,Z2787⟩,Z3826⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5087 u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1972 u104 104),(R Z6060 u94 94),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z3128 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4084 u76 76)⟩,⟨⟨(R u15 Z741 15),(R (R Z5326 u86 86) u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2348,Z6540,Z2348,Z2348⟩,⟨Z3351,(R (R Z7709 u94 94) u116 116),Z3351,Z3351⟩,(R (R Z4410 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4809 u72 72) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1366 u28 28),(R (R Z5507 u87 87) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2546 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3641⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4956 u76 76) u87 87),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1814,(R Z5783 u120 120),Z1814,Z1814⟩,⟨Z2870,(R (R (R Z7121 u40 40) u94 94) u104 104),Z2870,Z2870⟩,Z3861⟩,⟨⟨Z618,(R Z5111 u90 90),Z618,Z618⟩,⟨(R Z2105 u42 42),(R (R Z6144 u40 40) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3194,(R (R Z7290 u82 82) u116 116),Z3194,Z3194⟩,(R Z4132 u87 87)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5359 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2376,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2376,Z2376⟩,⟨Z3412,(R (R Z7741 u40 40) u104 104),Z3412,Z3412⟩,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4834 u72 72) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1507,(R Z5554 u90 90),Z1507,Z1507⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6989 u94 94) u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3704⟩,⟨⟨Z354,(R (R Z4999 u76 76) u120 120),Z354,Z354⟩,⟨Z1896,(R (R Z5814 u120 120) u124 124),Z1896,Z1896⟩,⟨(R u113 Z2953 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3884⟩,⟨⟨Z679,Z5159,Z679,Z679⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6232 u82 82),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R (R Z3229 u94 94) u128 128),(R (R Z7446 u40 40) u104 104),(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩,(R Z4266 u86 86)⟩,⟨⟨Z1046,(R Z5411 u86 86),Z1046,Z1046⟩,⟨(R u106 Z2392 106),(R Z6733 u68 68),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3458,Z7813,Z3458,Z3458⟩,Z4706⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4893 u72 72),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5585 u90 90) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3761⟩,⟨⟨(R u65 Z437 65),(R Z5050 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1934,(R Z5890 u83 83),Z1934,Z1934⟩,⟨(R u63 Z3035 63),(R Z7217 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z715,Z5186,Z715,Z715⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6328,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3267 63),(R Z7586 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4322 u87 87)⟩,⟨⟨Z1095,(R (R Z5433 u87 87) u91 91),Z1095,Z1095⟩,⟨(R Z2477 u44 44),(R (R (R Z6786 u40 40) u68 68) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3505,(R (R Z4742 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4784 u72 72) u86 86) u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1295,(R (R Z5478 u87 87) u120 120),Z1295,Z1295⟩,⟨(R u113 Z2533 113),Z6888,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3591⟩,⟨⟨Z256,(R (R Z4940 u76 76) u86 86),Z256,Z256⟩,⟨Z1782,(R Z5699 u120 120),Z1782,Z1782⟩,⟨(R (R Z2803 u86 86) u120 120),Z7072,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,Z3830⟩,⟨⟨(R u15 Z519 15),(R Z5093 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1976 u104 104),Z6080,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z3151 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4108 u76 76)⟩,⟨⟨(R u79 Z751 79),(R (R Z5334 u86 86) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2356,Z6564,Z2356,Z2356⟩,⟨Z3359,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3359,Z3359⟩,(R Z4422 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4813 u72 72) u90 90) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1467,(R (R (R Z5518 u90 90) u91 91) u120 120),Z1467,Z1467⟩,⟨(R u49 Z2550 49),(R Z6928 u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3663⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4963 u76 76) u87 87) u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1821,(R Z5787 u120 120),Z1821,Z1821⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7127 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3866⟩,⟨⟨(R u15 Z634 15),(R Z5117 u91 91),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z2116 106),Z6168,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3198,(R (R Z7351 u83 83) u94 94),Z3198,Z3198⟩,Z4142⟩,⟨⟨(R Z885 u20 20),(R (R Z5380 u86 86) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 Z2380 106),(R (R Z6652 u40 40) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3420,(R (R Z7750 u40 40) u104 104),Z3420,Z3420⟩,Z4560⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4845 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1517,(R Z5562 u90 90),Z1517,Z1517⟩,⟨(R Z2670 u20 20),(R (R Z6994 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3719⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5019 u76 76) u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1901,(R Z5857 u120 120),Z1901,Z1901⟩,⟨Z2965,(R (R Z7173 u82 82) u83 83),Z2965,Z2965⟩,(R Z3980 u72 72)⟩,⟨⟨Z685,(R Z5163 u124 124),Z685,Z685⟩,⟨(R u106 Z2179 106),(R Z6256 u83 83),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3237 63),(R (R Z7470 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4294 u86 86)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R (R (R Z5415 u86 86) u120 120) u124 124),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2401,(R Z6740 u68 68),Z2401,Z2401⟩,⟨Z3464,(R (R Z7822 u40 40) u104 104),Z3464,Z3464⟩,(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4899 u72 72) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5616 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7035 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3765⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5054 u76 76) u120 120) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1944,(R (R Z5961 u68 68) u82 82),Z1944,Z1944⟩,⟨(R (R Z3068 u91 91) u124 124),(R Z7226 u82 82),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,(R Z4052 u76 76)⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R (R Z5190 u120 120) u124 124),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z2300,(R Z6407 u94 94),Z2300,Z2300⟩,⟨Z3317,Z7611,Z3317,Z3317⟩,(R Z4356 u87 87)⟩,⟨⟨Z1148,(R (R Z5442 u87 87) u91 91),Z1148,Z1148⟩,⟨(R u49 Z2509 49),(R (R (R (R Z6832 u40 40) u68 68) u94 94) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3525,(R (R Z4747 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4795 u72 72) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1305,(R Z5487 u87 87),Z1305,Z1305⟩,⟨(R u113 Z2537 113),Z6897,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3602⟩,⟨⟨Z263,(R (R Z4946 u76 76) u86 86),Z263,Z263⟩,⟨Z1796,(R Z5706 u120 120),Z1796,Z1796⟩,⟨(R u63 Z2811 63),Z7081,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3842⟩,⟨⟨(R u79 Z551 79),(R (R Z5100 u87 87) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z2024 u104 104),Z6100,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3162 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4112 u76 76) u120 120)⟩,⟨⟨(R u15 Z762 15),(R (R Z5339 u86 86) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2363,Z6608,Z2363,Z2363⟩,⟨Z3380,(R (R Z7720 u94 94) u116 116),Z3380,Z3380⟩,(R (R Z4458 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4818 u72 72) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1491,(R (R Z5530 u90 90) u124 124),Z1491,Z1491⟩,⟨(R u113 Z2575 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3670⟩,⟨⟨(R u15 Z315 15),(R (R Z4970 u76 76) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5802,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2921 49),Z7135,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3876⟩,⟨⟨(R u79 Z648 79),Z5129,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z6192 u82 82) u94 94),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3203,Z7415,Z3203,Z3203⟩,(R Z4180 u120 120)⟩,⟨⟨Z889,(R Z5386 u86 86),Z889,Z889⟩,⟨Z2384,(R Z6713 u68 68),Z2384,Z2384⟩,⟨Z3436,Z7764,Z3436,Z3436⟩,(R Z4580 u120 120)⟩⟩,⟨⟨⟨Z113,(R (R Z4865 u72 72) u120 120),Z113,Z113⟩,⟨(R Z1522 u32 32),(R Z5577 u90 90),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2706 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3742⟩,⟨⟨(R u1 Z411 1),(R Z5025 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1922,Z5865,Z1922,Z1922⟩,⟨(R Z2990 u42 42),(R (R Z7191 u82 82) u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R (R Z3995 u72 72) u90 90)⟩,⟨⟨Z691,Z5171,Z691,Z691⟩,⟨(R u106 Z2187 106),(R Z6272 u83 83),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3247 63),Z7484,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4302 u86 86) u120 120)⟩,⟨⟨Z1081,(R (R Z5422 u87 87) u90 90),Z1081,Z1081⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6749 u68 68) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3489,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3489,Z3489⟩,(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4905 u76 76) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1735,(R (R Z5623 u91 91) u124 124),Z1735,Z1735⟩,⟨Z2766,(R (R Z7042 u82 82) u94 94),Z2766,Z2766⟩,Z3774⟩,⟨⟨Z459,(R (R Z5074 u86 86) u90 90),Z459,Z459⟩,⟨Z1957,(R Z5992 u68 68),Z1957,Z1957⟩,⟨(R Z3093 u28 28),(R (R Z7242 u82 82) u94 94),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5314 u86 86) u87 87) u91 91),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2318,(R Z6496 u94 94),Z2318,Z2318⟩,⟨Z3324,(R Z7689 u94 94),Z3324,Z3324⟩,(R Z4368 u87 87)⟩,⟨⟨Z1236,(R Z5450 u87 87),Z1236,Z1236⟩,⟨(R u49 Z2516 49),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3538,(R (R Z4752 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4801 u72 72) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1311 u28 28),(R (R Z5503 u87 87) u120 120),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u49 Z2542 49),(R Z6907 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3633⟩,⟨⟨Z282,(R (R (R Z4950 u76 76) u86 86) u124 124),Z282,Z282⟩,⟨Z1808,Z5760,Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R Z7104 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩,⟨⟨Z576,(R Z5105 u90 90),Z576,Z576⟩,⟨Z2029,(R Z6128 u94 94),Z2029,Z2029⟩,⟨Z3177,(R Z7281 u82 82),Z3177,Z3177⟩,(R Z4120 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5348 u86 86) u91 91),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2370 u42 42),(R (R Z6637 u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3395,(R Z7729 u94 94),Z3395,Z3395⟩,Z4478⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5546 u90 90),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2598 49),(R Z6982 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3688⟩,⟨⟨Z323,(R (R Z4982 u76 76) u91 91),Z323,Z323⟩,⟨Z1879,(R Z5809 u124 124),Z1879,Z1879⟩,⟨Z2935,Z7150,Z2935,Z2935⟩,Z3880⟩,⟨⟨(R u79 Z660 79),(R Z5154 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z2171 106),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3224 u128 128),(R Z7440 u94 94),(R Z3224 u128 128),(R Z3224 u128 128)⟩,(R (R Z4254 u86 86) u87 87)⟩,⟨⟨Z1023,(R Z5404 u86 86),Z1023,Z1023⟩,⟨Z2388,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2388,Z2388⟩,⟨Z3452,(R (R Z7797 u40 40) u104 104),Z3452,Z3452⟩,Z4680⟩⟩,⟨⟨⟨Z152,(R (R Z4873 u72 72) u120 120),Z152,Z152⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5581 u90 90) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3756⟩,⟨⟨(R u1 Z424 1),(R (R Z5033 u76 76) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1930,(R Z5870 u120 120),Z1930,Z1930⟩,⟨(R u63 Z3023 63),(R Z7196 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4012 u72 72)⟩,⟨⟨Z695,Z5182,Z695,Z695⟩,⟨(R u108 Z2217 108),Z6312,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3257 127),(R Z7580 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4312 u86 86)⟩,⟨⟨Z1085,(R (R Z5427 u87 87) u90 90),Z1085,Z1085⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3496,(R Z7852 u116 116),Z3496,Z3496⟩,(R (R (R Z4737 u72 72) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4912 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u106 Z1752 106),Z5671,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2773,(R Z7047 u82 82),Z2773,Z2773⟩,Z3810⟩,⟨⟨(R Z483 u42 42),(R Z5083 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1968,(R Z6036 u82 82),Z1968,Z1968⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7247 u82 82) u94 94),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R (R Z4064 u76 76) u87 87)⟩,⟨⟨(R u15 Z732 15),(R (R Z5321 u86 86) u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2343,(R Z6512 u94 94),Z2343,Z2343⟩,⟨Z3335,(R Z7695 u94 94),Z3335,Z3335⟩,(R Z4384 u90 90)⟩,⟨⟨Z1259,(R Z5464 u87 87),Z1259,Z1259⟩,⟨(R u113 Z2525 113),(R Z6854 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3553,(R Z4759 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19123 ok19123)
