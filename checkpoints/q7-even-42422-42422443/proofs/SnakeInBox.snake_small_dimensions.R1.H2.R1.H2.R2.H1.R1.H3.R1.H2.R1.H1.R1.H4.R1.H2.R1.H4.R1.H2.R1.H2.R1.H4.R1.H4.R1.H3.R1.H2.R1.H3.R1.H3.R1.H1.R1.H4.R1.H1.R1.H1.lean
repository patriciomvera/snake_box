import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s34883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 8707628891700623392780) (lf 57349)) (node (lf 1466531) (lf 100065222246416) (lf 7969876248729490063420) (lf 1466531)) (node (lf 1646665) (lf 7084387493895012302902) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 14965735462) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 3285391) (lf 7748434233061047418900) (lf 13624254603)) (node (lf 63225878470707) (lf 900825483422728216) (lf 63225878470707) (lf 63225878470707)) (node (lf 7583948877) (lf 1117002666804346952) (lf 7583948877) (lf 7583948877)) (node (lf 139104664576181) (lf 882810542942093372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 138549404860440) (lf 103358120001572) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 105563585773596) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 122604941836296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 1099000918718709842) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 1116994973108994106) (lf 882798990016839722) (lf 85837127663781805736280084)) (node (lf 864795044787683484) (lf 688172) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 942181) (lf 860280997248581652) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 118753161838600) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3473729) (lf 7969840193544191967244) (lf 1335435)) (node (lf 58827831894059) (lf 138548129792016) (lf 8707773037675025088580) (lf 58827831894059)) (node (lf 50033081294923) (lf 1116992771199696950) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 93464864161834) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 7969840197942238478356) (lf 81000834017453136196747268)) (node (lf 1482805) (lf 13825064984) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 138546787287116) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 891820484734795844) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966516703378) (lf 98966985670700) (lf 909834881834975268) (lf 98966516703378)) (node (lf 67623924883483) (lf 810743593928343596) (lf 67623924883483) (lf 67623924883483)) (node (lf 16644776150) (lf 108858027065352) (lf 16644776150) (lf 16644776150)) (node (lf 139104127525053) (lf 666609712007053320) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572181645) (lf 131952334995532) (lf 8707836073776157229098) (lf 121506572181645)) (node (lf 70922862534689) (lf 100067235512366) (lf 70922862534689) (lf 70922862534689)) (node (lf 7852630117) (lf 909808494965243924) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 1062957271447273480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 7969939272735994298380) (lf 10000375941)) (node (lf 59927477723179) (lf 109955994976280) (lf 8707854103567829532742) (lf 59927477723179)) (node (lf 6241755211) (lf 9298023806540972556346) (lf 6241755211) (lf 6241755211)) (node (lf 2105585) (lf 122607492333618) (lf 2105585) (lf 2105585))) (node (node (lf 9731956875) (lf 3506559) (lf 8707809040083765051412) (lf 9731956875)) (node (lf 64325255864341) (lf 819740897712635932) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045651) (lf 14630469716) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554777) (lf 1062972120760156228) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 31337759285257) (lf 131952334995500) (lf 1099008059235991588) (lf 31337759285257)) (node (lf 35738222026781) (lf 900819985864507436) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 860268902083624972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 972858889278226440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 14631329882) (lf 9002983983354093436978) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 7084369478396991160372) (lf 1630403) (lf 1630403)) (node (lf 16175128777) (lf 1099000914557960212) (lf 16175128777) (lf 16175128777)) (node (lf 3440925) (lf 7231790286609372577804) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9739988966106397196292) (lf 3211609) (lf 1098959680723779604) (lf 9739988966106397196292)) (node (lf 131403384971407) (lf 12080021528) (lf 9003002018643323879512) (lf 131403384971407)) (node (lf 51132458639373) (lf 9150485886046581620800) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224480056519836713138) (lf 107764957872184) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87970662170764) (lf 963859940119330832) (lf 93462246801444) (lf 87970662170764)) (node (lf 31339772796951) (lf 7379508363183486566428) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587207) (lf 9298276037806919712880) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 990902975072010314) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 100066497495094) (lf 1062952873400696870) (lf 12550643867)) (node (lf 68723570810909) (lf 1080969471201902636) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766813) (lf 945860934504169484) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 93462246801416) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1318945) (lf 79169937670160) (lf 972886377069330488) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 9298023803242437673012) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 122609103093796) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 1062926485121433612) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3211577) (lf 8707664920497642422284) (lf 155655)) (node (lf 10773348927598900822020) (lf 9150449830861283524624) (lf 7969885255928744820796) (lf 10773348927598900822020)) (node (lf 5973286983) (lf 9150422830154240180278) (lf 5973286983) (lf 5973286983)) (node (lf 139104396091627) (lf 108864469516326) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624369291) (lf 3457393) (lf 882786895388934164) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 12885426200) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7583948817) (lf 8043744296414825070664) (lf 7583948817) (lf 7583948817)) (node (lf 136355885498548) (lf 945860937725395004) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 46731190542357) (lf 837759151358033948) (lf 118753161838628) (lf 46731190542357)) (node (lf 35737953542169) (lf 109961632350236) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 14965571592) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067245789) (lf 1062968266563772504) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 12886237248) (lf 7231970447087142141994) (lf 86322065875085)) (node (lf 1135011022429913244) (lf 14362001452) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 942187) (lf 105013293023252) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 882808885621522440) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7305793435686459179020) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 819740897712504856) (lf 8707809066472044118084) (lf 129205167055019)) (node (lf 99740291233316286277107722) (lf 1116992771199762486) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 882798991828877354) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3187075) (lf 7453367392674450538516) (lf 702640716170477700)) (node (lf 64325255864371) (lf 136347495596056) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953375891) (lf 16643981388) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 1004413780731969604) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 100060054863916) (lf 1062957271447273508) (lf 1237015)) (node (lf 103916399648923) (lf 95663149137964) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278219) (lf 115455096930312) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513899808129212) (lf 846753699786227720) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117288054694580748428) (lf 13826023502) (lf 846774590507515954) (lf 8117288054694580748428)) (node (lf 11806492703664705601568) (lf 9150449847353957941294) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 1004418175557320724) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 972892974139195400) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3244369) (lf 9002983962463372509196) (lf 1105927)) (node (lf 59926403915789) (lf 360472) (lf 8117540281008563880010) (lf 59926403915789)) (node (lf 59928551710789) (lf 1135009369000869946) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986896947) (lf 882803389875388466) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222795) (lf 1335363) (lf 9002983966861419020308) (lf 11745222795)) (node (lf 64324987297813) (lf 85767007600668) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 1135039055815114836) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114393) (lf 945864779774967878) (lf 16712114393) (lf 16712114393))) (node (node (lf 48932092846089) (lf 107214061338670) (lf 882798990016725030) (lf 48932092846089)) (node (lf 68723570860085) (lf 1116992771199516716) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 105012756004876) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105567) (lf 93461307228168) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 16107462768) (lf 909830483788398648) (lf 1564833)) (node (lf 46734412161093) (lf 9150404814656219037748) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081609) (lf 122606955348004) (lf 16712081609) (lf 16712081609)) (node (lf 3359007) (lf 8707529812508821061644) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205143287027277830) (lf 3539291) (lf 972858889278373908) (lf 9740205143287027277830)) (node (lf 1974447) (lf 864791188308672536) (lf 1974447) (lf 1974447)) (node (lf 5302214727) (lf 1135012667535753280) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867093) (lf 115461539381304) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422740499) (lf 1080953530431176720) (lf 972870983906312228) (lf 3422740499)) (node (lf 30239992635415) (lf 6863008536317934354460) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415315) (lf 12818571302) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846119099) (lf 1098989367538212938) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 13087719478) (lf 1098986069003108390) (lf 12550627467)) (node (lf 95509714816837451367415836) (lf 13422362668) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 138553297944732) (lf 972854491702034444) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 945849385739436040) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214797329) (lf 1116971880478343184) (lf 972892974139195448) (lf 2214797329)) (node (lf 118211393167559) (lf 9298059832039456702516) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 122610042732580) (lf 16040943819) (lf 16040943819)) (node (lf 3195179) (lf 846753699786440716) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 909804095509299212) (lf 1106053)) (node (lf 56628003266567) (lf 113259361976336) (lf 9002956967253887303740) (lf 56628003266567)) (node (lf 4899512329) (lf 7600923349557583544374) (lf 4899512329) (lf 4899512329)) (node (lf 16913375466) (lf 120959097602086) (lf 16913375466) (lf 16913375466))) (node (node (lf 24740957921293) (lf 3228021) (lf 972858889278521364) (lf 24740957921293)) (node (lf 133603213615283) (lf 109956263641112) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583899665) (lf 136352864600136) (lf 7583899665) (lf 7583899665)) (node (lf 8121147479) (lf 990895278490615868) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840616371656237074) (lf 107212853379100) (lf 882808885621522468) (lf 83418980840616371656237074)) (node (lf 11511308769138242404404) (lf 1080949679992766492) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 66526426865737) (lf 12818251784) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304224719085) (lf 1099000919121363032) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730843) (lf 1135012670153392192) (lf 8707709972986590625834) (lf 121508719730843)) (node (lf 516155) (lf 16912449580) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 846758100181942292) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 972880879511109640) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 8117450174931155845132) (lf 2483101701)) (node (lf 1053944579064422562) (lf 10469212184) (lf 9002983993249698086980) (lf 1053944579064422562)) (node (lf 129206509461643) (lf 131953610063926) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211053) (lf 972882534281707562) (lf 7584211053) (lf 7584211053))) (node (node (lf 85771370446980) (lf 3416479) (lf 8707745989688981749780) (lf 85771370446980)) (node (lf 29140480991253) (lf 1135024762163740696) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089988771729391762) (lf 13825114190) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 972885284470063172) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642899) (lf 10939367468) (lf 1062960569982205988) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 864790088797028396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439179) (lf 120959097602056) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 990868890009567240) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615890572) (lf 1335380) (lf 1098976173398360114) (lf 8117414157133615890572)) (node (lf 17248559265) (lf 981880382318870574) (lf 17248559265) (lf 17248559265)) (node (lf 7986798631) (lf 990896931314827284) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 1062968266563715080) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3277139) (lf 801722100888141844) (lf 2617434119)) (node (lf 1433647) (lf 864786790262095896) (lf 9003002010946742485066) (lf 1433647)) (node (lf 59928551710733) (lf 1135009369000935482) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 972882534818578482) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 810737552788455440) (lf 93461307244580) (lf 13892968591)) (node (lf 134702859460757) (lf 1134992876326191132) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 136353804124246) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615707) (lf 990900776048754758) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210760) (lf 864790088998453300) (lf 1098976173398310950) (lf 84628054252200188107210760)) (node (lf 35738221977645) (lf 102260219002924) (lf 35738221977645) (lf 35738221977645)) (node (lf 51133398229021) (lf 105012756152332) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 107756703219720) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 16912769148) (lf 1098981670956531768) (lf 1564827)) (node (lf 97926681079912863791333380) (lf 102266661453876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355549855944) (lf 14965735460) (lf 136355549855944) (lf 136355549855944)) (node (lf 3522847) (lf 801717702841630732) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1812045835) (lf 3514795) (lf 6936741465019331723284) (lf 1812045835)) (node (lf 1974417) (lf 100061195714584) (lf 1974417) (lf 1974417)) (node (lf 131405532717199) (lf 1116998268757901376) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329300533) (lf 120959097602104) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10403094675) (lf 10939105304) (lf 97860293378084) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 9150404801462079504412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 105015977697340) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926889558077) (lf 990907379560972370) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51129237069845) (lf 864793393975787578) (lf 1098997064119549990) (lf 51129237069845)) (node (lf 139101174472891) (lf 117653516156972) (lf 139101174472891) (lf 139101174472891)) (node (lf 778331) (lf 1062954524816015372) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 882803388063301640) (lf 17249050865) (lf 17249050865))) (node (node (lf 12953329821) (lf 927820693310373904) (lf 1062968266563715128) (lf 12953329821)) (node (lf 118210990497927) (lf 927840484922605620) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 129757338239012) (lf 15772246187) (lf 15772246187)) (node (lf 3457325) (lf 6567806579146423091212) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1062926485121597452) (lf 1597573)) (node (lf 10847144912192639614982) (lf 117657408552976) (lf 9003074060844199149628) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 9150449851752004452406) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 134148203995174) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 7231970434992514236436) (lf 80999653353768227677749252)) (node (lf 8929061901273753084066) (lf 1117002666804314136) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033618231379) (lf 119852807913548) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 1098983325056270396) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626131) (lf 1080953531236483100) (lf 972880879511109668) (lf 99516339626131)) (node (lf 33539064487979) (lf 136349911810076) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691760790363645214744) (lf 107764957872136) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304224653501) (lf 1098999268176199772) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 13423370312) (lf 9002893906963499352106) (lf 103914654638221)) (node (lf 1564859) (lf 810743596075876398) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 1004410478975811604) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 891820483057057800) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 7969903243938975268876) (lf 4630618117)) (node (lf 33538124898341) (lf 98959536521240) (lf 8707773038774536716358) (lf 33538124898341)) (node (lf 1053955576127045770) (lf 864793388137316410) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974511) (lf 1062972119015325738) (lf 1974511) (lf 1974511))) (node (node (lf 5301739535) (lf 3383707) (lf 8707773011286746021908) (lf 5301739535)) (node (lf 33538930286613) (lf 16912449560) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369477) (lf 136353267253326) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466033208) (lf 990899676537126980) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 963870385950048390) (lf 117658683621420) (lf 990910671452045348) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 12080021548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 129749620613128) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007711) (lf 81367618715656) (lf 1007711) (lf 1007711))) (node (node (lf 221207) (lf 138551552344148) (lf 9002893911361545863218) (lf 221207)) (node (lf 581699) (lf 131953073193006) (lf 581699) (lf 581699)) (node (lf 1892551) (lf 1062930883168428052) (lf 1892551) (lf 1892551)) (node (lf 3424537) (lf 666609713080860684) (lf 3424537) (lf 3424537)))) (node (node (node (lf 108861718642823) (lf 3424599) (lf 945837291111481364) (lf 108861718642823)) (node (lf 11142328850567594819598) (lf 837768490630152216) (lf 9002984000946279481426) (lf 11142328850567594819598)) (node (lf 7315628109) (lf 136351925076026) (lf 7315628109) (lf 7315628109)) (node (lf 16577880243) (lf 1062954527366152242) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 878307490117713936) (lf 118753161691172) (lf 1140957193)) (node (lf 1098981675319574676) (lf 95667980976156) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51132995510293) (lf 138553095848026) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 1004418179181199434) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 1080962877555081268) (lf 120952453529638) (lf 3959644179)) (node (lf 68723839311917) (lf 900825483422728236) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718556701) (lf 882782499154460684) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 129749620129800) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 1135043456478969976) (lf 972885277557686328) (lf 1826967)) (node (lf 109964384813188) (lf 864790090139303988) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315742763) (lf 107758515421220) (lf 7315742763) (lf 7315742763)) (node (lf 3260709) (lf 891789696731217932) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033517067) (lf 3178861) (lf 9002776801278559600660) (lf 5033517067)) (node (lf 32439284441139) (lf 864793387331960856) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998050958) (lf 136352327729216) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434528969722038816768052) (lf 129757338239032) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161207443) (lf 10939432984) (lf 972875381952888868) (lf 14161207443)) (node (lf 1107989974220161174) (lf 7379562406379015110684) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571270) (lf 120959097626716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68726792364093) (lf 1062964968028889170) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 107214866645050) (lf 6936777505910978658346) (lf 51131384569877)) (node (lf 106115557138589) (lf 138546787221548) (lf 106115557138589) (lf 106115557138589)) (node (lf 1827031) (lf 1098955282677751820) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 107756703383560) (lf 17248952513) (lf 17248952513))) (node (node (lf 319523) (lf 810727103401459728) (lf 1099008059235991608) (lf 319523)) (node (lf 7896134315035445444742) (lf 117659824472116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722662957) (lf 105014769303590) (lf 62129722662957) (lf 62129722662957)) (node (lf 3506479) (lf 7305676342096147333132) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 9002776796880513089548) (lf 90117)) (node (lf 10773132750418740527108) (lf 9150404794865009737744) (lf 8117450201319434911804) (lf 10773132750418740527108)) (node (lf 4899528773) (lf 837769591349788726) (lf 4899528773) (lf 4899528773)) (node (lf 110016824881924623630630956) (lf 105015977410598) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476787339) (lf 3375473) (lf 7969795161945964691476) (lf 11476787339)) (node (lf 92484965266054652776169490) (lf 105558217064472) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5302231057) (lf 113263120072776) (lf 5302231057) (lf 5302231057)) (node (lf 139104933028021) (lf 882808887433527356) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 89620667007004) (lf 107756703383588) (lf 1220629)) (node (lf 35737953558553) (lf 9150449837458353291292) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 105013292728328) (lf 1777753) (lf 1777753)) (node (lf 114852565098911132447113276) (lf 990910678095855704) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736280076) (lf 1135009371618508858) (lf 972870983906426922) (lf 85837127663781805736280076)) (node (lf 1135012671898730676) (lf 131948912214060) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 827459) (lf 860285395295158292) (lf 827459) (lf 827459)) (node (lf 3219847) (lf 120952453529608) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3506497) (lf 8117414146134136815628) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 9150666003643397701648) (lf 9002920942854914785348) (lf 90067113590792198824411146)) (node (lf 99740291233317385855918146) (lf 113261912113206) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943823) (lf 122606955462698) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136398098436) (lf 3473785) (lf 8117414150532183326740) (lf 81000834017453136398098436)) (node (lf 33538930286643) (lf 1117005965339246616) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020455122562727954) (lf 14362001484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 1004411581708681284) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966046916740) (lf 98960543219756) (lf 945863679390810148) (lf 98966046916740)) (node (lf 94905178124558541550665754) (lf 819750793317302316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136354006221000) (lf 122608834625544) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445872513900345131228) (lf 76968229961736) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730837) (lf 138551552344140) (lf 8707854088174666743850) (lf 121508719730837)) (node (lf 11806208975238779568160) (lf 9150404811357684154414) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 1004413777510744084) (lf 7315693637) (lf 7315693637)) (node (lf 3260685) (lf 1098986069003108360) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 9002956940865608237068) (lf 13221601413)) (node (lf 59926403964941) (lf 5100634136) (lf 9003002008747719229510) (lf 59926403964941)) (node (lf 7315497035) (lf 109963645616186) (lf 7315497035) (lf 7315497035)) (node (lf 1990771) (lf 860290894866645042) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 3539327) (lf 9002956945263654748180) (lf 9731956871)) (node (lf 33538661720085) (lf 837755296490553372) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995624981) (lf 16107044948) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130777) (lf 1098986074036666436) (lf 16712130777) (lf 16712130777))) (node (node (lf 48929945329673) (lf 136350381572140) (lf 801734195516096550) (lf 48929945329673)) (node (lf 68723839311931) (lf 100061195714604) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029609626) (lf 666609717040283660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 990873288056143880) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 1080983768276009050) (lf 9003001997752602951730) (lf 1319067)) (node (lf 1663171) (lf 7379517383576880857140) (lf 1663171) (lf 1663171)) (node (lf 1974503) (lf 12818104356) (lf 1974503) (lf 1974503)) (node (lf 3473693) (lf 7453151215494289850380) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 81367618863124) (lf 79791760533807327459983364)) (node (lf 1071961176664260750) (lf 1080962874132037656) (lf 9003074076237361938520) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 9298059838636526469184) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 122608700391480) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 981874338628845584) (lf 846770192460890148) (lf 1204243)) (node (lf 65424767508531) (lf 98966515908636) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151126) (lf 12818571272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315707) (lf 1004423676739420234) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 107214598209590) (lf 1098981670956531750) (lf 14698127515)) (node (lf 68723570745373) (lf 1116998268757737516) (lf 68723570745373) (lf 68723570745373)) (node (lf 16913244378) (lf 945832893937762316) (lf 16913244378) (lf 16913244378)) (node (lf 8658067577) (lf 846770192460890120) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830105) (lf 927820693310210064) (lf 972888576092618808) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 900818886621462580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846266603) (lf 115461539381284) (lf 16846266603) (lf 16846266603)) (node (lf 3309863) (lf 1098955282677268492) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3277113) (lf 9002812825677532119052) (lf 548871)) (node (lf 88255274414894044026257412) (lf 109960827043856) (lf 8117477222917199183932) (lf 88255274414894044026257412)) (node (lf 4899528713) (lf 9297996782744185028662) (lf 4899528713) (lf 4899528713)) (node (lf 138554573168874) (lf 111063492804646) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13624500363) (lf 3482023) (lf 891794094777892884) (lf 13624500363)) (node (lf 102816619602099) (lf 1080969471201902616) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583932489) (lf 117661166649416) (lf 7583932489) (lf 7583932489)) (node (lf 138554908754100) (lf 1004418178241675324) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 46732801155093) (lf 864780749122306076) (lf 120952453529636) (lf 46732801155093)) (node (lf 66524816023605) (lf 10469605404) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882121) (lf 12818104328) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105067245757) (lf 1062972122102333528) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572230805) (lf 13087801408) (lf 7748479281151949111338) (lf 121506572230805)) (node (lf 1135012671898681500) (lf 14630469676) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 106994141370981130044981282) (lf 81370236256276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 891816085010481160) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3195205) (lf 7453367388276404027404) (lf 1089541)) (node (lf 129204361715851) (lf 864776894657298456) (lf 9002956971651933814852) (lf 129204361715851)) (node (lf 99740291233317385788735498) (lf 1135007169977679926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 1004413778987139114) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 3219847) (lf 7748515297854340235284) (lf 702640716170477700)) (node (lf 33538661834789) (lf 138546787287064) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605092909203) (lf 16912449612) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 945863686705791044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 102265520603180) (lf 1098986069003108388) (lf 3691192343)) (node (lf 138001394393267) (lf 11677319212) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694859) (lf 118760074313736) (lf 67626072694859) (lf 67626072694859)) (node (lf 9335178535360133824700) (lf 882782497342062600) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939732) (lf 1135020368882270286) (lf 882803388063350834) (lf 8117414157133615939732)) (node (lf 11806492703664705568800) (lf 7600959373956556062766) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 972882532805312532) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 990907372917112840) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3342673) (lf 8707854071681992327180) (lf 2617319431)) (node (lf 59927477723149) (lf 136347495268376) (lf 8707836091368343273546) (lf 59927477723149)) (node (lf 42336231399437) (lf 113262180548666) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255332403) (lf 909832140035276850) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 89619861536784) (lf 8707854076080038838292) (lf 13892706443)) (node (lf 103915996995733) (lf 85767544471580) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133264076869) (lf 119861129461846) (lf 51133264076869) (lf 51133264076869)) (node (lf 17249018073) (lf 972886383981690950) (lf 17249018073) (lf 17249018073))) (node (node (lf 84626873552489231146975240) (lf 11678277678) (lf 891806189405683750) (lf 84626873552489231146975240)) (node (lf 33539064438813) (lf 864793387331960876) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605909) (lf 765688908842614796) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 97859890610184) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 16107724912) (lf 945859281344233528) (lf 1826977)) (node (lf 55531042086981) (lf 7084387492795500675124) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040049) (lf 105015306240036) (lf 2040049) (lf 2040049)) (node (lf 3408159) (lf 9002677717688710758412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205143287027277828) (lf 3244381) (lf 1098959680723795988) (lf 9740205143287027277828)) (node (lf 16174669969) (lf 900819985864507416) (lf 16174669969) (lf 16174669969)) (node (lf 5302214671) (lf 113262583201856) (lf 5302214671) (lf 5302214671)) (node (lf 68727597867061) (lf 122609640030264) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422773267) (lf 1116982327450206224) (lf 990885382684229668) (lf 3422773267)) (node (lf 65424633258023) (lf 7084369465202851627036) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 105014769737770) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 972892981051457618) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 1080963977066709046) (lf 1062958370958917670) (lf 14698111115)) (node (lf 95509714830349899516968988) (lf 1117002666804314156) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 138553297944732) (lf 1004421473555382284) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034753) (lf 972870983906312200) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346521) (lf 85771570872336) (lf 990907372917112888) (lf 4362346521)) (node (lf 127007486189767) (lf 98961684267060) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943787) (lf 120959097602084) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 882782497342275596) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 945832893065134092) (lf 1138821)) (node (lf 56628540137479) (lf 9150512881256066826256) (lf 8707836083671761879100) (lf 56628540137479)) (node (lf 48933166948361) (lf 864791189650931766) (lf 48933166948361) (lf 48933166948361)) (node (lf 16913400045) (lf 122610311200806) (lf 16913400045) (lf 16913400045))) (node (node (lf 42333143965709) (lf 3277173) (lf 990873288056438804) (lf 42333143965709)) (node (lf 133603213631667) (lf 109956800512024) (lf 133603213631667) (lf 133603213631667)) (node (lf 1513271052682756168) (lf 138551887888456) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 8121147447) (lf 1004423675799896124) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840614172431630340) (lf 10940022812) (lf 891816085010481188) (lf 83418980840614172431630340)) (node (lf 11511308765289750364184) (lf 117658213859356) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 48933972287513) (lf 14965735432) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224719069) (lf 1062970471157170268) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521223348365) (lf 109962102145096) (lf 9002857878166480322602) (lf 88521223348365)) (node (lf 516151) (lf 1117024657037197356) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1004406080929234964) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 990895278289027080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 8707745985290935238668) (lf 4630585349)) (node (lf 1053937981793255562) (lf 1080949679992307736) (lf 8707854102468317904964) (lf 1053937981793255562)) (node (lf 129207314768011) (lf 136351656640566) (lf 129207314768011) (lf 129207314768011)) (node (lf 8657969261) (lf 972870984376451114) (lf 8657969261) (lf 8657969261))) (node (node (lf 85771571798148) (lf 3441021) (lf 9002893894868871446548) (lf 85771571798148)) (node (lf 64324987412517) (lf 14630469656) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970752647314) (lf 117661569302606) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515480) (lf 972885278027612228) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12282159239) (lf 5100822572) (lf 972892974139195428) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 900818886352863276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139091) (lf 120952655151112) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 1062926485121237000) (lf 1056879) (lf 1056879))) (node (node (lf 270363) (lf 1597524) (lf 7969840214434912895026) (lf 270363)) (node (lf 1153027620231151776) (lf 11677630510) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 990873288258060308) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 1098997064119549960) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 81367618846740) (lf 4765048839)) (node (lf 25841409253391) (lf 11677319192) (lf 9003074068540780544074) (lf 25841409253391)) (node (lf 6241755205) (lf 117660227125306) (lf 6241755205) (lf 6241755205)) (node (lf 16443662547) (lf 972875382422962226) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 819744752043212816) (lf 97859890626596) (lf 7600842263877932630150)) (node (lf 103366241173652) (lf 6641611578635998052380) (lf 103366241173652) (lf 103366241173652)) (node (lf 48933972254741) (lf 138552827412566) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615675) (lf 1004423676470984774) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 98966985867316) (lf 103358120001574) (lf 1269787)) (node (lf 35738221977629) (lf 12482723884) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605853) (lf 122604942196748) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 108856349065224) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 16913031292) (lf 891820483057057848) (lf 1826971)) (node (lf 97926681115941660810297348) (lf 9297996781644673400884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 105015977410596) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 76969572335628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2885787659) (lf 3162467) (lf 7969759133148945661972) (lf 2885787659)) (node (lf 16174817425) (lf 12214255640) (lf 16174817425) (lf 16174817425)) (node (lf 131405532684431) (lf 117660629778496) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329169461) (lf 122610311200824) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 100066497314840) (lf 846774590507466788) (lf 12013707411)) (node (lf 135801968418967) (lf 837755297698627612) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 107764958093380) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 990907373118521426) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537319477261) (lf 900822190994817082) (lf 1098999263142838310) (lf 33537319477261)) (node (lf 103916399665309) (lf 119852807847980) (lf 103916399665309) (lf 103916399665309)) (node (lf 778327) (lf 1062926485121916940) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 1062947375842476040) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953329809) (lf 9664036880) (lf 1098997064119550008) (lf 12953329809)) (node (lf 127008023109831) (lf 113261777895476) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 134153237332004) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 765688906225369100) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1098955282677432332) (lf 1138823)) (node (lf 1400875) (lf 119856431841296) (lf 7969885260326791331908) (lf 1400875)) (node (lf 14564270279) (lf 109963377180726) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 860285396771553322) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 7305757411287486660628) (lf 81000833945388945089052676)) (node (lf 8929043885775664726162) (lf 622616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 50033618214931) (lf 688204) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 1098981670956818492) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626117) (lf 1116982328255512604) (lf 990895278289027108) (lf 99516339626117)) (node (lf 32439015923739) (lf 138548935098396) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043081) (lf 107758515421192) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664527069) (lf 1098999263142862940) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682637) (lf 13086916684) (lf 8707755008982864412714) (lf 121506840682637)) (node (lf 1564855) (lf 98967723868206) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 891817739512496148) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 909834881834975240) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 8117477196528920117260) (lf 2483200005)) (node (lf 24741897609229) (lf 100059182366744) (lf 7969939304621831503942) (lf 24741897609229)) (node (lf 1053962173196812426) (lf 864793388674187322) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952557) (lf 1098983323848310826) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154239499) (lf 3408255) (lf 9002920916466635718676) (lf 3154239499)) (node (lf 64325524332597) (lf 1117024657037197336) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327403610195) (lf 138552290541646) (lf 64327403610195) (lf 64327403610195)) (node (lf 13872528070710259286072) (lf 1004423676336767044) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 13745439023113) (lf 119857706909740) (lf 1062968266563715108) (lf 13745439023113)) (node (lf 1548349) (lf 1135006070465789996) (lf 1548349) (lf 1548349)) (node (lf 138003407855819) (lf 129757338238984) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 846758097832804360) (lf 974959) (lf 974959))) (node (node (lf 221199) (lf 14362632278) (lf 8707755013380910923826) (lf 221199)) (node (lf 614467) (lf 136351119769646) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1062972117538930708) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 6272559594774731063308) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852209159) (lf 3490135) (lf 972858889278357524) (lf 40133852209159)) (node (lf 11745452175) (lf 864790088797028376) (lf 9003002015344788996178) (lf 11745452175)) (node (lf 6241755149) (lf 9298276008120105762874) (lf 6241755149) (lf 6241755149)) (node (lf 16846315731) (lf 1098983324385181746) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 900809545336029200) (lf 129749620146212) (lf 10035172900632860393480)) (node (lf 134153036538004) (lf 6715425576528734748700) (lf 134153036538004) (lf 134153036538004)) (node (lf 64327672045589) (lf 136355548954736) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 972888583004946506) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 1135006073083625524) (lf 129749620293670) (lf 6107389979)) (node (lf 68723839311901) (lf 105558217064492) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718491165) (lf 1004410478438940684) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958111) (lf 134148203511816) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 819734300642705424) (lf 990899676335603768) (lf 1564815)) (node (lf 109964384813188) (lf 105565196386356) (lf 109964384813188) (lf 109964384813188)) (node (lf 7449960491) (lf 122608700391460) (lf 7449960491) (lf 7449960491)) (node (lf 3309861) (lf 909804095509135372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597722763) (lf 3244397) (lf 801722101290909716) (lf 9597722763)) (node (lf 32439150206995) (lf 102260219002904) (lf 32439150206995) (lf 32439150206995)) (node (lf 1071978770998018190) (lf 138551351017536) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676543674628493180980) (lf 134153237332024) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013756563) (lf 1335320) (lf 990889780730806308) (lf 12013756563)) (node (lf 135252682399894) (lf 864776895462899740) (lf 135252682399894) (lf 135252682399894)) (node (lf 8191327264458147414166) (lf 129755190755423) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419804) (lf 1062972121699680338) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569869) (lf 12483584058) (lf 7231925411090868355114) (lf 51131384569869)) (node (lf 139101174472885) (lf 13825065004) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827023) (lf 105013292859412) (lf 1827023) (lf 1827023)) (node (lf 1157563659344281792) (lf 108856349229064) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 352291) (lf 98965710602256) (lf 7305793462074738245692) (lf 352291)) (node (lf 8486430125394151096454) (lf 119858847760436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930637) (lf 93464864047142) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162419) (lf 7453250294686092181516) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 801717703244398604) (lf 155653)) (node (lf 10773348927599370608674) (lf 7600923328666862616592) (lf 8707746011679214305340) (lf 10773348927599370608674)) (node (lf 48933166964805) (lf 837769591886659638) (lf 48933166964805) (lf 48933166964805)) (node (lf 110016382146554406048989228) (lf 107764957872166) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 3408241) (lf 9002812830075578630164) (lf 13624270987)) (node (lf 92487031319406406334308386) (lf 927847081589604376) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7583948873) (lf 13422461000) (lf 7583948873) (lf 7583948873)) (node (lf 138555110105330) (lf 909832140706365500) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 29138736029715) (lf 810737553593761820) (lf 108856349229092) (lf 29138736029715)) (node (lf 66524816023607) (lf 9298023790048298139676) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106603593) (lf 81370235961352) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852675792886373586534460) (lf 990910671653404760) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663780156267462668) (lf 927848738507571264) (lf 1062942977796014122) (lf 85837127663780156267462668)) (node (lf 9298023808194401697948) (lf 136347495596076) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 876647) (lf 1004400583371014164) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 129749620293640) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3522881) (lf 8707709956493916209164) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 85764859985944) (lf 7969939303522319876164) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 9150512902146787754038) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 860290894329774122) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 3506553) (lf 8707709960891962720276) (lf 86321394720907)) (node (lf 31339638579237) (lf 688152) (lf 31339638579237) (lf 31339638579237)) (node (lf 102158438020456222074355730) (lf 14630469708) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 909834889686761540) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733704834072708) (lf 107214463729708) (lf 972885277557686308) (lf 810733704834072708)) (node (lf 94905178124558541550600218) (lf 864786790262095916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16644776136) (lf 122609103093768) (lf 16644776136) (lf 16644776136)) (node (lf 9445872513900345131196) (lf 765688905285599240) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730829) (lf 113262784577614) (lf 9003001993354556440618) (lf 121508719730829)) (node (lf 11806492703664705601592) (lf 102266258800686) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 945860935041040404) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 972886377069330440) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 8117540246923703418892) (lf 13221666949)) (node (lf 33538124849165) (lf 5637505048) (lf 9003074066341757288518) (lf 33538124849165)) (node (lf 5167996941) (lf 9298059835337991585850) (lf 5167996941) (lf 5167996941)) (node (lf 7852679251) (lf 1004406082942500914) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 89619861889040) (lf 8117540251321749930004) (lf 11745239183)) (node (lf 64325524299813) (lf 864776894657429532) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158341) (lf 16643981396) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018101) (lf 1098986069003329604) (lf 17249018101) (lf 17249018101))) (node (node (lf 48932092846101) (lf 136352529055788) (lf 93462246801446) (lf 48932092846101)) (node (lf 33539064504365) (lf 963870381587218476) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956382669815962) (lf 105012755988492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 1062930883167813640) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 1135026963804553306) (lf 9003074055346641010738) (lf 1319063)) (node (lf 1728707) (lf 819754093865517108) (lf 1728707) (lf 1728707)) (node (lf 2040039) (lf 14965588004) (lf 2040039) (lf 2040039)) (node (lf 3490077) (lf 7748299120674179547148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 846758097832951828) (lf 9740205138888510980100)) (node (lf 1581231) (lf 1116991671687872536) (lf 9003074078436385194076) (lf 1581231)) (node (lf 59929625468941) (lf 12885524544) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528306159701) (lf 122608834625592) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3422724115) (lf 10939924496) (lf 882798990016725028) (lf 3422724115)) (node (lf 31339772698647) (lf 8855247889082935050268) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 105012756471820) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250203) (lf 1062960575552520266) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 963870386754863158) (lf 972885277557686310) (lf 12550627475)) (node (lf 95507501207548606221221916) (lf 1135012667535654956) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 14832844956) (lf 1004418175020449804) (lf 14832844956) (lf 14832844956)) (node (lf 8658067569) (lf 882798990016725000) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 79170474541072) (lf 990902974870536248) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 900818887158333492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 122609640030244) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 765688905285812236) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 846753699786588172) (lf 155659)) (node (lf 30239724199943) (lf 9664299024) (lf 8707773033276978577468) (lf 30239724199943)) (node (lf 48933166964745) (lf 7379562420672666271798) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554573168874) (lf 115461539381286) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 909808493555810324) (lf 7453250302387237781643)) (node (lf 100617462112403) (lf 1116998268757737496) (lf 100617462112403) (lf 100617462112403)) (node (lf 5167980561) (lf 119860189937736) (lf 5167980561) (lf 5167980561)) (node (lf 138555110105268) (lf 972882535489667132) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 46732801187861) (lf 900809546141335580) (lf 129749620293668) (lf 46732801187861)) (node (lf 66524279119897) (lf 113260167282716) (lf 66524279119897) (lf 66524279119897)) (node (lf 48934106505241) (lf 105014769303560) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067180253) (lf 1098997069152944216) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386186381) (lf 1080971125838446656) (lf 7969840210036866383914) (lf 103914386186381)) (node (lf 1564735) (lf 16107044908) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 122605479067668) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 909830483788398600) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3227973) (lf 7748515293456293724172) (lf 872488965)) (node (lf 129205167022219) (lf 900805692213133336) (lf 8117540277710028996676) (lf 129205167022219)) (node (lf 129207314800843) (lf 117659958689846) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 945860936517435434) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79174300680324) (lf 3375485) (lf 7969876226739257507860) (lf 79174300680324)) (node (lf 33538661834773) (lf 14362001432) (lf 33538661834773) (lf 33538661834773)) (node (lf 1089990970954113218) (lf 1117024657037197388) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 945863680263340100) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 105564055535660) (lf 1062958370958917668) (lf 5838675991)) (node (lf 103916399583387) (lf 819754091852234796) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 118753631862792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872510601273245884) (lf 909804095508938760) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414157133615939724) (lf 117660831105108) (lf 972875381952938034) (lf 8117414157133615939724)) (node (lf 12953559201) (lf 109962840309806) (lf 12953559201) (lf 12953559201)) (node (lf 1892455) (lf 972858889748545556) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 1098993765584617480) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 9003074034455920082956) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 810743593928343576) (lf 9002983996548232970314) (lf 11068532865973856059428)) (node (lf 59929625469003) (lf 981886979388637242) (lf 59929625469003) (lf 59929625469003)) (node (lf 7718199347) (lf 1004413779524010034) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 734172510832263184) (lf 9003001981259928535060) (lf 11745222791)) (node (lf 134702859460787) (lf 10469343260) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327672078421) (lf 8855419057754612645974) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315284696) (lf 972886377539240006) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054144109948558278664) (lf 13087653934) (lf 1062942977795899430) (lf 84628054144109948558278664)) (node (lf 68723570860077) (lf 900822184887795756) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398294557) (lf 1004396184787566604) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 3758391304) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 16644333688) (lf 972880879511109688) (lf 1269911)) (node (lf 46734412128261) (lf 7379535397975390371892) (lf 46734412128261) (lf 46734412128261)) (node (lf 1974473) (lf 122607492284452) (lf 1974473) (lf 1974473)) (node (lf 3440927) (lf 76968364376076) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1138699) (lf 3277149) (lf 6567806583544469602324) (lf 1138699)) (node (lf 1581201) (lf 100060658843672) (lf 1581201) (lf 1581201)) (node (lf 131405532717255) (lf 9150512907644345892928) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306045013) (lf 118760074313784) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570453523) (lf 1134996725959720976) (lf 1062942977795899428) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 819740899189112860) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 105015306608690) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084845) (lf 972892974609006674) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 1116992774085738550) (lf 990910671452045350) (lf 14698373275)) (node (lf 106115557187765) (lf 1135017065582231596) (lf 106115557187765) (lf 106115557187765)) (node (lf 16913244316) (lf 990868890211549196) (lf 16913244316) (lf 16913244316)) (node (lf 8657969217) (lf 1062942977795899400) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346513) (lf 900799095143497744) (lf 1098993765584617528) (lf 4362346513)) (node (lf 113812943986823) (lf 12080218164) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 122610311200804) (lf 16846250187) (lf 16846250187)) (node (lf 3375405) (lf 972854491231862796) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 972854491232010252) (lf 1204357)) (node (lf 10846928735012479320070) (lf 9664364560) (lf 9002983988851651575868) (lf 10846928735012479320070)) (node (lf 5973286921) (lf 105565330604086) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 129755190755366) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 3309941) (lf 1062930883168108564) (lf 42334217707533)) (node (lf 133603213598867) (lf 963880277192015896) (lf 133603213598867) (lf 133603213598867)) (node (lf 1513252360850833424) (lf 13825065036) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 7986896951) (lf 1062954528037240892) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980840616371454885892) (lf 10469531676) (lf 909830483788398628) (lf 83418980840616371454885892)) (node (lf 11511308769138242387992) (lf 119857237147676) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 66526426865689) (lf 105015977410568) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304224719037) (lf 1062970465587028060) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638229) (lf 981894680869027912) (lf 7969876238833885413418) (lf 103914654638229)) (node (lf 516143) (lf 7084360467899201519662) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 882810540257738772) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 1062952873400696840) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 9002893890470824935436) (lf 1409392645)) (node (lf 1053944578863022218) (lf 1116978477548142616) (lf 9003002007648207601732) (lf 1053944578863022218)) (node (lf 1053962173398212802) (lf 9150666024534118629430) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723052) (lf 990896932791222314) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973579) (lf 3539325) (lf 9002902902068126203924) (lf 1140973579)) (node (lf 64324987412501) (lf 16107044888) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929206034056095482002) (lf 119860592590926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 1004421477313478724) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 10939433004) (lf 990907372917112868) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 98961147199532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 122610311200776) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 81366276538376) (lf 1056863) (lf 1056863))) (node (node (lf 270351) (lf 131954482479188) (lf 9002857882564526833714) (lf 270351)) (node (lf 1597507) (lf 1135002771931168814) (lf 1597507) (lf 1597507)) (node (lf 1958119) (lf 1004423673115541524) (lf 1958119) (lf 1958119)) (node (lf 3326229) (lf 1062970465587003400) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 846758097832935444) (lf 13355835527)) (node (lf 61026049810471) (lf 1116988373152940056) (lf 8117540285406610391122) (lf 61026049810471)) (node (lf 7315497029) (lf 119859250413626) (lf 7315497029) (lf 7315497029)) (node (lf 16443662515) (lf 990896933328093234) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 837759150552727568) (lf 3758407716) (lf 1187857)) (node (lf 134153036538034) (lf 783712102170083356) (lf 134153036538034) (lf 134153036538034)) (node (lf 64327403610133) (lf 131956025983066) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255332443) (lf 1098987168514957382) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959660571) (lf 98966985932852) (lf 107756703383590) (lf 3959660571)) (node (lf 68723839311925) (lf 1116994970222805036) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718556749) (lf 860290892316508172) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023663) (lf 111055640756232) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 1117024659922944112) (lf 909834881834975288) (lf 1237135)) (node (lf 97926681115943859833552900) (lf 7379562419573154644020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8255283307) (lf 122608163455012) (lf 8255283307) (lf 8255283307)) (node (lf 3195173) (lf 846753699786424332) (lf 3195173) (lf 3195173)))) (node (node (node (lf 5033271307) (lf 3309923) (lf 8117333085738890510356) (lf 5033271307)) (node (lf 131954281660560) (lf 1080963973643681816) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998051014) (lf 119859653066816) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582389332) (lf 129755190755384) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 102265520603160) (lf 882803388063301668) (lf 14161191059)) (node (lf 104465887019158) (lf 102265050841116) (lf 104465887019158) (lf 104465887019158)) (node (lf 118211661586583) (lf 115461539487826) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 1004423677276291154) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 102265520750650) (lf 1099008059235991590) (lf 33537050976269)) (node (lf 139100906021045) (lf 622636) (lf 139100906021045) (lf 139100906021045)) (node (lf 778319) (lf 1062972117002059788) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 1098976173398310920) (lf 17249018097) (lf 17249018097))) (node (node (lf 1335331) (lf 95667175669776) (lf 1062970465587003448) (lf 1335331)) (node (lf 118211393151111) (lf 12080283700) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 134148203995172) (lf 1941613) (lf 1941613)) (node (lf 3408175) (lf 6936741460621285212172) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 7231970430594467725324) (lf 1204359)) (node (lf 32438747504683) (lf 131951059927056) (lf 8707755023276515573828) (lf 32438747504683)) (node (lf 14564270277) (lf 9150485880549023481910) (lf 14564270277) (lf 14564270277)) (node (lf 16175194347) (lf 801734198536060970) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 7453331363877431509012) (lf 81000834017446539126980612)) (node (lf 8929061900174174208146) (lf 136347495530520) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102158438020456222141603906) (lf 131948912214092) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 1099000917242314812) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733704834072708) (lf 1134996726765027356) (lf 1062952873400696868) (lf 810733704834072708)) (node (lf 67623924949035) (lf 9150666010240467468316) (lf 67623924949035) (lf 67623924949035)) (node (lf 136354006221000) (lf 122608700391432) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664527037) (lf 1099000919389798492) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719763613) (lf 1335372) (lf 8707809052178392956970) (lf 121508719763613)) (node (lf 1564847) (lf 7084369475098456277038) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 891794096455729172) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 945863679390810120) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 8707773006888699510796) (lf 4630683653)) (node (lf 59926403964965) (lf 102258474057752) (lf 8707809067571555745862) (lf 59926403964965)) (node (lf 8634058124478159274122) (lf 105565599039546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974509) (lf 1098971775352168490) (lf 1974509) (lf 1974509))) (node (node (lf 3154239495) (lf 3441023) (lf 7969939277134040809492) (lf 3154239495)) (node (lf 31339638464533) (lf 1135043453861691416) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 9150666037728258162766) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710125068344) (lf 1062957277017636932) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 48929945346069) (lf 1335340) (lf 1098997064119549988) (lf 48929945346069)) (node (lf 35738222026805) (lf 837769590141796396) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675210) (lf 134153237331976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974943) (lf 882786895388639240) (lf 974943) (lf 974943))) (node (node (lf 778267) (lf 14362894422) (lf 9002902918560800620594) (lf 778267)) (node (lf 680003) (lf 138550143057966) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1098983322371915796) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 666609714423037964) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852209157) (lf 3539287) (lf 990873288056274964) (lf 40133852209157)) (node (lf 16040452267) (lf 900818886352863256) (lf 9003074072938827055186) (lf 16040452267)) (node (lf 7315496973) (lf 900825483691229248) (lf 7315496973) (lf 7315496973)) (node (lf 16846315699) (lf 105015977410616) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956877) (lf 89619861962768) (lf 134148203528228) (lf 9731956877)) (node (lf 1499191) (lf 6862999529118679597084) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 138554572243056) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 972888576562495562) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 837769597188259894) (lf 134148203675686) (lf 10537361555)) (node (lf 33538661785629) (lf 105558753935404) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492372788973043788) (lf 909804096918732812) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1958079) (lf 3758407688) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 864770297587499024) (lf 1062957271447273528) (lf 1826959)) (node (lf 13222035588) (lf 8855301945472603127860) (lf 13222035588) (lf 13222035588)) (node (lf 8255266859) (lf 122608834625572) (lf 8255266859) (lf 8255266859)) (node (lf 3326245) (lf 972854491231846412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10403029131) (lf 3309933) (lf 6936777493816350752788) (lf 10403029131)) (node (lf 63225878454323) (lf 12482723864) (lf 63225878454323) (lf 63225878454323)) (node (lf 8781650092016033906830) (lf 9150666030031676768320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 134148203995192) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 1597464) (lf 1062947375842476068) (lf 14161240211)) (node (lf 35737953558581) (lf 7600923335263932383260) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 105012755791880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419772) (lf 1098993770618060882) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85835946946058649289785356) (lf 13087752250) (lf 9002812842170206535722) (lf 85835946946058649289785356)) (node (lf 139101174472861) (lf 117653516222508) (lf 139101174472861) (lf 139101174472861)) (node (lf 843877) (lf 122605478903828) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 111055640920072) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 7084369458605781860368) (lf 7453367414664683094076) (lf 417827)) (node (lf 8486466154191170060422) (lf 131953475846196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930605) (lf 105015306240038) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227955) (lf 7969759128750899150860) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90119) (lf 3178809) (lf 7231925394598193938444) (lf 90119)) (node (lf 10773348923200854310916) (lf 105562780467216) (lf 9002893916859104002108) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 102266795671606) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824868412175078228012) (lf 107758515421222) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11476885643) (lf 3441009) (lf 846758097833099284) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 105558753935384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5302198289) (lf 1135017065582329928) (lf 5302198289) (lf 5302198289)) (node (lf 1135043461982863540) (lf 1004413780195098684) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 29139004497941) (lf 819744752848519196) (lf 111055640920100) (lf 29139004497941)) (node (lf 66524279136281) (lf 900805693018800156) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882133) (lf 12818087944) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067245805) (lf 1062968272133914712) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 105564055699520) (lf 1098971775351849002) (lf 85837127663781805736230924)) (node (lf 1135012671898730652) (lf 138546787287084) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 81368088772628) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 134148203675656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3547567) (lf 9002857861673805905932) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 783712100156669976) (lf 8117513256112264724548) (lf 90068884532266470469812234)) (node (lf 99740291179273090748661770) (lf 12214501430) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 882810541734133802) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 3539321) (lf 9002857866071852417044) (lf 86321394720901)) (node (lf 31339638579221) (lf 131948912214040) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361377491) (lf 16107044940) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 909834883244310596) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966516703364) (lf 100066497314860) (lf 990899676335603748) (lf 98966516703364)) (node (lf 103916399648939) (lf 900815587817930796) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 115461539381256) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 76969572139016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6936696433977169445004) (lf 13825761358) (lf 9003074050948594499626) (lf 6936696433977169445004)) (node (lf 96718788228421268288241696) (lf 105564793733166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 945837291984273428) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 1062960569982205960) (lf 3326221) (lf 3326221)))) (node (node (node (lf 107762072780933) (lf 3342667) (lf 8707836057283482812428) (lf 107762072780933)) (node (lf 59927477723173) (lf 117653515894808) (lf 8117513259410799607882) (lf 59927477723173)) (node (lf 51132458688581) (lf 12482871354) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679219) (lf 882810542271004722) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 10939293740) (lf 8707836061681529323540) (lf 13892722831)) (node (lf 64325524299797) (lf 900805692213264412) (lf 64325524299797) (lf 64325524299797)) (node (lf 46734814781461) (lf 16912449620) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283609) (lf 1099000917779185732) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48930482233353) (lf 138549404860460) (lf 846770192460890150) (lf 48930482233353)) (node (lf 33539064504349) (lf 12214255660) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 122604942032908) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 1098959680723648520) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 1135026965952036954) (lf 882808885621522488) (lf 1319055)) (node (lf 1613893) (lf 100067638165556) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 105014769303588) (lf 1892553) (lf 1892553)) (node (lf 3522845) (lf 7969660049559096819724) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205143286557491204) (lf 3490139) (lf 882786895388786708) (lf 9740205143286557491204)) (node (lf 1433745) (lf 837769590141796376) (lf 1433745) (lf 1433745)) (node (lf 1695823) (lf 1116998268757835840) (lf 1695823) (lf 1695823)) (node (lf 68727329415221) (lf 111063492804664) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5570207763) (lf 13087408144) (lf 891806189405683748) (lf 5570207763)) (node (lf 65424767508503) (lf 9297969746852769595420) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 105013293342740) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 1062972121162809418) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 12215148598) (lf 1062957271447273510) (lf 14698111123)) (node (lf 95509714830349899919687724) (lf 963880277192015916) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 138553297944732) (lf 972882532268441612) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067521) (lf 891806189405683720) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346525) (lf 9663873040) (lf 1062960569982206008) (lf 4362346525)) (node (lf 98531217821732469624815622) (lf 8855337974269622157364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 118760074313764) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 76969572352012) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 882782497342423052) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1116971880478769168) (lf 7969939299124273365052) (lf 56628540203047)) (node (lf 5973286981) (lf 864791189114060854) (lf 5973286981) (lf 5973286981)) (node (lf 16108069098) (lf 118760074313766) (lf 16108069098) (lf 16108069098))) (node (node (lf 1155085) (lf 3178869) (lf 945837291111645204) (lf 1155085)) (node (lf 133602945179827) (lf 1135012667535654936) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583932433) (lf 131954818023496) (lf 7583932433) (lf 7583932433)) (node (lf 2023543) (lf 990896933999181884) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 89620667269148) (lf 134148203675684) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 10469670940) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426882073) (lf 105015306240008) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067180221) (lf 1098997064119607384) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230797) (lf 1116998271643877440) (lf 8117414162626811232298) (lf 121506572230797)) (node (lf 532543) (lf 16643981356) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 860290892853379092) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 945859281344233480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 7969876222341210996748) (lf 1409359877)) (node (lf 837765199679471754) (lf 85767544340504) (lf 8707836088069808390212) (lf 837765199679471754)) (node (lf 120410416439435) (lf 119858981978166) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 1004418177033715754) (lf 1974385) (lf 1974385))) (node (node (lf 85771571798154) (lf 3391869) (lf 8117450179329202356244) (lf 85771571798154)) (node (lf 64325524299827) (lf 1080981565829988376) (lf 64325524299827) (lf 64325524299827)) (node (lf 981902380672499858) (lf 1135043453861691468) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440393785) (lf 1004418178778546244) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159251) (lf 109962102112300) (lf 990902974870536228) (lf 12282159251)) (node (lf 138001394393259) (lf 837768490630152236) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357895706) (lf 122610042732552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 972854491231649800) (lf 1056891) (lf 1056891))) (node (node (lf 8117414155484147122316) (lf 119859854393428) (lf 1062947375842525234) (lf 8117414155484147122316)) (node (lf 17248559293) (lf 11677564974) (lf 17248559293) (lf 17248559293)) (node (lf 7449927719) (lf 1004421474092253204) (lf 7449927719) (lf 7449927719)) (node (lf 3195157) (lf 990910671452045320) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 765693303332306964) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 819750793317302296) (lf 8707854105766852788298) (lf 11068532865973856059404)) (node (lf 51132458688525) (lf 12482936890) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577896691) (lf 1004418177570586674) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 89619861700624) (lf 9003074038853966594068) (lf 13892706439)) (node (lf 134702322573461) (lf 1116978477548273692) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133264076821) (lf 131955757547606) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056315) (lf 1004421477447696454) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 837768497676632116) (lf 97860293378086) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 102259682132012) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 860285394758287372) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 103358119837704) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 16644595832) (lf 1062952873400696888) (lf 1269903)) (node (lf 97926090784102505085681668) (lf 837768492375031860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040009) (lf 12818251812) (lf 2040009) (lf 2040009)) (node (lf 3490079) (lf 765688905285795852) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006739467) (lf 3318163) (lf 765693304271880212) (lf 1006739467)) (node (lf 1974465) (lf 927841584031383576) (lf 1974465) (lf 1974465)) (node (lf 113813078204559) (lf 12885590080) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 122610042732600) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10134659219) (lf 89620666875928) (lf 1098971775351734308) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 100066027552796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 12818571320) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558125) (lf 1004421478253002834) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286173) (lf 1135007172595253302) (lf 1062968266563715110) (lf 1286173)) (node (lf 106115557187741) (lf 5637767212) (lf 106115557187741) (lf 106115557187741)) (node (lf 1826911) (lf 1004423672578670604) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 97860293378056) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805813393) (lf 79169937834000) (lf 990910671452045368) (lf 10805813393)) (node (lf 127008023060679) (lf 1135006070465986612) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 129755190755364) (lf 16846250155) (lf 16846250155)) (node (lf 3391789) (lf 1062926485121449996) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 990868890009927692) (lf 1335429)) (node (lf 10847144907794593103878) (lf 8043744265628499492880) (lf 8707854098070271393852) (lf 10847144907794593103878)) (node (lf 119310502125765) (lf 8855301946572114755638) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211023) (lf 134153237332006) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217805837) (lf 3342709) (lf 1098959680723943444) (lf 42334217805837)) (node (lf 6863008549520194945170) (lf 13422362648) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 1117005965339246668) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1062952873400983612) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371656237060) (lf 13087506460) (lf 945859281344233508) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 131951865233436) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 107756703440904) (lf 66526426767385) (lf 66526426767385)) (node (lf 141304224653533) (lf 1062972122370768988) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682645) (lf 13423108168) (lf 8707746001783609655338) (lf 121506840682645)) (node (lf 1581247) (lf 7379508373079091216430) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 882786897200971796) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 1098981670956531720) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 8707754992490189996044) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 1134992876326060056) (lf 9003074065242245660740) (lf 8633913991695749628042)) (node (lf 981897982089117834) (lf 7379562422871689527354) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 1004423674591936554) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154255887) (lf 3359103) (lf 8117477200926966628372) (lf 3154255887)) (node (lf 33538930286629) (lf 16643981336) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076883) (lf 131955220676686) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950812216) (lf 990899682979577924) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905047) (lf 13086916652) (lf 1098993765584617508) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 98961684070444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139083) (lf 129755190755336) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 765693303332175880) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 136350381572180) (lf 8707746006181656166450) (lf 778273)) (node (lf 565315) (lf 117659421818926) (lf 565315) (lf 565315)) (node (lf 2023655) (lf 1062954525352886292) (lf 2023655) (lf 2023655)) (node (lf 3408153) (lf 1099008059235991560) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 882786895388770324) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 819754091852234776) (lf 8707836095766389784658) (lf 11142328850567594852366)) (node (lf 5167947789) (lf 131953878499386) (lf 5167947789) (lf 5167947789)) (node (lf 16577880275) (lf 1004423675128807474) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 864780748316999696) (lf 111055640772644) (lf 18143082815497)) (node (lf 134152566751380) (lf 7600842270470639566876) (lf 134152566751380) (lf 134152566751380)) (node (lf 64327672045637) (lf 136354072559706) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 945866978798223434) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 12080930868) (lf 118753161838630) (lf 6107144219)) (node (lf 35738221912093) (lf 1135009369000722476) (lf 35738221912093) (lf 35738221912093)) (node (lf 51132995575837) (lf 882810539720867852) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023647) (lf 118753161674760) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 1135039058432458864) (lf 945863679390810168) (lf 1564823)) (node (lf 13423386818) (lf 864790089602433076) (lf 13423386818) (lf 13423386818)) (node (lf 7315742795) (lf 107764957872164) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 882782497342259212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033287691) (lf 3342691) (lf 8707628896098669903892) (lf 5033287691)) (node (lf 1466419) (lf 1116992771199516696) (lf 1466419) (lf 1466419)) (node (lf 999912930287337614) (lf 131954281152576) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187077582389300) (lf 129749620613176) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 105564055535640) (lf 909824986230177828) (lf 12013723795)) (node (lf 135252682399922) (lf 9150422815860589019164) (lf 135252682399922) (lf 135252682399922)) (node (lf 135804116066455) (lf 118760074371160) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329235005) (lf 1062964973599031378) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 927848738104918074) (lf 801734195918815274) (lf 51129237020685)) (node (lf 139100906021021) (lf 136347495530540) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827035) (lf 1098983321835044876) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 103358120001544) (lf 17249018049) (lf 17249018049))) (node (node (lf 303139) (lf 7379508356586416799760) (lf 1098999263142838328) (lf 303139)) (node (lf 8486466157489772093634) (lf 1080962874132299828) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722712109) (lf 134155384815652) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457327) (lf 7231889365801174908940) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 7453331359479384997900) (lf 1204363)) (node (lf 32438747488267) (lf 136349106503696) (lf 8117477227315245695044) (lf 32438747488267)) (node (lf 118760746303684) (lf 12214435894) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194343) (lf 105014769418282) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017453136398098442) (lf 3424633) (lf 7748479269057321205780) (lf 81000834017453136398098442)) (node (lf 8929061901273685835922) (lf 113255335444504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102157552558725185994768402) (lf 136347495596108) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 891820491177246788) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 1135014318951071772) (lf 1098981670956531748) (lf 85771907383428)) (node (lf 67623924949019) (lf 9298275991627431346204) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564376776) (lf 108864469516296) (lf 14564376776) (lf 14564376776)) (node (lf 139104664395965) (lf 1099008059235991647) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386137229) (lf 1597516) (lf 8117540263416377835562) (lf 103914386137229)) (node (lf 1581121) (lf 819750795330633774) (lf 1581121) (lf 1581121)) (node (lf 1089999768120737954) (lf 909832138022010900) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3195149) (lf 972885277557686280) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 9002920912068589207564) (lf 4630814725)) (node (lf 33538124898317) (lf 105557411594264) (lf 8117540278809540624454) (lf 33538124898317)) (node (lf 5167996997) (lf 9150449853951027707962) (lf 5167996997) (lf 5167996997)) (node (lf 17248952557) (lf 105015306289202) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 3473791) (lf 8117513229723985657876) (lf 5301985295)) (node (lf 64325255864357) (lf 810733698323677212) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995625029) (lf 14362001492) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130805) (lf 1062957271447494724) (lf 16712130805) (lf 16712130805))) (node (node (lf 31338296188949) (lf 1597484) (lf 1062970465587003428) (lf 31338296188949)) (node (lf 35738222026797) (lf 864791188308672556) (lf 35738222026797) (lf 35738222026797)) (node (lf 8191345281055680184474) (lf 134148203995144) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 945837291111350280) (lf 909407) (lf 909407))) (node (node (lf 778263) (lf 14631067738) (lf 9002920932959310135346) (lf 778263)) (node (lf 1614019) (lf 6863008549512073887796) (lf 1614019) (lf 1614019)) (node (lf 16712081639) (lf 1098959680724262932) (lf 16712081639) (lf 16712081639)) (node (lf 3391773) (lf 6936642381429482881036) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 3178841) (lf 1062930883167944724) (lf 40133852274697)) (node (lf 16040452239) (lf 98961147199512) (lf 8707854113463434182744) (lf 16040452239)) (node (lf 59929625468997) (lf 109964048269376) (lf 59929625468997) (lf 59929625468997)) (node (lf 16309182643) (lf 122608163455032) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715085) (lf 107212048072720) (lf 801734195516096548) (lf 10805715085)) (node (lf 31339772796967) (lf 7084360458003596869660) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 138555109113976) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 1004421477716131914) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 864791194952532022) (lf 972880879511109670) (lf 10537361547)) (node (lf 68723570810925) (lf 12885426220) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492372788972978204) (lf 1004413776973873164) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1827007) (lf 107756703236104) (lf 1827007) (lf 1827007))) (node (node (lf 8191210140627507527822) (lf 900799095143333904) (lf 1098986069003108408) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 9150449850652492824628) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 111063492804644) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 990868890009763852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11476770955) (lf 3342701) (lf 7231925398996240449556) (lf 11476770955)) (node (lf 32439284424723) (lf 1116994970222805016) (lf 32439284424723) (lf 32439284424723)) (node (lf 5302231113) (lf 13422395464) (lf 5302231113) (lf 5302231113)) (node (lf 136905641320629) (lf 134155384815672) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 136350381572120) (lf 1098976173398310948) (lf 14161436819)) (node (lf 31339772813337) (lf 864776895999770652) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 76972189384712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 1098993765584724050) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 1080966176089964602) (lf 846770192461004842) (lf 85837127537679366701088780)) (node (lf 139100905971869) (lf 119852807913516) (lf 139100905971869) (lf 139100905971869)) (node (lf 876645) (lf 105013292875796) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 115454224302088) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 819734302656217104) (lf 7748515319844572790844) (lf 1400995)) (node (lf 8486466157489704943750) (lf 136351522422836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722466349) (lf 12818251814) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277107) (lf 8117333081340843999244) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p34883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150e2bb8542a50b0f0c9425357878a4d5a9a3c1ff268d4aee2bc92ba836308040d852c987364b2298ec04510a145c6143931d022945a60d181208f7322843dc47cb8f960702834d06920d645c42699168a6f300f41e9485b90e2216a402c8a110094dde33c937587a620c444a537381ca2d529b8c7b31129033606680c900510f4e1db83d2a6df4dbc25d84d509a242aa9b7d36f09921314856536fa17a137491251658dba158439344b1878a12c2834d36f22ca1374834536f89aa1344833536d83ce0d040aa8180a6d7132491347c7904e1f1a9b4c181049605fa296c15b0dae126429653678dbe0cca89ad1352246415c26191269e87187c084908321420c64839461f8a2a141c556461d8c3e18742cf489f9142227a798d3671e6205e40bd8f209e633d0c0ba8f30a6cf3cec79481771f2540fe2248463207d4d968599231097a48aa9b1d0cd246a131c92d532f8e8a1d343914b55876e00f4089932f07a512c632f84b0959f2d545818af7067e2b3a9b0c5790d4a0fbc27f535fa14e48442639206896303fc2585353878617c42cf4b55a6a62d8c1a08b54a6bb0104955433587320cd29adc0f509654d662bc8520a6af15dc2bc84ac850f07f41435355897a131c7cf535386960d5c61f5351878a03d42584faf8dbe0cd27d5d3511f5612f47d75351899e130c7d45135a26a416425f905ca26b13642639134a5eb1dc497a534f8ee60eca9a6c3c509611e664378798a4ff1d643ab927ea69716c432482eb0b1608643c78876866f0e6419b534987321b7c19b53478be2022c11a422383f601cc11146298c5218942cf43cf876e0f3a9a2c1fb00e6089a3f3c2430fcd4d0e28b8c8aa683143c2868c90a67f4cfc0a481431f794cfe80a81411f8d2f7e22d8457088a487a5e4cf6120de050c8c14a6594d229945ef8bc1061e2f225efc303060e2f7a532ca6914ca295c1828a5aa67b00e499b533b8732194432a8332a67307ec03c8226a66f168c1ea47e788c6168c2ec83b703f601cc01c82270fce0f52418c86f10614cd6073803b0592132495e92b702251ece43787b2a667190431c8760a6631c74343532f90661ed640c87b4a65b04340c0532b8ee61ca2994c619072a02dc12b4885915e22c444253278ece0e9a992c3b708aa168c1e8532388ae0364506532180e64b8298fc5a10dea181a98ec7fb0f594c6e981876f0ec14c660a4814321111fee45487faa62f4c5c2fe85ff19554c5e5ba85fb17214c5606380e0a6274c4c2d485a5246d4c4e89485a122554c4607f84b485df0e4c177530f8f2620aa986c03307a14c2e0408436a613058c0af8436a60f15e4947802902ba077a3f9c8b90fe54c160e481db01c11efe45887bea6071b6c36c859e816717a431640af815e004c0595301810210e297fc6dd0ac21ca223cc57b01a211e297ec08108754bee2f2860ea5f301040778028a5ef1b5c0ad8322a5eb18743b052f38aee0e64374876087b301141ec41b18cbe03fc14d41af835e070c0d852f1856a1374072811487cf16cc02983e6a5df081c976c06525d71f543c9c8ab0f254ba6162824704154b9e0798041033e0472972c87b0fad4b8e37984650c0d4b86016845d25bf036404e52dd8efe20a296dc721070d4b6637984db0cf54b5e0fb80370492082a96ac16f02294b4e0fb82c50472082a968c5d904861812967c82d10f7226443d52cd858a4b1e37a867a8fcf4b1c3f3478b90621e2c965c7db040d1e1e3c388930cf54b26354813705f1210642092c7915220a2962c1a1023d4b0e2d3803d09ba0f52960c63b0c6e1d8295fc4c901ce045295ec5a90592082a95dc6a9026e13f295cc115256f1f643d8c8810f614ad635f86c50ec14ace02183d8a56304b4348815182a21aec957c7bb10e22292178c39302561a4c17886bb255b200c45c889a824f1b742a04121824e005409052ab80fe02a2954c6c3254f1b2c3b052a387864a8a952c5d7089a181a951c5f1011610e21edc3bf083a0f6a950c6e706654a7e2cf862d0ca21d82078c11d003e03bc06f80a881df03c407781de88f318ac23c472d848243aa395c72b0e861cb294ec05700514a2610082cf25111f962bd84788f1f1e3c3f2529b8fc620f6437883c906b22a4420477f8efe20d2428c3bf07b9210e45487e68f071e0c42148378f0e21423ffc7870ffd1e0e3c18836a5330efc1ed52978c0e4a5642088a910f11fa607981248fc31f8445587e8a5271fc444587c28fbf22a43ef47fd8ffa1fae44c87eaa52303d409247a991161ea2947c131026a00a2946c133025e00a2546c6dd02c615021d4c38f075129de04880da94d329dc546830d060229a2546ca7718320bfc5464a7786160bf41848a76a5170d1461d528981e6195414d5287838a07340d6528582be058c21d5283a506479c23191d4a507114422591dca503118c8fe527f8316065c0ef527b838e073c0d6527989ae12fc8f6420783ee081a93bd27924ee49ec88f82a5236949e693c82bb05460adc87f527d8e961d0c0b08334a4f70aa415f90f2a4ef49dc93cd279055e0b148785279a21e0aac8d85277a20246a415991d0a4eb121464a5273891a11fc508527189161204641526f80860f72936c041024949ae25c84cb217d49a61db84d3079d499e9339269005a00c47dc5269a4ce3cd401b8f20a4cf00bc01a803b1e45) (ReplayFast.packedGroup 6 0x4ff4a008cdb04ce2e3ca0d80c728024f5404780a5195217fc1369405276a4f2e119862327955076a0c941b997212046545419a802336aa0bccdb143e122465c54158c56034423d541388f20344315934704c550460228122a81f0c941d4940d901e2072a05c07f0fe1502613a940783e20df49a7540598f2336c5c78bbb0fda31623f8c5e704651fb630c833f043a093c3f687f10fe6208411381b5269550061389400a76b0ddc9da54038566461aa00ca1f280217346484733843a0cfc12787ed0fe21fcc4108732a80312346544733844e1ccc1d453fda7fa287a9ffc1611f5d4ff666d848f19514fee32a8688a7f3206c12b53f782ae153499653f5809608629f9c5ef04694fc63688700a7c34f840c053ef825e0bd297bc27925ed4fb60798296a7d704dc27f53e9878a0f0c29f53df843a4ca49ef8324a7cf1d0c3a393e58a864f8e0e787e4a7c31f1440953df901e1fd23e4c7b90f914f763e386fea7b7073c2a153d9813a4f5e3d38832a7ab07bc98a53d38ea61ca29e8d27b01c14f3e90a90a109ba48029e6c7b9103e095a9e5c5f10fc94f262de83fca78f099c11953c58b2a1a229e1c2710c254f061f6847a82ff04240bf53bf8752060c9dec7c510454eee9cb83d2a60f029c98353b982ba057c01453b78ca64d429dac16126914ece3a2874d0e514ec605093af8c0e1e9c43f53ad8d421d8232cc6590ec14eae30d8226a7531b9c19b53a782aa0d040c147b786b61eda9d2c5e704614e8e3b393a187521c049cfc89310394e7610e8324a7374d2c41088890c694e6610493978fba20ca9cac6d7084214ba9c9d28d05f54e46374854490c7010405542958dc6059414a83388f97218c3de47bf8f7e1f2a3e3c7c711694e3e7fe824923414e361f5859e8f6f1d9c1d4414d8f6e05329c5c1630a854e260e780e0a70f16949c2c24925ae4e0e9728606a70305b43748542a6ff0fa423b537d821206029bbc3e908f61d5427f536583ce4d2e3b683a8a67b006c11a5337810202c299ac72f07512236412888ca64f1df441447b78f7e1eda990c7bb10454c3641b882ea5eb20c43e752f18f121f3a977c1c110ed4b8e310847aa5b3169c9bb52d3883213fa966c3e909fd4af64068322a56303fc32f829c849b1fbc12640f1808203c2934c1f9269529de01892ee9187143c95848c1a6de4d92178c30705e122fe2d092d8917b16a496648b98b424b8a458c1e514ed14b62b8852c915f118c99e48ab8db64bd21eec3c307b922a61c79326914307dc99a4899876e4cda445c3b7261921c6121932090df00ec95e48678b524b4a1d5c03d25e10a0e0fe8282840707dc1014257871e0eaa113c39504ad07ee0fd8226844b07ec112442b877610aa1f0c3b907c108660fc8218842f07e410b421583f2085212cc39504b1109e1dd842685db0e4c176420983ee0822102c1f70409082e0fb820a851307f4144428583fa0a121d3c38f074d0e961c783a487470e3c1d143d1876e0f42413c03d24d10f561db83d489430ef425043e387720f8a1f2c3b907c912761de849c894b0ef4252449f877a127a297c5710a5d1f3641387cc904b209c4124815904e20520e0c87103811f1643887c4903321c443347ab90e21eaa3ddc8710f75003e40c800e8fbb20643ee47a790321e9a3cdc8190f35200640c88008f1321bc3c447a590de1e92429c86f10a5222644588888fef222c3fb47f191161fc242cc8a110b1224e45888ae90cb22c4432480f9162203a3f7c8b10fdd21ce45c88728f1b22e43c648639172218a42bc8b910ad203645c880c900722e440148819102224a436c88110d9205e440881690172204405486b913221aa424c8991091211644c88448f4322643d0486191562182404c8ab1011162e454858a8efb22a43be484d915221323a0c8bf0e8122ee4618740916f22ec3a0487791821d0243ac8bd0e8121ce45b87408b1721cc2c547d190ee162a3e7c8750b1507063e781c08f9b1f440e047c98f9a07023c6c7c90381003e3c6800e8f131e2400747858f0a003a3c0c781001d1df63be800ea5d307dc2d092e886470e44191432587220c92271c57309c513962b984e4a4eb122c93a442587761092214c3bb0851108e1dd842289470ef4251526b89a649aa9b3c39926cd049e2bb8126a69f0e5c9a7526f877e49ba9a9c1ff26a53ebe1cc8faea6b70f149ad53398bbe4ce2984c3c326114c2e1e1930aa623197c98852fd87864bf2961c3b725854b5e2d292d6a5ef0e4497b530187864c021f3c3b907cd0f661df83d8a5670efc95952a187324a82546c5611519098e1ce826288fb15ec23e422f83fe08ba119c1ff046508c60ff8230a6f70f0c937453d8aee14f21ebc3bf07ad10f61e1843c886f0f0c21b4435878610d223bc57b08ed11d62bd847488f715ec23d42f787360bda17dc39b05f512b61e284ac86730e6419c433387320cca198c399066108d60ff8234852f080414b429b84020a6a25ac3c5096912be1e284ae87fb0f041fe45018af2140227fc57909fd13f62bc84fc85eb0e6c17a42f987360be214fc201053d0a661008298853b080414e423783fe08da1ffc3c107fd0fee1e083fa87ef0f041fb43f987820fe221cc3c3087110ee1e1843a89670f1425944f98af213e227dc57909f50ece1cb83b28a8b15dc2a245418aee150229fc5770a7d)) (q (ReplayFast.packedGroup 6 0x4b82a73c783084d5396329934ca9c70afc1648d88a9c31be468554df873639ec9448e3ea9bb08249cb83d0a9b7067c0584c61981a0c1c63054d98d921742a6bc0e707320e6ca39829f0caa3bf2a6ac0e501ce372ca398de2a9a701cc03a8e2729323a92a68c03307a64c3c03247cf907a1f3aa67c307061e2cfaa66c58d0c21532e0d18386a9931a14a63c5950c1553162c6860ea9870e641cd94c181e60a7aa5fd2af029d52f637b867aa977179498054b98e3652de34294b58b2a1842a59c4c709ba13646f18df31bd6194ca58c71b0d094dce26e9372a95f013403354ad80760504a1c54ab8b2a1a1aa54c71d19d1529e008801d024552969dd8208a94701340a08066a94320c41e9545987320e6c76194591c8d527e03f8236a93b01cc04e549b8fba081aa4cc399073a525e2f8808b046d525642d88769c1f383c65154938f660452a46c5df084d51ee54e8e099c123082a2fd34d27f300544284e178efa38463e982089c1f32a42878a9a9c1b200c9fc4e0986060c1c6334e0580222142701c837107537f697580669b87143c50c49dda5d6081a4edc9db060a27723c4c7890fb535fe9398c830906282a6a4c5e525f9016e6fe8d7f00b64c747024d0b8b4a082c97292a480b7352470884531b8600fc2d58d491c2237f46bf805b054251ec26584bf09ae383c7068e1705a2194c7018a5728be382410587db10620f442038d0aa8f7370c01f85ab00b60a84705d39907a937e63ee82089a93370c02d82a11bf2523470285ab007e082c3ed883128f652347028dfd1afe115c21f8d491c16524602081a1266d52366fe931d1afd5226302887f0fba0812a3fc7d30fb61f5c41a87a510f6109c04e84890c0951ee1e884111a1551e63568524a8eb1bac2b64dff8292019a6fecdfd1bfe51e470b4e158a624bf26ffcdfd28f6370c01d805b05421d4c0e88dff1c2a384426c8e0529121f6c3d9810f02ee15346a4937b0a862aca70acdfd0206016c70a8e05098e3834a3982d30e3e51fa9a8c0790bbe10a270ace150fb61e646ff8dc3007649bc6a48d0b26a20f5aa26c07525c137fea3a8dfe9bfb342c6e1803b28f6016c1508dfd1c22523470acdf91b8607dc43794891c2d37e66e18399072e517ca268e031bf208f411d8e151a92523e390946b834a0e1a6fecdc30076016c150948f1c2e16a4104948f1c2e37f46e185a928f600ec02d82a10fb61f643d9888128d5523ea3d8dc30076016c1508d0b291252363ed87b3022605046ff54899b8600ec02d82a1291250fc6e185a51c2a517c701871d291718f430954899b86016c1508208a8d7045433d86eb28d5521e0d28399072e521638f8386a9071f644408676973b0e6c1ce839714a32e741838a50a89b370ca31945d289951ae0b78399072e05e4a35548188aa181aa3fc4d3098e383c70686c928fb194c342546b870e380a6fec64728d637f2a3dc0e701ca3834a398dfca8f3135426e8e0f1c0a51de20e83d6a8eb0504685547387320e6ca38c0ff0cbe0a7aa37c5e50c1551b620e92b2a8d70e641cd86430c8a0a7c07f8e0ca8d301141ed546785420812a32c20328ab515404e47fd800600140fd87fd0511517e6e182470472517a63ecc7d060e305aa31c399073a2f72a30cb6306062d22a2fce151bf251761cc839d27494dc608993710cf1516e0cf8380a8b3195414c405b80b6370aa2bc0730141512e18c85d92689016ea258dfd00b60a946ff54558f421f5a936c1a124d9514e32994458e361a2a9a8c40101b201aa674c399072e0e0a5eec07f045d2f0e01d8113172b4adc1044a59873a0e5c13a4a5789ce4d424a8c4e708361d062dc83fc80b737fc3a0805a8fef03d4091474187360e5c53286c91c1e173c3a084151a151d061cd839704b32f0c52e830317a9016e1cd83971bfe29943a587590d9a016c015803f07b6381202dcdff1c2e0e6c1cb8a6514ae173c2e5944b1bfa191c2d486ad04121f4c3ec88810cee1bac6ff944b1bfa07dc674839907360e5c685805b177e2f041a183831c05016e1cc838d073a0e5c1718303172a25445e58bd517ba09fc369805b0c321d943a0877d0fee02ec12c4a5787360e5c53285cb289637f432385a90d5a33a41cc838d073a296c52b8a59149a298c17186190eda342c01882090fb2220433b86d3068651143a0881b0fee0ea40da8258a8970e641cd8397053206c49f686551c1a35fc70b84c9059200ec2d482090fb22204a2586ad14ca37faa28c20b0cf2513e44087d8a89b38541248d48a8970e641cd82990c86195433c8e16a893194c9ad54318a1e50c2a23c355115151161c886d310e5510e6478c830912282aa20c4ab0a01196632e8658a87f00ec101543d839a15129c6c7e508f610b49c6543b806216a415f943980ce4bac104529d83be03e494e543782da1ba42a054358182030c014543382aa1b4c1915431825a1a44271542f900a2042a16c7dd0fa150ae2d583d2a6874a34014828d05f14be603f81ff25f14c5e9a1931717194d0e98b8cdd0c02329a9a0c50f0a2a32fa285d341156e2a5c2858aaca6834d049a18cd0a8532e3c5b485171491509e09b81dea84b17f43825423826e140207ec6910d6d03e607e80f903bd4e863b386d10a9e4e82a10c39902c2077a9e0c0cf0c424f02a0fc161066d506e1818ab6a80b07c49a75401a802) (ReplayFast.packedGroup 6 0x35ec1cc839b053e0054071801f007a230c44a8def1a92149c25188550f6a21f244ac07728e6378c322852f1a8a180c1508dd7098a214ca618d7b07320e6c14f801501c6007c44a867b0dd60e5c60b88bf16fd230e6f184c51bbe230c417843f2585230e01e87b110f9225601e84c5112a1ecc43ec11502de02c2429c8531bde165431e860e90a71654a4f8dc728e6378c26285d910a60014a6a8d7b0596374c37a824110fa2246418845507a9214e2ca949f1b8e1764a398de3098a19141508bb11af60b2c6e986f5048219ec43e889110a621ec25188c3263d2ec62ca94731bc6131432282a117a6225433d86eb17612f4e3228bd297630e641cb86f50de62dfe6e9875fa8d637aa301d47307320e6c1ce8397052e4fb414c801501c6007c2ca8655046e371c30183831bc6375c6bd84c70ea60e643af874b073a0e5c1c081a5151a37ac3918d491bbe14a46268bb1043a2dfa43ec87d29012f4e26388531062128c96188c38a4e112497e8dde8c0737cc6f18dd71af6131c01e86431ba60b1c4618603296a37ba461c6eb0cf6225405887b302de4afa301c4dd007a0e641cb82c70dea305c5e98be1112a0d04a4945838fbe085a297c0770a5e169c6eb452f80ee51cc1cc839b1bae37cc32a829f05320b3c0718de31af6131c01e85a30b02160c02d81f907320e6c32a829905420b346e98d451bde373ca7a8dc70a5e1eb442684a30a4e35246ef80790efa012c683452f822604540a281791bce4b1c6f54077a8e609dc03b85ab0b5216946ab8eab28b23b0c75e82a1059a0b3c32a94f51cc23a046ca8e270076535c11c943f0fb61ecc29784c3097a3adc9638eb08a5f044c0a08d1880ef51cc301852f007e230c6818d611a82039c26380771aa235c410487db0f66044c0a08cfc80ef14bc30188c31a063504a398d61098e039c672803f0592191410480770fb61f643d9888129f5340e6818d270d5a3bf469e839907360a846fc82969a7b51cc73494d7007e0e641cd82090fb61ecc089811502de534414f86551a7a050473d4efd807e0e641cd84dd059208243ed87d90f66220433c8643053e038c96a94d09def17643024e6989a6131c77586c91df9349e01f94731a4e131c26c84dd1dfa3bc432a86851ae21bac38f871b04123a2477b87d7048e21ec73486070ba61764a4f8e2c9cd3115477b4d27807e51cca6f82c904121f6c3d980af02de4afc08b8e690282349aa71c01b0159537e01f94d71ae208243ed87b3022a05bc05754d1802a522600f80aa9ae30e641cd82a1057a0a6432a8e7a9a073624a398da5007e340c6c782b704121f6444094891b7a131432288bd1ae236daa44c3990736195414f8df9803e00540564d03a8e60e641cd8d030caa0b3414c4d039b4a00fc6de94e3098a08243ed883107aa35c46db80af08be06946d848c38a5e180ca3994891b4a37e4a398da507320e6c32a8299059a363c46180d500b612e425f8dab1b621b24342871b1b6e091c681804b082229daa44c05b29a20354297803f28e60af410487db0fb21ecc3cc88812912537ca7e9503098e349aa81c05b007e035415e82090fb61e64a4487b32a05535e07194d6aa070af401f947307320e6c6938d3d01ce195408a829f02de540600a94ff803e02c2a7ed47309ba349c073864529f7044c33c839b072e53de183830f1825537e02d803f01aa0af410487db0f32522467e54d18a5e180c06a94731b12016c7348d11098e2062963c71b0d921a1203bc2c900ed37e66de84c51187035402d8d031033012c20894d08a5f180c13b8d571b2a4b1ca6f8df880ef082432284c901ce0ef402d81f9071a1f4c3ed87d9109a1ecc44084a109464afc08986790cf6143c348812d0da2154c0ab81e30ec61aec46188a5009620640e0877d00ee14baa6fc0d504ee4b1c01d805b1cc208243ed87991a325226025814100c14b1e15082c928b137e66b88ebd0076016c1ce839728c609d47138d190c5e08f42ec804b04123984a4487db028252b43cc848d00c135c61ce83970c7a09d260bc4c90c8a4b1a301d47307320e6c94494c327da190c2ca82a10596305c6ab8eab1d863984740949f077a389c11c82050fa61f6c3ec87d70f32220443d8d19006235c474082391d860e741cb82750c5e18f43018ebc9ae3016c02587df07320e6c06a80611ae237e4181830f167a0d0c33b4df980b607e41cc839b072e2cfc5a58d77841e08842c54d7180b60e741cb821506062c92301c6f50bb2180a60bc39b07324fb4150803f182e37e444b4c1787360e649f682cb0542530c2ca8643251251cc60b8d611aee3554262867b117a1bac3088d70949f0c141878a4ea93f0e641ce949e982f0e6c1cc93ed05960a84a6185950c8603cc9449473182e537ca7b84c50cee3a2437586f50c223bdaa7bd4df00823bf425f92c51e31537e01f82090fb620c41e98679082234f260bc6ad007e0e6c1cc93ed0542530c2c7928928e6016c1cb82090fb61e6441894fb07a60f44a6f94f7009601940338307061e30342e6848f182d53eea7d84010ba218f401f83d508aa104469b54fb882253daa7cc04b00cd53de69384c51a79537ea39827729be131473454f587320e742f3949ea9e7092410348b98bb222e2a78d2e50c09526e302949b10fd53be6ab823b1c4d53b60a28112a9d700c410354e98f4a))) (q (q (ReplayFast.packedGroup 6 0xf4c1ea867b0cf20b7c175831b03c6145c2ad876303061aec44f87c0965322445ca8d9f165208f46db8c058c7a4bea594cb9f00b60e641ce8b51165209fc10f8c04972b16ac01f8399072e2e541ea8449088e36dca478db0972b16ac01f939891230acc1588dbc85030a044488d8300b62e7c16f8d88912316ac01f805b07320e5c4488b95056203945cf82df1cea1c741c3816f034a045473887b1088e20bc1ea4c058b5600fc1db81f9041a385a5cfc39907360e746028b9f043a2d0a5cac5ab007e0e641cb8e590e3a0e0c1c382a1034a39542238e0a912316ac01f823d08920f5441987dd04160a841588c2b18990a0614085ab007e392c6cf82b101ca2e54772823d11212e562d5803f07320e5c38e8b9485030a046818db71cb216ac01f82b1041203943ed87b3022639d40a08d36972b0e1c0b78b950229340e38e8bd2850316ac01f823d0502360c5cc87d30fb6213441883d508be36c40d2871f0ad6149c2988da5117f03b445f4b998b5600fc1034281847a16ac01f83b7173230ac62682b104160a043e94c4d8b5600fc72a845f18771e2c1ea4c2b87320e5c0d28bc58e3e0e125ccc23d0b5600fc1508891841622443ed48bf8c9a128a44ac60300ee22547218e811b1e355401f85ab056208243ed8831117e3a545cc845511312e665cc94631c492e666c788bf1d2a00fc2d58e43056208243eb887b047a1764a4086eb05a6137474c84c71d12194c345428180b607e41cc839b073a2f145e78b99050235da45fcd8f007e16ac72180e5056208243e987db10623454a7a8e25076e016c0fc804b0efa01e474285e5117e10441e948bf898e13647448e151d1d225630180770392074444a8d4f034e0aac16988be983311242eb8606917f016c45f82df1aa1304e1cc8397165e2cc41a08abe912b180c03b889505a6306411c8c12983301dc72382ab0732518c5d88e26982f0b7c1894c13a8c6389a601c14300cd2256169889497a717943084bc18fb620c41ea4895873222545e08d8305562f3c18c8bd297830e641cb82c3179e2f6419f8b36912b22546c184dd1cb6134c72884d91caa0b0c2d5803f04121f5c43d8bc10472300c375871b1cb2302e2ec948098071b243464bc1a8c6386a44ac05b07320e6c1cb82ab17822f4c26384dd09b2300c16f88949807302c2d5803f07320e5c6018e75048e175c224820b0fae21ec3038b2f06862cc2605d4f51c7638b4a298e349807387ca4c8e6697a7518c6c04bc185560e6411c8bb186322cba5cec825114d180e03b8dd70c06373a5bfc28910021f42461c76b10fb1adc453882504ad214e3b582568ebf05bc1c046039a8a1d7c301481985a20e123afc85310320e641cb887d1af613643af487d87320e5c0cf838690a720646e5805b05be0e641cd83971ba6518c6e383191802302c1ac8b3c903320646e5805b05be0e641cd839710a6374c46182d305aa21f43418de31812306425f83411bd6068457848c38546016c16f839907360e5c44acbbf17820cfc596487d9ba6372c1cc839b05a60b543418c09112a0c64a7a8dc690a7214c6f188c306fe2dfc168868310f92dfe16b8ae9808203d408f48c390a6378c1cc8397118637ac0d28380918713646bd80411185214e26284bf1be61c7c6f548199b96016c16f8819061e2e741cd839707323004a318b3f043a371a40cc6ad10fa01044298dcb00b60b7c40c8df3098a135c6f18deb01ea4b124ffc399072e0e1a40cc8951bc612fc6f581a110321a341688dd313fe0c646e3949f15b7165434249ff87320e6c1cb8c0118160d6c574481987320e6c38f8dd328c620646e348bf87320e6c1cb8bbf17820d0456d4895808237bc3a9874b03a203d432984b3112a37ac2a194991b8e22fc39482d11187067c94848bf87320e6c34682d11ba61be418c8c0a912b194c07a84b3008237bc0d08531024a377c16884491ba60e641cd839715da303c1a08c0290fb35ec26384dd09b2378c6f98deb0ca621f438f82d30d1121f61cc83970d1a51ac16948538d5a372c43e8853296635ea429cdcb07320e5c02088531be6131426b8de31bd6068494892db05a9214e02d82df10a6378c25f94b91bd5214ea7a8dc707320e6c32986850e3a374c40cc31914cd180e6e5805b05be351430185810b46169c6f78df310a6206243ed4f51b8e016c16f839907360e5c1878b9d1802087459f4853854e214c6bd4819a9ea371c1cc839710320c646e9871d07060e1c168816f1af6039401e917090330e641cd8c048c07372c02d82df1a8a0e641cd83970c0635ec4298819178a304c602830f185221f416886831ba60d0c615487d9b96214c1cd805b05be2f140208df305aa191c33c819f111e047c3fd80e3050d214e1cc839705420a8ca2d8dd29033016c16f839b14e1180e6e5805b05be039401e82a71032180c0898b550f6220bc1ea839b091a27fa301c1411a0d14be2c3828680ef0e641cd947300ee14bc6eb8d451bc6180c15088531be60b3c32a82cd1af60a7ca6b84c7002a007c43e80a91033016c06a88191a0d21f643e8d7b007a07240e8816f0356045438d87b1105e0f5430885e5087e377a43ecd7b1ba6518c6e38def0bb2090422a803d07320e5c1ea8833105a1ed443d81150c0e0d6c1a78c3a90a701dca398de30c8a14bc6a286030542375c26288532986) (ReplayFast.packedGroup 6 0x16dc3b04c17854a305aaa8c69305dd510eaa89442aaab058c2a05553857a0b047ad521b80ae0fe27d2cfa50822102c90d4fa59f4a100c7cf5551aaa2121c2488cb6aaa328442428a1caa9f17842cf554d80aa077a939d273141a121c64a554baa9628742458a0caa9712442468ca6a1f343e484182ab20b543e616182ad21f155260f780c303bd551e4ee8060aa8b196414e55438af6031c0ef554183d6053aa9fc6ad1c1d21ae435884e95ff15cc6684a5b95fe296c5ec8107150d296e086810914b52bfe5158adf02162bfaa9ec33d06822b8aa9dcab70a123342a9cc5f10116158421d55378c46167aa9ac74f0fc954ce32a8684aa63022429c843aa62300fc988552f80fe08d2a96c7470e9e1c8aa95c6df05160dd419a81cd05e954a60f883b29d5f12f426a84d31d5e3b1a9d3c1e7274d506e182941aaa4f191c14355259d0a117478b4eaf9de23abaa91c6550d0d54860cf935caa3f1e6c032551d85a22aaaa8dc5e72a2d215e42b889aa98f0af41045331a6621c74a6354a3805e528aa8cc4170935545e38e860c9d1300ec744551588024a62a76c0e7097a53b2a89c4c726ad39563fd81fd0b160a242e98e549557067c0904a7b955629141a68a7aaa2303cca87c0410245529601f94a4aa1b01fc1194e45aa1a0a9415b8e44aa1b397c1558e40aa171e6c41f4c99897e111c64c5509887e3b8aa1cc031009650e2a83c5770af64c2a6a6cd4d25b6357a773cee70a523beaa82c2710c19540e00f8013023d53fe11f817b014153f60258a76a9f720cc3d3949c9c73092411d8e38a9bf11a4a1154d58ff60a12a5cc4e11cc952de32682df050d4b2e0d1857725953a3e2bb8e8ea967179c11a54458caa0b3ca224ee58aee3b9438f8562893715e428f43df89360f7c3be54a19dfa3abaa4fc0f30539524e38e8e92a91f15dc2a68ca4a90f179c3065485806e081aa40c65501e60b3c14e4b9f8b562e7a6b0c6551ac151fea2b93d7113151ae3599453913e21d2772d26f0396074c2bb931d1dc9508e02985b307c94efe22485d7109e20dc422882f0852000c44c53ab834a1c929cfc787105d4e262bb871b0ac54d5e22583d4a6230f549cb8b9e9173090c45c52db8aee15ec04585f108794b5632a829ca5971c7c2b349e381b211a44f152c78aee15ec21b92c580262142961c5790aee3a5261dc03f18754ae623083d4a52f03cc09152918caa1a2a05fc0bf275521862bc8aac90571464430882aa2e31e843ca4f198eda0e92789d39f0dfd3bf62bc85771d6d3bc632993569dcb069c2b24eb781ea12ba74ac3c526213a3e39081a30acd3a2616482089d0b15dc2bd8e7b8bca10d273ac30f04ae39c640f889f0d7539a6374816d066d399e1ba8fae9cb3070c9c44dc39b86287a72ac3170469392e02982169c7708ec7b64e3580ea175ca3f4e2d8b720fea6e3c2451b8d38962ca82349c371e949654e17864e4d1a3d6c84d0f59382e1628245041537ce1638175257d37be36e853c993314a464c4deb8c7a378e2f3860e9bbf1a942cf4dc7858605d495c820a9b6f179421c4db18be210ea6d2cd070511367e36e87609b3701d4228809c9af714946bd8d8f8eea1d826c4c56302c615b26c1c1630a89360600392e09af7149434e851e9ae31dac9774d61864e0a726aac3770539351603a85d71a8915ae0b7856a9aa3176412193449a9f1b7c3924d4588a2109a6a0c46307a134f63549422973f00fc1054b2980ea175c2289297084d1ffe01b80311e551ff607682ab05122e7c10545818ffa160410287d310861fec59447fd850a1ff43ff87d90405349e16793fa9a1f0104a7f81249a0f2e7c1044bc585a20e641cb81a31789340e3298cfd8a624d6a594c2850506162400681fa912b16ac01f820887570e641cb948e8503180c03b88950502391c6ca803b056203941d58eb1165231347618cfd0fa608242d28ebd0d921c74a5b4cfd80b61f7c3fd82870b0e08640258d18989b16a43238209050e2e7e3fd87d2965301dc538ce4700b6224616f8e608757355c03b8e47112236541cc839709aa133c76183ab1d6d22466ca805b0736398416f8a7085032254301807700b600fc2d582811a9e350415880e511223542538c14514e1224616f82090fa61f7c3fd82870b0e08640258cfc85030e641cb82811122360c26c84dd1caa0eac72d4891850216ac01f8b291122136426b84bf099636f46d28dab0ca61b24344868505421bac38e8db7047a176422f9383041122461408b290676016c1cc839b072e224426384d309ba2e7c78c8ef11e06194c36486890d0a0dfc38e8e711e260b7c11e8b3d167e2b045a4831b03ce1dac9df4b9f834a521c1cc839705ae0e02448cdb1290e22446de84d11b5613146d285ab007e016c1048b9f0fa616142d685b3106a366c20d84e707ee0ff4233801d095e149c2988d9f00f210aa5cfc5ab007e0edc02d81f90c8e0acc26282091b4a1f4c2c585d30bbe38546cf4b9583ce4efa594d46307320e5c6c084d909ba38d471d83ab834a5212140d46305023604a318e1b1c3e039415885ab007e08243ed87b30226050468642818b5600fc14083ab1b06396c16482090fb652842088d0e87570a04594889106760eac140805b173e0b7c73d43ab8b5600fc02d82090c8e03943e987db0fb21fec3d9883111020a1c14483ab0226)) (q (ReplayFast.packedGroup 6 0x1a4c1828c7c93b727a44ed830f060e27f24f4ca0913d20c0c501563987ea01624eec9dd00cd145eb1c85170a2a32125dbc50f176d59ce00b8021015559c61f68058acdf1be41b455ef838a0bea53cc74f0eaa57ba514ca2b060a28a2533ca79060a299ab36ca97090a2a82ae4c75d0eb603dcae45657810e595ab35c517132d59a62c985990c59599e3b583a6ac3b0f04b0e42ed82560bb2b32ccdb156a598e2878cceacc316ec1ff565f889642c2b0ec3c32c3a597606384769ce312045864c7d8ed639c2545c0c300b129d653a8305151530d661a8c7cab531dacad4565b80624bb41015659aada4d0ab2bc5eb046d59569f5850aaca716ec1fb5651952e0c3c64855f1abe22a6aafbd5f92bed593e54481e31601593663b8c6b09023192b25c5a32b1d58762c8961cac9317a421c564780fa01ec0ef5645808602a2b21c5eb0465590604381deac7f0624058563d94620434530563b8022006c0585639998a144c6485637808202c400f811eac6b145463756338a2a1dacb17c30f2c5d58c62f58230ac5f0d5c08485571901216e42d8822ac0714541869602a97f52fc35d562d8a2a580ab15c3730522562ab14c4a70cc1589e734856490cb163c2ca862c8daf15d49ca86d710c932060f183a7103e208c3dc87c51901589609586932bbd2cbe1848bfe95872b0c55f8341165d2b0e1a9833d1585588e3439276aabb0cccaae8334ac4305a4119561f90260c8aaf6c5592bd91cc65c78731170158762cb862ca65b05541a3932cac37073419c561987d213e2b0bc5e10c1958560b0837305160cd2b09c20105ed58462f5950c990332040a7560f8e9e1d1c1bf872490cb219445b560d8eba1d6c0c5811b286a077a9f0d433069e05549f0560b8b6a1742b04c5e10c1d54de3139536ac0f0a4419a55838ec619a435b520da41a560c90250c1a18212e485856058eba1d6c077811e958b0d8456252afa55e5502b01c10b0cde577ab00cacb1a7957fe020811eabfb13f427c813507f557ee5ac8303168157e61e283c109f15186a679460959708041e2865f0b3d25164a189450b3d24fe49e893f0b3d28e614782f8944b2b2c51c8a45021a2892afbd28f09fd1cc628a8a488d7b194c34446b98d7a1cc435c55f5812e4e9aaf9c3430da619a437f55d989fe576427c4caf810608ca5f7ccaf0cde2fbaaf8cc7f0a2e32a2af7c545039a1402569c10b02122b4aaf6c6ff2bd71f1c0c055e98ce62ffaaf3d5e7061e0c2c51c55e7947e0c3459855e586b62b32af1c109030957862b0938aabbf52fc35b4b11864e08c2572d5df16222b92aefc10702122fda588c10b16212b2eaef8acb157d577e0838109166d57765c78307168d567eacf8e4aabb7323c28b8cda986b0c3c1818c34aa8707bcaa155d9826212ca733c28b1cce575e0e682f8abab04acaa8478180ca1e4c3c055d38a8614f40b3934caba34c84aa044e58d221392ae7c12b029d0f5601f83d4ab9b121463555cb8d260c1c35d47c98f92053aae4c0fb03bd570e06395c2ab8f12145bd55c586120c0c59655c380fa0204aa195a508ed4a0e9419019201e112480855c19fd6392c81455bf82da059425955bd826e0bea2c1c5830fa556ee1bb8728ab7300fcadc4e4b8b66392aad0d5a1171d568e07d95a2ab731e2cab44e1b806e386ca4e409f806e386c04f55b7a2ce101c8b54187864e0b5a0c2c1850366061a640c1b90301317616484dd26212a465488c5d061e3202adac327070d56ce88184111e9944c68948fe1089644c2ac2d5852252115c7f04c9d993a17f465055b1ab6210542078f50ab633d5c2089124ab5f569c66d55ad82da0ce2051c0a3226244a4223913eab57012cac755a983d639c673883a6ab4f2ad428a8cc2ab4b015c27783fcab470ca414e55958f2201925a4d59516920bf45b155a18a1e2e22a44c44911151f860209488842f1f8410b559f8fc620f41f3559d96d60c3c5ac559b970a0c3c5ae5599860a28eaacbc02f1ea15656180830b167d564e079829aab2306940575489833e522408e4acb82162b2a051c0a3224e113489040a38892117c897409f8146000c04f558f80660194ac6d30f1115562e0b08334a8a7514c35d4887913e221a5abd58b06aa0cf45ab558b96960d245b25589a03e112480e5587ab0e44842288fd6ab0f118c2248fdaab0b115422e8fd6ab07112c812558180fe02b2abfc1a11a1d55f65bc8b4f06862d6aabdd23724a6112c8265579866e507c0b480b0aaef07bc0d355758c8e0394144557384a2085aab8c115001a0282ab7c0e52a4d55760438232aa8f00c4aa347fd8c9a1ff271ac4431c6955663509558a9ff01cca7f5513807a544a626c2b31899371e01b8dc6a95b0af4a5654258eca5092aa7c4d12ab954ee2da954e8c3f187ca9d53118b564c42a79c03729e5531e01d94c6a6af00e49ab4df3806a37ca95cc039257130662d18c18a8970904a25539582b64e52ab4c5ab2ad155861219560aadb04cc17d548f8aae523a3ffc03f0ffd51063509440a8670d3ca19540586f250123dbc1e70f6d22be1db88ae90df07dc437556b818e4b8a546c577151955a601f83d0aacf058419c556580864cdaab1c5ab09b24c42ab0c0732abf1764112555d8b4e104c1e9555b8a6210eaaacc59d0b364a3c01483f109fd4f460f793d0a7d71aa49f555578b6a) (q (ReplayFast.packedGroup 6 0x75406380dd2cd2030c1bf927b034e0464b0640c381fa09c4063826d2c9a03f41338271018e073c06080c32cfe1d3cb218a3510ca5924136968118221d6c41085652cc21514a2f841e904303f40e781d50182031c06e967f0e9e099cb218a3504e259a413696810eaa304427f84fd0eb6151c2b28821095250d458596c12836208c3e28419008e040c9b68c468eb71d3c3a387290e460cec3ad482181fa073c06080c701ba1d3c1339643146a09c4b248c6f10421cc4b43934090435a041ab88210e3e3162637ce71162d304607e81cf0182031c3a782672c8628d4138826d2d02140cb08833b1e864d043adc2d10eb5301e1838c1097275184acc8a4a959f406422291e690435b1404b8820946b0dd419b4a29860e5892410c443203d1fbe5148a3481fb09c4133826d2d0203f419d837506fe3d0c38f82d10eb62c046328c6f0aae093a3add6310c2a1d54a0d881d10421fbc444875b159e2dd4566855717012b3e5678b9319522c2c6238a9b19362ebc18781092d5d2e4e2ff968f1902116c3f6967d176658cc5294acf97262c5a3adc7552836208c5678acd0e621d6c5c74acf8eaa506c410888910461f1430a8acf180e4a4ea9f8ca8980f5af4ad38c810bfe57d47da91f5029228c2567c7552836208c3e28acf180e58bc2ff8c812bea3ed48fa90cb028228c27a1c37f06ea0cec138826704da5a043a787470e46151c62c824fac9e30f45808c65174e2d7c5448c7718de055404b85ff043a05fc949824e98b31d1c3a796810e46151c138826d0eaa506c41188210f8a22249a087311e862c64654809718b13d0ead38f432a7d4d0613682710a8e1d54a0d88211112208c567962f180e3d0c566875b94921d6c5c04f438ed618542ff863499032bd4627963314f9301e5858a9b19361d6e0848c8081fb59fcb40874f0e8e1c94394868101fa07bc07081ef04e2099c3ae875b24de029c05281a1031e077c6039669251e148420f80572cc1301ea9b898784020b4a07ec74f0e8e5a0439286810e5259fc138826704da1594a1380fd130d2bf663c96351511261e63c9631180e593423395372b922bf400b8025040223dc4c389710a42047c7a14c07ad6a54dcb2640fd84e209b456796bf180e099c138874f0e8e5a0439287290aca509c340967f268203f2a9fca9b0a2a326a9a0c2712b4e1cc413396310eaa5a149a096c32a7e2c2cb6096c52b7a29b48bf824320195b16812919104764472b61c4811542145465853418eaa54dc966861f11f34d0447c56c186820d5c5a740fd84e21d3c3a396810e4a1ca41338565284e58bcb5f8c072bd6198cb3f968501fa5b043aa967905f629b2b60ce712d0e484c22e902081fb1dac34087552a6e4b3417d969504ae2e7407e56bf980e1d3c3a396810e4a1ca4340967f0a425724b08c26d04e25a04b088acf8c2a1d54567882111122e3c65496bd99b617fcb4756118e9e1d1c39295eb0cc6140c3b585212c225af4b5f8a6d04ae207c44f86b70d26307ab5fc87d184e29ccb198b46ad7b1d54ade5611ad7a58baae4c7550c4654dc1f49685004211dcaad8500a84f1a043ae874f0eb61d1c73481ff0bd654dcaab862c980f1d3c3a396810e4a1ca42b285470d02198cb3f827104ce09b43aa808f01be5844b5a926f2c7658dc7349537180e107cb3095bd2b920b4a603d5eb0eaa14846038acf10461f1462c4c078a0658bcb5e96870ed61d743ad8b9510fa054ca138c06ad7b39c458556798ed659e412b562f8ed6329c6618ab5171a58bc58b56bb869630e2b5cc5ff0fd95ade2d294fc94530c3c51456b5802e00840585621ad6a0dd41bf96311612323c63f8b692c42025c2ff9000ad6b189c311874f0e8e1c9434089970b3d5ace5dc8c57196e2e3410e80bead63042455656af843a41baa0dd5eb159e1dac1d44c09a83630241878a72ab3b567452056ada17e131485756ab8b5656aa28bc517152e2a942888ab6ad531db412b56a7a6822a92b52c5ab2b7129b6182830f14d95a7eb4f8520ad47329c1e48cc2ad4330c41818ab4ad3f29e42b2569d81e6047ab4dd27524e231faae6cc772b9a317ab4ccc7718ca5a5e2458c5e950f187c6389635150d2bf6485953715f9221e4438634ad2b0c3c18288f2ad275a1c57a833f15995a460a19086ad1f336cb46c76d0c695a2e34186cca7371db49cd5689843a45fab43c35706822d4a4b2c017004a0804504487d8ed61ab4349941b10f903f633186810d6e03f4a9b869312c9301e5398c2715de2d1c5d08c0702120d5c10e9070acff09c4b054e1b8476386ab10cbad043a310a7d7d3672c423eba640c76b2cfe0c3c6405139847644e2b42c1c52d07075407056818bc22c76138860e959f57ac58e8c091cce2b3c9a58cda963b0e8c12b876d163959fe3e28a7d26da28c2b3ecacd15ea2b6410e824e9727330c2ab8ca6963b2c741ab8b92acf759ec229844123f959ee905843f240557ae0f581e714612bc636981552bd61c0251acaf1060628d2ae4d5c9053d30ce14f82d89813506c6194a7f94fe0c0c6044c5996324e9c62c56578eba1d6c2f582372cae020c0ef41b9aaa206e41915679973a1ae2b3bc05304314df62ac937caceb0fa428046d78a921b5ab00c483196d31f684391a905624402504c11f05a5280e31183e92c0103fe07f84b293fb0a2caeb833493d3) (ReplayFast.packedGroup 6 0x106c76a8d3f009a0f8c3bf88292ad237d2212c07508494cde63f8e9b9d363b142088d3e9d3710041eb486d8ae215cc073849e90930114a8a455f8abe4c74762455f9bea34fcb8a85ab10da56e442480d501b2157c6bc4e3d833e4cda424c575109121b621f8ee908ae114c6bc94911e352126ab488490929157eb8a886d29ba0a842af486d88a65c5c057455f8b5600cc2b883d1105e21b43f08e9b06ba08e41af8e3d0abe4d74b8bc1a11e355c5620884151d8a51a478757138c9a0a1ab88c4bf26215c3e2eb8428a9ab00b4032458185be080c2c087d30b125352b86c48917e55c2e6bf8c7eae1358c4a4b87e4ae0f19f4a9b55e987361a7c3b04db1811636c2a28c5bf0b3d50fe00b802101594fce35284fe865f0cbc9f94ca18b52514264fc6692bd1195e32d86570ec12fae6508beb0cd6327a030c061020a50fa4f0c1e303ca2782424c84910595c16328864f0ec15c0e36f8338ae03046408d80ccadff07b419f83a89cdf334c1a18c529cdb39bc73681de8d371a6c34c859eadfb1ddcb7956fba3d247cc26291d8adf31a4428786baadef1a74b7ac3e9259a075423d44e5825a143c2725413a82609d2b79c3792a514c8699096a8ade32a342ce8025269901ae34e84fe80d301ac0008068a8ff118ca3f56ef8b1a1654259801d07f55bb62de8760add7555c2e84bab8c2e18645d543f980aa0fe2a07c1ed07514ade01d8209256e043a9a5c1ed2cf14a2e2c985d097ef194c2564bf18b1e17425e7cbf1179e2cdc19e8b50979f0d4419f8bce97e32d749458bd897d32fa45998b5906aa2db25f4cbf117aa0d645f44bf186a20d7c63141b38da606ca192c58d0c1906ee1fe80550fc906d62df930283670cfc10e876d0c32045c11381b50376503a08bc7f50fe6203c40d832503664d2a088c117000a04424fccbf713f212245f856e983ee012c3c4c78904055b9e2da94d8adbf0f04b6f4ae983422ba29b6c5f526d928d636f8a3494731a8c51c55d5860e5752aa7c0332a9d53ce2d294f2ac571b8cb1555e18dba5782a20c6a92b794ffe0989440a53b0ddc9ff4b7f87824a721efc3b907bd07f60fe8b7eadcb0b4c38e82d6adc71c8438d82daadc311742219010ab43568452456df8b76167a81ed03d08aa1174221902aadb75b6cb6ec45508ba403ab6dd1dd08ae4062b6cc24921c15a9e22191d4a9f753ec1e85461806e518230fc61f2d4e3312b62d2212d895b2e27c85312bb15b06b60824904864392b60cff7047a3f5a910d6d92d952d6e5ad96c1159140f681e844508ae488281ed033087e40f2b6cc24b0482091c7e756cbad963f5411e8ff4ad970924b65462d8b6a18b2b6bc1eb2d7d49d6460936f09a612e4861475ba4ea1d6a23fd27508fd5b563a787550a0207342a056d38aa23302a6ec5ab007e5372b64c4c920595aceb598239048a3fda9c7d38f2d915b3eb6796ccad7f5afcb5456d1889656e2b67d0e104863f4ab66d10d203208ec8c256cb8486092c8714f25ad963c929c7d38f21d2090c7ee56cb848609247a456c9a342411c11d913aa07311742219038ad8f120465c56c38096596ab49c11f05ad3206b498c80ad7f2234b4656bd8d061492a46c07929195ad625e84cf24b542fe26a84cd097642fab59d0e5047e3f5ab57d021223208ec8c6569b83e65a3e1bd934ea7772e7c2d5803f277544de25c9136ad0f422484b84c5211d2d5607384c716a95a065cf93972ad159fe16d969d05a94b6626292d8acfb00cc96c5669acd2137426391ecacd3477c26491d6a5e3014c0fc807925e14efe8ad823d22893eb67d68f3d1e7e13147a34fada77e13742638faca77f3e8c2648f9c917f4efc45f56618c8e19eab27c4552c9558d6322867aaa8f012caa3562f9916142454b4c5986823162b10c9972c3b267424589c8ac23188c97e965c91f3187c47c4f259e4a08f47914a6f860a29ba71dcf331c763d62b07c04b25d94e3e11e938eac1b012cafac5a525d957ae82d814122114bb601892ed041102ce23680b2936f42b40a091d891f323e44db55c9897213447d655c38472484a92ed25d245e48dc25d9228a4bb570c25c84d124b9570e93184c524ad45ae026804b22d5566601e84dd25b154feb428500a8cb09249c140ff8cbe03faa30c07304765192a2fc03b1e79509e2d28208a8370b4c38f82d6a74f17641218073275e02729b6c5a3262532066408b00a6d33d8411e8f4ca683460411e91029e87139c28f4e71abd6593a608c30f153503f63a7874701fa1c92127d461147d03f6340953681875a0407e960f0d06030a07ec27104ce09b4b4080c30b6a173c3a3874f0d061c8c392837506761d54366824f01fa3044410d69b191e1d6e653847f88fe32da07ec547049e03f44108155011e1d6c9d38b950f7a1db43f996b2849f151c1274c11abd618543a386830eaa1d3c39283750e46151c19d80fd10420554b18961d2d0a588417d83d718224d949cd848b10462a6c5ba8c9b0f8a04249b44c11ad462e345dc96a1043a46023adc5470eba023c06f95c30162010416b8277049e57ac608882102aa1d6a640cc3d06962d7a608cc11161531660aa8b9498232b6458b8af52d722b32061c27104ce587406148219886315c2458c4681fb03f4585475b972a060c397876d0f7a4af462b40fd9612122c58b40c384e2099c07e81cf038e))))) (q (q (q (ReplayFast.packedGroup 6 0x159e2b989bb0ade147434d8d8e87bb124ca3b8cf307ba00cc67144ef8b720fda21ac58d085a0fda0a7c0ab0ae215cc644848b091a33341388a1681570f0c24985710ade053c055856710964bf421a843b002600840428ceb253233cc6ac8ddf254e11ec2778c8d194a122c246845d19aa286c75f81ef25821c342b452a78ae2380e3108c8d194a122c66a4ceb8ae2146c1f492e3198232942b18cd708f63354337848f1436030c5fd484b8156053c67545678156053c2b3884b19d7022421d415182a209bc1878c748acf02ac1e184930aea15c42b781c5038e07244df8cb519d6358c23d84ed1e1e0fcc66084dd098a369c0cb856682a31cf40db81bf0e6a05422b3c567263614926b1c75508da1402675c0ab0aea15c465a81c709ce11ec3108cd5194a159424781ef1435212e05585750ae232d442584e719d6076c3ae847a99d7212c275814f0ade077c042955a99cb0c1c9648c2e909702ac0a784930ae24bf442584c51981212e2b88d6308ae32923e0c6212c1513be277846f03bd19d62b88cc087bb169c67a8ce308221462055c7c1085e124c0a783dd0a6e14c41e1856f0cea13742628da719ea212c77c8455133a33ac0d080410ada02ac67280d527561dc47014ceb88aa358c1e1899d1bbe33ac95383e92a7d4a9e63f84111a51212e67a83c30ade52446b18457133a377c960860b0e2e212c3b08121018633ae9918d2899cb031c1f48121018611ea33ac3dd078e326c22a84570cea0e646728cfb29ea01dc6758ced189e0eac18c8cf08ceb0f0c0a789b107ba326c22a87c10a6215bc33a8eff1df119d61e1814f07ba124c64d845708aa1f0424e88550f6a4a9c6b986750ada05bc0d281a11d2e36e401e82c7257d19d624e884d111e19142d385310dd62a3433a96350d5a0a84b8d84010a495c6e2d38519006600f40908d04a54f26c43e7c56f1dfd1f06249814f07ba14c42ba93012e3a115c6b184c51961199600b8025023d0f7629883dd0f821994b8e47c187ba124c29887c128ee3ab42648d9719e614dc0a783c30ade10bc3e796211bbe4eac4648d1b18fe102c750846d254e14929d5c3c31bbe4a3c28085b908da4a9c2e848c999e615bc00b80411ab2117477f8ebe8f9f0fa420084930aea15c42b98ead1d4219142648d1b1b2e01341f1883f10761e6c41b84a501da39241008ddf0a024a3c02088271ab119960a783c30aea4c044d38cb724e2123c508841b1bbe54fa1eec7c10a6e053c28184932e36146c1ee93ab2e390f7620085390a6e14c41e187350ae60fa469e941525c6075428086a10d4a4d4c2cf801703ea08044e688c911f6252c4b383dd067219b433282f11c523a844bd820f07ce08843e753ab8872004c1ee93aaae3714dc0a783d72e364eacb8e571b99e615bc3108d7aa75733cc1e185750ade4c044d38d591bbe4eaa3e0c5370a621f029d5c45d25823afa701c6210ade555c3b086a109da167cab588e48f8315d42b78cb119361f0428d869d07ae3214679848b0d961d843108cc28f8315d4658850309261cd4662852508020fa45528d3d184e0bc4a3b85731d5a3a8424e8e0307cd053e2f685e50bd24eac298842d029e15d4658414fae365c7422e84550a8e15d42b7814f0a36320c1eb847f19e635ea0a7c503092615d42b781bd036e06fc39a8cb90cd232ec5468b0d154204240bf87c10f72227c0a795cb061e308c635839b0d521dcc3b0571d8aea3252b8dc4931df251dc75f85a72e3614640198d38ae37104469c53ab8bca4eaca3b8ebf092615c46528cc10aca115c26e8d73034236e29d5d3ab0ae232942ff8b8aa75717942f6857119aa329422a845d28ee35642b185650ee24eaab8cc4e70a62556c2ca84acae2f116422e8851008635b2b8ad53708ea11ec04080cf005154562f185e50a79531e69684d51a094c366d984d51e093c7e26684db1b593c6e2f2859e9daf116c6b94d5d8072109442083d090bf3574770885f1dad10ae2ba857100f2177c2154f0f8aea15c42b98ccb07d232d277fc60f0c2218843b886dd0ec2377e3508dde9dd30fdc69684e71a513b5615081209d8b3bcc2738f049d37116424f4e7d803a047a71ec247263d386606c8d1a9beb17649c14dbf8082365a6bcc4c109b63ab452b8d969a7f010471e486d81020104056486b810202b242fcae91b41212e2b88561194910962ba85710849157e0d088628abb191c15982848a3313141e9930d093b15c42b986450939127e2b885730c8a130424f886b0939127e2b886f30982157224aceb3082a346a249ce9b0926157c6df85710ae61254762803d08ae114c22a843f1af23c6c78f8ee90bca385477f80e7098e127c41b882f07a616ac6fa44958abe36fc69f926f1af2125477f94770a323c3a413c0d929a914662b98143097a1464436884d10bd1256249845d088a116c78f8ee91e361794962955a892734fc73e88271d8a3a6c2af8dbf0aea15c4017884b0926125431780d91af237d415e9515108e38643c987d5298e509c2bf8f1f08464bec7744e19828200bc033804b1c31212e425879b1cfa157c6df8141104e3b1474d94a300d23b5406c8419256635e2a8ac79b29463b5499bc419256501ee03d80810fc920ae2ba85710bae108a413ce7d0abe36fc74d8827266e3c3a413c57309a6209c0a2882aa66f4cdc74d85750ae6) (ReplayFast.packedGroup 6 0x2ac0a68c892cba0f143108af1094e54dc4e488e5091e2672578c57315e2333a644c41b07b92bc62b9965d119328642b4c48f194514ce2e78afe87bb053405583dd0a6618841e28569086a588464445699e860f72299c5730fca11d406384e71432322c2468ca287bb14cc0a680ab0ad21b841e083dd0fca1f3c0e789d109db1b742a243dd829a02ac29985690dc20f0453c84930ade1d3c3ae862308e6360c2a281c309da265c1eb8c7f1dfe0f72276c0ab0e9e360c0a685330ad21b8427683c107c20604464848b0c421d3c2a38a790e7206f40db96210ada2c2c623954b2a6e030c3308bed04ee4cb41a392bd0f792326055874f0a8a059c0b5814d0c42188c29985690dc20fd41e08a790926272401483d7194e5a8c4648ead109713246cb45698ae6334c64586dd0a8a328c0e7848b0fca188466745338a3e02ac2b4814d0dc20f0429987e50f9e031c2dfc99711ca12344ce4533829a02ac29985690e9e360ca3a4569815605341e2851f09ce129c23a965d0c4254dc2b3c99711ca12444e4453387c23d0c23fc47508ee1d3c9ed43e18a7a14fc3a793e2829b29e405584930aea15cc65989a7135215a465d866919721a7423f814d0a7a14fc28e81cd0b7214020a6c4930ae615d46598a790ad232ec3348cb90a3611fc5508c830ce602ac2818497094e05341f084db1096159a0a6c5752702312c64189a9134e0534586938b0dca51443ad414d8ab2053223fc5750ae632cc2498a790ad232ec3348cb90b7e129c2998af108fd20de30e8d7a88ff15d42b98cb30a36320c34e89a9134e29e405584930ade325423f88370eea34120a6c10902992bc62ba85731966124c53c8569197619a465c851b07ad20ae71a92d6830305b49c8414d837a06dc0df8735069e2bc40c0882b029916fe2ba85731966124c53c8569197619a465c851b190626a44d380ab0ada325423f8d830b7e14722b4c57514f202ac24995e10dba32542b4854528ee059c694c575161a2a8441b81091d4e365c222811f008235622b4c575092602ac53c8569192a578458686dd0ae632cc27484a71a521074550883702123a9c6cb844515d23562694c575192a26a44d3856f19060f5c23f83c90ee2341630e8ceb99e61d822b4c5752bc22c3436e853d0a86070c0e885730aea32cc2818aa1021233ac28d8cb90cde15a45f9830f2d1e31aa675c5730aea32cc25384e90dba26a44d3856f0a4a1b2c391953b0ec129e62b88a79198105462b88575196a031c50d849100be054466a4ce3ab964ab4aea4a798aea32c40558a1714f211d41e089b10f9d29e631080ab142e29e46428cc30916326a53cc5750ae232c44d88cc113660fa43e78a791913129ca9b4a178ae632fa415c41100ba3a9c221882b108e37643ee942690db0dec1d9485f9d4e114c770483b887e110475c483788a6131422b843f09ba217a3e7c4750fca139c1f981cf0a3a1512370ca7908e9147637086e50b3d127e2fd8f14815751dc1e1851d107602ac249849f106e1f3c2ba8c950ae232944ce851d01560f0c24984e7094e326ca9b84d708f635b406393231a6520de2ba8c950ae232944ce87cf09ce12a42538c9b2e2a20dc26b80411b651f3e64d84c509ae3bca24fc83b0a3a02ac1e184931d72127c6ac87cf1d5a285c74d8ebe8f9f15d464a8571194a267427384a9094e326cb8a88371b7d127e24983c30156147441d8575192a15c4652842d1d721f3c75f86f3093e32ac756952d09ce11ec0638e1914191f3e6798575192a15c4652899d0f9d20ee28e84930ade21b4229845908b63224a368cf31d7e17946a4883b142f02046db8d490bca33cc1e1856f1d5a130450b46f78b52130437b82c52c693226a3b8d5890db51dc055851d0786124c75c845508ae3c546b685e51a924c0464480ab0a3a21b47794c8999f215bc2628a1793623bfa436c5e51a9233e42b7883b89d214ec960860e8a3b02ac1e184930ae215cc4368ca3199626ec216842f197e147450b841b282a1074644883b1b663ae4779845508ae03d478a8d6d008200a49e0860e991315cc65f845308b2116c2ab85550982365c75f8d591626334c756940b033e4ed42588e291d06314c18c8e488a3b15cc65f886d0ae2332c21689bb194602ac1e184930ade1474645843507ae1a6c1e4846d1d7233cc3658c891af133362b98ccd18e609b450c848f04de333a666c73d036e1cd473a4c898dc21d8250bc41d106d21b62ba85731965212e2058d32907713142648eb928d236ca41bc4dd09b63ae22b4c73d036e06fc39a94be8acf136c2648ec51da1146639e81b70e6a0c3c35d8b9d2d511276063847a87c351a46828da70816139c6ce414f991a12442e58cd48157053c2e6814f015614c4a3b841b080215d42b983e11d5a34a47648033009a0f8c3bf8829264a4bec77c43e18926053c20d9477080215c42b986450a320f8441f883b0f3620dc24e84a5098a132400280091a36365c03280d501b221b46ac45199d42159c69043e18aea15cc1f083e30afa000402685191a35159e01985a70a3102ae05585710ae6332a0a7c0ab029e10d62ba8573194632cc645848b091a333cab58a1887bb0f7422a845d1d5a35642648d97008258121eecebf098a3be20a7c0ab0ae6328c05583c30aea15cc0a785310a6e10d46598c8b08da0f742b3848b199d)) (q (ReplayFast.packedGroup 6 0x1d82254c56f19e65c142b88573096e19340768eb9094a14dc42a87610fba1a74a338688892b3afc78484b909963be42988f14886b02ac24986530eaa57e43118627086a167a249c7550c7635e221ac01710a21884b1083e9083d10ce28e87610fca1a84216859e884710641eb43e388861154753416b8e8e1d14b7a414d8b1e164c1f98dbe8157053405584930ae610d41f18423086614640b583c509520fa429987e50c42333c2e78cd10cd219bc6698bf9018615a424a453387c615cc21a84a907d22ab4299878307c6032c2b9843509520fa44dd816b078a0fb407a80290082124c055814d084610cc28c84010cda14547598edd1ad233346ae4783886a0f8c0b5843309520fa425884930ae6173c66882d70cde2fe2254c0ab0846107c21a416b892602ac0a68423086614641f18d05092602ac0a68423086614641f1884b086a15cc1e083e907da0fac4dd851d1af615143f2816b02ce18840148ccf00823964464443387c610d42b984330f060f8c055857309511e0e1f1814d015615cc1e2883907c610d42b9843288470f8c21a814d015615cc211878308660efc2b98839997e129c4d88dbe8f0715cc05583e3086a108c20c84a99af232fa219c3e9197d108e2118493015605341f18433077e10d420c84752cba11dc3aa849503aa4b341f186210ae615a466744958ae6239450c83e9094e36fa211c49301564c74211443390a2011478f930d0a62108e21184d509923bb2211cdad0976369a1f1c4350b8e125421a84190aea02ac0a685731966269c4d48433080215c428e84a9094e167c2e987831d9a34b476e804d07c620e442284230856110c71985e71e111e0e2ba8493015612546588783263a531a3c1c5751962124c26a85750ae610d424a843308321004937931d1a8636746d08445084a01343c183e2895315140e6841909f510ce2ba8cb1092a15d44d489a70ae632cc21a814d0156124c25485c71c0a10ca254c493086a125420c937b0aea15cc65980ab09f613e4b42869d1542284465c931d0a2a531c06c8d68886712a425385310b3e10cc01480451e3e4c3224ac575029a02ac2498cb1092a146628c84d1099a12ec75c85311d59146675984c509ae3bb42988f04892b15d42498435196232442b985751966053428c84a9092632c4af084948a3315d424980ab029a10d420f85b90ae632cc65889a71352147429e8545039a059c27e869d197219a428c8cba992332ec33488ab8b9e32e228cc14d092615d42b084959a52325221ac0ab0aea10d46418495092f146420484151a4112562dc8575086a320c2b98cb30156124c1fd8011092a57f434e8cb90aea320c65892990a223bb42628eb2892b0fec00880ab092e4a6468d8ee908223aca21ac14d0156124c2b78495078a10d42538d6d132e3214a9b8dbf09e60fcc28e859f085a1f940ed80c70ec2282c4558c8f091e31fa455c56f11561dd46498669192136fea9b847508f610b40ea93f30b3d35b61eb8d1b015635b221ac573086912562b98495086b322c21a85b901560ff400892991b1f346c6b6ceb3082234b268dc415081e346a675c1cd03aa54d42a24495829a02ac6bc84950eaa18ee3a7846d287a13f224ac0ab1af20fcc1e0814d092a147400b8997133a23ec94c89b10a260f247594495815635e46c784f70ade075c3b0814d03aa1f9421683f307824aec2498dbf092a2a5c60d8c7f0c761744647931b0eee5a5c649946f060633aa31dc7750ee232446498669190912562b781d70ec2125495996850c82552a24acdbf015615bc31d931b0eea1ddc3059699092a307c54d9317060639da31dc0ab092606dc2e887710ef218ec24a8cab18ca57c460f8f090dea27a465444959ada12526dfc0ab002e265cb10899d11f64a643ba863b139a35b4b358eb29b1f02ac6bc83f30782053427e874d0d4235ec3f2842d0b3e265c0558d7907e613f40a6842d0d3a0f042e88ddf133a123413888e49af7073c2378544829b15c4055814d0ae6332c2ba8cb51af23c3c6468ca50916123466a8271143535e627d84f903aa1d5423d4d338212024c6a14ceb8bf639da53cc3eb0c4e11ea436c5131a59053653c85710ae6332c43684f3029a32340558493194a122c66a8ceb1a6633026b6c40f08aa3c22699c3c926b60f5c75984d51b2d33ae2b88ca5191a15bc32d8d3319820f5c66b83c90eea33aa699c571198215bc334851119b233dc3b8865694f315c42b98ccb10da13cc0a68575196a02ac3a386210d9a582a436c571029a32340558ab31982144c28ccecd081634b20a6c571198215c42ba8cb51e1e02ac2b98ccb092632940a68cd5091e286c063847b0eaa5844b4284fe829b3c3c2ba8571196a15cc665862125c611d4b7b81d5010a10ec66b92cd0bda1794334866f0e8a33645fd932f0e4a0dfc2b240ab892615d42b885730a0602ac53c814d199632d469984e708ea597423b87470c42286c0e38cd50922323428d8ab319ae19a4337851919b22fec4368c749a6702ac2ba8571029a32d42b98ccb15e23c3c6468d330fca031c50d84911ada3352425c84b1d5a13746d3484b898a212a6b6c5cb0a4934ce0a68571015615cc6658575196a2bc47878e0295e311d423b875507bb0754280414d815605341ee8af10836341623a84770e9e32260e7854495e305340558c8908ea) (q (ReplayFast.packedGroup 6 0x358cb82415181fa285a0a7c89f2b05049e16f8cee81fb0544356814f015615c42b98ccb01fa049c1918b130d0a10ae32886532aa90c8e2b98cd30ade156467c842b0ae6334c6678ca32992127a093c0fd02a21ab40558127296a52c20b3c16d030212c41914127829e15cc65180ab01fa054435686850ca619442b88573029e332c2b7856d1b06049c9bd93d51432123c66786212e0a108c0ed847a824f15c42b9814f199602ac32986511b0603f466981510d5a212c3e08621199e17ec290849481fb15c42b9814f199602ac2b786dd0a22049c2b0871b194614cc07e87e508ea076c0638d7b2e0a4d3400a94d110a240f207ec5730ae2332c6518561162602ac38d85110dba26ec4de953701fa194c5fc8545021a059c1d3926d263a40f2299c5710ae6053c66580ab02a21ab428881270a72328c2b08b130e361b7429d83a7263a349c19a8c530a662fe41a38e8308aa3a5a299c5710ae6332c21686dd137626f405586810a66167a29dc5710ae6053c66580ab0a22049c2b096b1162514ce2b7884b2aad0e9e6dc845d08aa350c9378d96824f15c42b98ccb0dba26ec4de856f074e10b465185331626155c748853b024e50dc0e18c5306820ecc639453b8ae64edcb588db28a671b740b18a8d0ca64edc2cf95370356071c0e496ed08f514462b8857319961b74055871f0e3a0e9c651880126f610ceb8b84259dae3c521d3d5d30ca60f821b0c16d06471ba419a4151829e15cc0a88aac837b10cc45a8825075105460a78aff0ae215cc66580ab06c22c4c0de8bf902160c8c6698a8d276e0542191c573029e02ac57f81bd17f20c8c1af8b8886471bac2b9814f01562bfc0de8bf902160d84589857119961a2c32886530646555431096171946333c2fd8db903463a5a191c56f0ca2194cb82955519ce068c67841bd8ae60d8458989bb137a15c466586630e7206f40db87350d0619fcb7e8cd32a6e31cc21283a725e6314c21988ad116a20344128323115209dc18182f7185910ce37f855519450e9e34f8c2d19460c0c2aa8f13074d10962b98cd306b22e221b0c5730cc61ce40de81b70e6a0d845fc868319a620e41b18b8886c315cc084816f0cc61ce40de81b70e6a0a84090815119a60d8441c41518ae626ec4de8571199615bc36e97072bd230b417f8d8a829f10940ea80c7086605440a7442b8c421e0a0a7c5711436335c0a7869d0a364b320a8c4330ae2054428a8ab282a315c42198151191a0fa405586630e7a15c40db81bf0e6a2acc2888c2f060e58b4aef8bfb021221f42158b148a2334f407f92c882a310cc21285110ae205445594433884a10cc239853b09d2140423a8531085a1a9434e81db0ade02acb8285330ad216fc4224ccd84ae32465ce86b4908b0f0c6df45bf939a145447d45699e0a114c22d8eb326f635a229dc433084a11cc2808475085a0f0c352869d03b615bc0559705018e1a142cf8a8d133a239447d89130cca59cc699451998fe282c2478c8e8a031d342798d7a88e7031c0ed81d50ade1d8423983c107e60fa42df851c88e7140429d847488671d5421281d508e614040558653078a031c31186270a321884a9b89c9091e2392212c0ab0cc61cf439c81b70e6a1094281863b086621142b4851b07d211dc971847b078610b44ce8a9b19523244329859e992334f4b6a8c1f0a8e0c1cb1286b7021222745858893151a32ac98b86fa94d31b242924995ad4231da422c42501561b244ca8433084a149405583e908ee4b8c23d88450b3a2724344848f01862392422c3c3015621146b186532a6d211621783c307d2100436e80ab0ae60734275928f0a822a34015871b0e3e03f4090841d108a11547508e831c0e365c1f3883f1bb21f741619426932b10cc21280ab0ad2146c1f4868d282a11dc971847b2992213c4ca937b263a1a1432996d51ac614e42b681c52d0a069c1bc8274932b10bc1e188010a62358c94793171089213e2ce86849003200442748c98ade200442587610a6e213e75c84551e29212e679845519f5211677c8ebf098e115c6dc80411ae520e62ac93dd26f9200622984591d7d1f06055856f0f075c14342443388661e0c3f284770c4615c44df96de8f0710cc2b883c30ad20fa44df953708f518ee31383f308f515a621284a58a4a1b240554433884a02ac331873d0ae206dc0df87350ca610cc36480ab0ade12943e09704894b194c32a86430ae215cc1cb839b00b633d467680ed094a2154677880114d252da219c5030a360fa45598cd725c634f466a8c2f060e577c35b962d0212229c5fd8b15104a5aa4215d6f318e9109605585710ae610cc31d86230c4218ac2b486430caa194c6bc83e908da323466a8ab30916144c76e8eed1ca603b4252884f108a10ac2128e332a1a35a22b4c7552bf2188caec83e90ad24a6400b96de8ad315a4a9b463b886611ec1f483d70ae2363c64645698ae2363c4ca443587863c6a219c0ab0ade10d43f2847b078610b41f483f307ae10cc24a84a90b3e18f4b1044a9ae0a194c31d4433886a11ec1f483d7086602ac22a84a8886711ec1f983e90fca10b41e180ab0ade14cc2b4859f086618ee32781d709f915a66c789928a670f0c3298519933a167a254c7e508f60fa41eb83f3078615bc6798eb32e0a10cc9a982011c523764724823d0b4a12a475684f30a76) (ReplayFast.packedGroup 6 0x49c586806b026232c40848d8b008a047a0dec5730aea32cc331873d036e06fc39a85030a3632c4342868919722a8408495df060e0c3c6118c6b0d524b24733837b1a4e312c6c8834b16f505ae0158575022a2c342b98cb30156198c39e81b7037e1cd420f85030a3632c465c8aa10212577c18394411845049e18388aa822b15cc2ba802b196605ac1918d8f190604542c783ef074d04561e4832302d615d40158571196a049c64a8561196226a44d380ab0a3a167c3298d83260206f43088114879300ac2ba816b0646363c6418571196a049c64a85611976151c05586630e7e1ce439a85950d0a1a2cb7e8c6b0b9232dc2fd86fb110a5a321d3c575005602ac2b88cb5024e1584342868b2dfa31ac2b98cb30d3a05ac1918d8f1906325439f81b72d964fac1f185c91542308c65b83032d7d0c8e0b58575005615c465a8127192a32c42b089a9134e15bc1919271190632dc1e48cf3074e16543728836874f00ac1f0930107c60e9a1f0c1bd074f184475f43238a0605ac2ba802b0ae232d40938c950ac232ec2a38573196602ac331873d0e721cd428d8685197254cc55085950ca2194c6c19301037a1bec459889f0d6e0c1c9648c22837b117422a8d5882d700ac2ba8571196a049c2b08573196602ac1eb8851002605ac28d86850b2a194432984391b0505ae01585750ae232d40938851002602ac98e83d724de32542b089a9134e171c28e8aa102d636dc6c186530d0a1724309416b874e05ac22e8cff028635a20b5cf09028634e2093c12724de02ac093931d0aea00ac64a8571196a10cc21581631352269c07e858d02d5049e055802b0aea15c465a842b02c626a44d38573196615bc0938c95100203f42c686a5029a06b494381c903de28446bf848f26c232dc28d861d0646367c342416b835e053638e8610824f02ac01585750ae232d421581630aea00ac4d489a70ae232d464a8801107603f42c6930110bd03f628e84350a8500ae0de80fd0e8a0f84afc816b024e00ac3a3814d08e258842cf842d0fca031c239d54b0a3111c607e802b064602aa237ca97084b2ad424889e687c315cc4dd89bd024e00ac07e87470156328c1918ccf091e122c50c8c8b018e4e32191c775064506f605580fd0d8e140c01587450cc606dc2b981bd194632a4342877318ca21f4ade8c1e837b02ac07e86c7005606f4191c7710d0906f605580fd0d8e00ac0de87130d0906f609380fd01564f9c0de88010e2251ba0dec0fd024e4f9c01580ab26f65c5c34287110849049e2b885731996049c1918c2f02a34b2407f92ba824f03f409381bd02a251e2191c57101fa049c0de86ad005602ac1828c750ee61a120a8c5710ae6332c3a3874507d2054455980ff19c906f609380fd0ae20c8c66c8773037a31d2191c3e1024e11bc45388251136200c07e87430ae206dc0df847118ea0c8cb33447181fa15c43bc8cd50bfa2e2a1f0c12708de228c44480fd0156198c39f87390ae206dc0df873507c218d466a43e18ee21de466c83e118e911be05586630e7a1cd435a43e18e86226c44e88a71006224c41286fd0647511c19d835b06862fec58a8c5524fa585413b9551185d06f605586630e7a06dc39a8ccc824f03f43a587470e8602ac2b8856f256a335a015c02b0156194c07e87470e8a15c42b98ccb02a20fa4646812709fa075455987e5037a15c44368cc0837b15c402f8d8f14364decb424127805615c407e87450e8e02ac32985731996049c0a8402b8156194c07e87470e861d142b983dd00561504aaa81cd064606f427e8569197e2c4c2ab8ef3097a12e46d9931d1d7106f619180fd0e861d1c0558653005615040e7847b0b2a06f440087110c7e182a191c0fd0e861d1c0558653005615040e681cf08f61d142b98ca3024e13f20dec41707ad00ae07e80ab0e261d0c39c81b70e6a15cc015856d037a0c8c3638520837b334c65f86630eea1de43468c732c5639bc0de43dd88ea35ec3f243238ae6333c6698cbf0ca616546518d890c1617ec2a28115892a3c2477c931d097a36e2015c0fd0156194c2ce859b0e8e1d0c3a2815107d235ec3f2842f024e13f494780ab07ae1c4c3a587470e8615bc2b692b502de00ac32986550c8615cc34685170542046c7298eed1d6636b407284c709421eb408a41278d8e049a0a8c3dd08f5049e1f4852481fb02ac07e815107c21944329864f024e2bc41f4867519d635ec27e87e50c425b9a093c0fd0ae2330421780ab07c2194c2ce859b0646054407e8663036e1cd464d81270eba188423684711ac6124c6618d3d038a04d4281848f0916309c5528a15190a146c66280e1060e4c1cb12856d161e030c1f9c10717e9049e32a856f2e0a0e6c02d8ced024e309a1f0c15101fa0f8423783f3136254dc3e7842d0b3e1a94239863a87e705441f0846f01fa15bc4d883f288df0f141e183c10dc10fcea9b814d1b7e14742cf842d0fca076c280876087c303f433a432381fa15c4660815101fa02ac19183e108fe0f1432983f3136211bc28e93e488df188cb6f432382a203f4055856f0646073c0ed847108de5c14239874d0a8213a44d88844864710b40a880ab0c760c8c3a6874f0ca21b7423d83e9093e005c4ce92990c22232224fc3c30b3d0c8e2b780ab02a20c8c31d842d0786167c07e89b08647194c2a081cd03a2)))) (q (q (ReplayFast.packedGroup 6 0x16c1c6839b073a0e5c1de8e470a322c8c59f81171aae0a04a3181031c4e0c6418d82531d020b440cf8ec3158216a432381e7040a05f43e987bd0ff61e340748286822f0a846eb80370406534c1cb839b0a322cfc1ce8b23077a391c15084971bae0e643e987d70fbe20d443d85110012056407480e501da36541d08e27268e51741188ea51d7a174c23f85a51a8a4e14b878605017e0d0c368811687433aac1cb839b0a322cfc494839d16460ef472384971bae33cc02d838d06320c7412a825304423a041688e611d8616a410c92690b663a7c299850309ce2d14271885d10b21f341d088748a673464730839b1d62052451d45119bae00dca69839b0a3224a4150851100b5146653883bd8542125c6eb805b03f20e641cd839d072e51c403b8eab006e0ef428c8d950596530c1678e611d02190c2ca8ec3046216a41018e270fa61f6444085330a7235dc592453986860c1433b453385420e6c1cb8b3f068619dca678a3a8a330e6c1cc94711d560ef46eb8077006e534c150851900b514b61cd839928e23aac1de8dd700b601dc01b94d30a33039c288d6e91a31125e24b83990a020e5c5a58e61060628f2280c05b093e01dc4488e46892f0e641cd8b3d093e01dc14084971c8d127e6eb808f049253bca2e8ebc892f127c1cd8399167a125c7408dd70a020b447618c4d00623462280c39b0732375c5df84a5854a398224fc39b07322cf424b8e81094a391c24f8e60894b038c1cc839b28e20a5c1658eab01ce365224fcdd7000a0e641cd80e5054a36545df82d11d8616a4683855c892f375c12382391d7a517471344958c924bba249c5a529e253ca23fc399268e518c75284511aad11c61cf8b928867115c229904a885710ac863922f098e495a215d0c109a612f491443a783d607b44f341bf8bb2181a0a6cded037e3aec0de814d1da506f62bc857b083213ba0a6c1bd2a0e3b8c234814d0af62dea0dfc1bd074e06fc69a43a78aee15ec9859508837b34d46b783a71e3a16a40de8ee3029a00dc10387db0f4a4b6c71b8e8510e23c5a1f1c0d91c35085e9ec888a837b0e9c78e85a91ade01d41dd8217006e05340fb820707c61f4c3ed8ebb0efa1e640de8db501b2212403243a7842e0e9a1f1c14d0b5610ccb6843a79ade0e9ca9284451dc50e9e6b7875103a60e9c77192db1c6e01cc0df8ebb1de23bd41de83e301c606f4076842b1b690e9e6b7814d077601d40df8ebb07c606f41d3442b9cae0114a408655059e049419b83770d150f8e01b814d03ee1e143d092de874f35bc0ee81cb0af636d402292990832038476980d908d227c20dfc14d0b5610ccadc414d837e05346b741bf9a6a06fc10bc04b1c2506fe1d38ebb042e3b8c2158f1708920f8ca6e82a11a6a091c7498471037e592c06a87e11bf236d41588d611cad10ae238940b04a2085c7718d3507c60e9c75d85ab007e384c025843f0856222c41488330fbe1e6c10a806705fe39ca238c2171dc634d41f183a71d7616ac01f83b703ee38dc11c823b00f23a4c6b7843f111620a4419879b1c26012c215958f00ce1df415080d5020a1f846da4217837e4b6c71b823d042e2f4c78b43e3874e0f8c75d4433880215e42bd840709de3b4a1d3c3a7080205349598d6e829b06fc124823b048a053478b43a7874e3c5c1248d6f008610cc7698419253110ce0df83a71e2e091c74982491ade1694219951d1b6910ce69a804d295a39ca1d3c1bf24de35bc11d8245029b38dc74985e7029906fe78e83a71c6e08f411c823b1e2e3a4c6b781bf05420b241598db525ce395a0dfce131c6e15dc6a48ee30bbe0eec78e81bf0b5207dc2158ebb1a6a00c410487d30b1616b4219442b887e53741f1c4111a690e9e78e92db1dc60f8c1d38d6f00ea0b2401d81bd0b5207dc70892db1dc60eec3be8e13009634d21d3cf1d07c60b240de83a725b63b8c1dd81bf0b5201fc21584711cae11fc72a85ad0866384a23fc2c9007616a4708447180fe0b2401d92db1dc60eec0df85a903ee0c9c11a85d30b1a384c219858b1c2110ce2bc857b0b663b4c20c83f6885701fc78e83e3059200ec1d392db1dc616a475d84dd0856395c19394b3086510ae1f18f1d09ba0b2401d81bd25b63b8c0df85a9085610ce78b844927322262215c2c9007616a4a5983171b490f8e6f583a71b6a3c5c1248d6f07c301fc1e4c04129b50e9e3a887491d261c9c1238f170bce0c8e31e860c842f08f411c94931e2d06f607380e5037906fe3238645037b395c9618ef4837316ac20995b8836f01cc0db857f0afa085c11241b7840e06dc3e98585108608920dbc583040d049e18082790d261b4c3b1866b024e226c35a4127900620340dc41158a9a4fdc3e5852c81571a7427c406b861e59e2015c02b015615d408a806b037a106c5508575161a173c2ba8cb1197215cc65986630e7a06dc0df873502120c8c28a81271b5a308c69392c8837b15d40158c83037a12946c741bd805601ac0b5d299002238b2035c575005601ac6418497094a01ae0158575022a2c342b98cb30156198c39e81b7037e1cd403586530c9e34f427c8cb118462a8428d8cb9060e0c8a035c02b0aea045458680ab02d606f42ba8573196632c49f58c23161a198c39e81b7037e1cd4550806b024e32e4191c1090a2a577a035c5750ae632cc9f58c231542) (ReplayFast.packedGroup 6 0xacca2e8e310476013a09fc4d72571043e6f3800f1ca20acc01f85ab00163c1c1e38d670502043c74683ab1a7e3c0c76d889509ae111c5e0410f80163c1c1ce940b1c62003c7288647056600fc2d5823910ce0c643e987d90ffa210c4408eeb26723b6c2f28d491c2a1f2ca5e8f0280a30e641cb945a809f115c988400f801e0f1c03b800b1e0e075c0ed874b039207441cd8759072e51747188e6d0d9a08ec127400fa8e63bac1e380770b560e641cd8663290219546d5829929ae131c1668dc71d19002e1e3839907360f7c786800b1ca251cc03b94810caa379c77584631b560a6412484c705424c42005cde70016210c3e9800f1c62168c01f823d009e082a005cde70016023c0078e310b460f1c01f823d0502013c10587d9102e01440b7819f03423a3478183192cdd01460078e31047a168c01f804f04161f5c43d800b011e0f1c14083df1e1a302c11e86eb00a23a3418c86f90ffa4ce47818eeb1a063b6a028c399072e2062027c00b011e0f1c140800f1c6208f401f83df1e1a168c1cc839705420aac746819f18560e1478186eb040e117c6fa400b801e38c42ec85a3076e016c6b384630072090c0398de7001605bca2b879d0f4a210c3ed8d512ac2043c105400b801e38c46b38de7009e3a3403982430072118c2ec85a3076e33dc02d81d703b60e340e481d100a2210c6a8956106360c7412a810f25ae4e143ed87a5014239b416f800a821f07e413e827b0b1608443be405187320e5c3e98879041606fc15086eb0709013ea2582ab10861f4c96b400f801e00e4a318d66801f003c746839d0732525c76d844907be3c342d1804f28c6359c6f380750496175c15592d7270a1f4c3ed88350f4a10a40508527069e51243fe8eea809f003c746839d0732525c76d8dab01ca518c22483b700b607e46b3824b00ea05d4050879d0efa012c695400f873a0e64a4b8edb08920f7c78685a3076e016c0fc839b28c6359c01c80750a5636ac072800f13fe1c7c781817709b22b545769357041a4c9a007c39d0732525c76d805b28c6359c2958dab001e33dc0eb81db071a07240e8816f1cda0b7c2ae804f0492379a027c2a705be039403a80390892175c2d183b703f202843ce87a30f4e1fec41a858b0efa1ec4405887f050610a46a286d50c920144027810f1832056c30d813f06ca4bba007c39d0732525c2958dab01ca518c6b3805b0b663b2c007821304221572007c39d0732525c76d8075007211242eb85a3076e016c0fc800f1066211ca8983d10852351477584010a4e119cb7782308abb0e6c1ce8ba08a573b6c1ef8f0d0ea607445e285431e0651247758529097e22fa1efc399073a0f7c2628eeb28e639442958de70aba38c4a4b94630b5f3b6c2718d668abb379c01f83df09ba36ac26b8f03098a3baca398e510a56191c2d183b700b607e467b838d0bb208f410587d30fb61f5c3fd858b0f4a21ec2d786ef2a4e1574075831d15d2359c23194570016181a377c05b03ae076c0e481d10cf30b7c736452b8566379a1efc5a3076e0e641cd839d0fa238c4a4b8edb0bae1124a318d67007222bc03a8829106620bc41a87b5110210a46a287cd1b560f7c15082b5058e394474682990b2a2c421efc84d0bae016c0fc8cf7071a200472894731dd6191407384a12c6a14ac1ef858b0cf2044c34884e50dde16bca4a48018ff607e432380e50b161df410995268f9b1f746f3839907364b5c15082b30f991f4622a8de707320e6c11e931105421f3e16482b31b561f369f68e508f97131426b8eeb0a623c0a3e0c27923511eb62bc93ac8f1b196414f4789812e2e523c2c64501ce4dc23c1c4f707fd1de6077812286530ca414f47758b52382a39fcc3515751cf61c9812b0f991ce655a8a9b09022a8239ac1cd06691bee3b381570aa62e52378c6e32c0d1b8636f932a824f0d2409346758eee54a231fc22f01065902142c64706320a12271c5a509c518eeb3496868afb15f48268455206917265f58c9f17dd16fe2df8b2f153916fe185830f14bd16c60f593cc8b0f0efc24b903c8b07116c22c90328aff03b4b89457d88ae117491b456f8bca10ea2b4c5c50b3d15062cc86108a7714ec807843f202114ee22b844523a914e67f082392001026e9eb809a88671154219453384963f4a296c52d16f20d0c5a7452d86b20cfc624447181fe512416a424f88e2093a28cc4b909a2410a288d1d923d2131c848450188ba115481744e3806e092441544a5a072411c222924a893f17fc3008cc8892f165c30544958b1a174223fc1ff04c50ef634f82f887430a3417a42878ed604b495796f884335b048cb9129047640ca005c03704061f4c421956104a617642d287d710f61fec3ef87dd03f2386c77b81e50eca0a1c10c800b00a212543e842878b0e16c4143887701d207021b2c7670ec60c4204cc36901320d9437881ed25dd05666a888430fa653ca08bcdd7092e056408b83a129a600dc24f8d95077a391ca2c82c90a590ef602d839b05620ef423f8b2c893f375c1d0803729a6056408b849700b60e641cd93ed1c8e0ef423f84a5165911fe0fc827f04f208344918788877b0e6c1ce8b2104f22c8a1d0c159022e125c1cc83971aae01dc14094631c8e389c18c945b1d01056624b839b073a127c6ab94630a02389c10e8ba0822f0a8424b8dd719e6)) (q (ReplayFast.packedGroup 6 0x476242cd1ad056647ca0dbc037036d215e01885a529351cd614582f705ea1d3439a484b887e5372422c19f015120ee2d1948890734124225924c906f5634033482f8e9a1d0c366482b8ede5a2a40cc2ff100716ccb3b4801877e0f149b792310ffb432426392588fa31d3439247bf87820f0cb2e44ed87860f14276472d8a0649d2324c611207915d61e083c30c910266133872c80a30264028417f8c1e40f205cc1e5135225f447e89b30aea02e41c881550fa21efc0bf47d187820f14095812d0f9f25a469e89bc8f9b070c1d947cb939e1da44e5472d84ca1cb23dac3c3078a37ba3d1c48313511e2e34e95f88eeb0a2c16a472d84d21cb23afc10d0ce657b2396c8d90e5a2614244898c8e5b18ac1e083c301a211f2377c1cd038a06aa36ac3c10786188423e46b7a4aa48b426292608cf319e490b918f047a446a33cc6790e5a44fa33cc239048e468a33bc16327d119862aa8549138d19263108474877b0a2c1de460792c634f44d645dd84d208ca0aec15d023206aa2edc691061e50c442b86b68b5f07c41bc81aa830f061c16d4581ab0e44c22b5c55916150abe89591df057a42ca156c2ad058a0142156c2ad20c20abc82842ad855a0b1c87f455d8e2e1c343b045378bc2178c3b043ab8b560eaa295c2bf056e4852255cae51466043453144318e861982214d1252266131c82d43ef8ca612ca12ac0cb04a90f7e33e859e875700fc3c583d2871b4f3c1c6909909a2429a1c6c4d309aa481a1c2c7731a9d0e0e8eb84bb23bd0da685984cd215d0d9e1b390c709a2433a1b3c4d309ba498a1b2c51920821314824431d88ae00e41e8431b88ba3faa18cc03927b10bae9ba867a85131a7427e428580ea0272141d53305a509f622a91f08183031c060843884f70f041f7813109fa12ac2cf425588621f92111c5ab2949084e95892c8842314c407f420d87d212720fdc149295d076e0258dfe839317b429b843a82e7022c2f882328223195c259410f81260442071c5310965026615982c5059241f2028c05105620b0c8da4051a14e0aac842404f845e032cb84400f8b2a1a2a005c0511e06002c7838de7009e3a3404c8d6728c638c411e85a5021e003c1cc839707020e0c0cf86eb1b5600ec10387d710f6116430340518132359c0278e8d034a014204cc00b1e0e379c0b9803704920264718807301c61f6c3d2845d0141038e6f3800b29e63c1a04cc00b1e0e379c12480370b4a043c0b9804f1d1a003c1cc839d072e525c76d838300ea114437593b08017379c0278e8d001e52a47868099001e2ce4a2e8e310016045c11d80e282e7013c746800f07320e5c3af410f87320e742ec85d71c62525c76d4099801e0e641cd87ce80a3003c1cb8399009e0e04746404f8016045c0e481d10676013c6d5809900a205d4071d26f1acd026693781a680a301440078399072e2b7456f833f182501460278dab0586379a027c00b263a045a007c04f1ca251cc77582a103ae076c0e481d100a23c340078e8d0596379c6d58e6d0b5213240738bc3028234aa007c00f00a23c340278e5128e63bac00581171ace4c746d580351be61ec43ec87751bcd01460278e510016045c1cc839b0caa4fe414f404f9bce0a841cc839d009e38c4a2e949728c616bc783404f809e3a34028805b03ae0e640ed81c903a20e6c18c867916790146123823904223c1a027c1d703b607240e88de7009e0b4473680991e0e0144124823d1ace518c71840999bce07240e881d703b6013c73682d11e1a16a4150805128ba38c4005811700b608ec6b3819f256602bc20080d52c1e34aa028c7590e961b341cd8397049d013e6f3800f1ace013c783945d1c6208ec02883bb1db6179430889330e42116c7814051801e359c6f3804f1e0e5174718823b00e636ac072803b0542016cb748d2a809f003c6b38de707320e7412480511c6208bc009804e80a3379c150800f1ace34ac96b87db0f4a21c2027c00b022e075c0ed81c903a20e6c1cb8e6d049e173c94c400f801649bc08b400b878e013c007800b1ace0a0416880508017002c783800f009e1c7404c82a119d102666f3800b1e0e003ca2e8e31047616ac01f820b0fb620c43d287d3106a013c04c844b291a527424383d081331c745e98eda801f013c6f3800f1ca200fc2d5800b1e0e3a34087809904220aac122820b0fa61fec4218073063207ec3fe93390b123bac76d82890ca614c407184b2821f379c0078e511d1a0aac0058f07007e016c0eb81db039207441ce8d67281638c418c82390b0239b204ccf031bce003c72882ab009e00fc2d5875303a20914230820b2e22558c3ed8eeb1b561e94a2494ff0a865264718404f9bce003c728803f0b56002c7838cf700b60e3478682b30c8e043c1068e8d048a1dd43e987d910861fec4408817009e1bac33b82110c8e0c64142934504460a241b4836705d20bac2ed85dd04a603ac0b98d70809f09140078e510566013c0058f0701320846a2e8e30813316ac01f87750fb620c409f8f030fb2205c3d287d30ff6210c122800f1ca2191c1598cf700b60e340398319050a4d14111933905120ba417585db0bba094c76d80eb01321f2c2b5420d801e394478682b3007e16ac0058f0707320e5ca2e8e310476082c3ed8831027e3c0c390820d09ba532c6d5420d80163c1c786800f1ca2) (q (ReplayFast.packedGroup 6 0x7fc00b860d0152249c1b196c4869308041a482d50f46213a1a4c95704de16741008025004216640ff801724ee1a1c3bb9529076604740e183310c1a02a41a496c518fa0bfc47847e384021f3e17b82f50f9b1d143e5c1c507651efe484809111a91b1ea1f85410d8d1ed696489668f475bf44b2478b8cca0b4a3c4c7890f1624ac1ae89088f170d141a389028f1324844a7834b12090d261a48921129e0d344ad43498f120d241af892a8f13251c1a289828e5f009400b812288ff252c13489c904ce11fa396d70307011c164bd83c5137d11fe472894b08fe1c0e24489a68dff5a344468f188df708040ff95668daf0d0c49546d58daa24644eb86fb13851b563b686d5123a27140ab8b948dab17f448186fb12750d0636a8903068224aa36ac33f06ae2422363c1ff046d1b064968991069a25c233bc1d504c511fe068862b08fd19862a986fe8c9b08042cc81ff05a609bc880917f0c9a08f430691ce8c9b501c3324649840241ec1599052878b05b41e2461b840207fc1ba93668c0f189413145dd8e0a1cbc38141b5803206d4999459b8e9a1d141b687cd0669165e00c8e59014e4ee22c8c62b2c91161e2d584112c1d15d620385a70066012c16f88030fc620f43cc88312846019424183d08a8b1b0436387608a7f068404088628a7b4dbc460872d0ff9125e7d2840f092d12de1598ca0892f10542048f988843134425d92268797133426584b724550f1610081ff0dd20ce204cc5450a7e1b742b64019813200621e1ce59034d0f060f593212a810efe2d383d284d744248f8823d230500664cc8019092209ac47340198032172c4e543b5a6d23e12139c71b0c2109ae1e083c3090a59744d442379e4a38ea0bfc8090fa902e63a787268133173c00c40938d3e0bea013c36f2a51008e01988368033267c04c8019046e166c3428093139e0efc1e183c512fa06042b189d3076a19a421f9234803305fc2ba809307860f1400c897d030215949da80b90046165c1358232803305fc2ba87b5079602640498027003225f41398869076a349c94e811e879702642a385490f6a27021dac3bf07860f1490f9247098a4942139c9c1084226a20bfc9cb04e6165c1df83c302fd09ce01180190162024c139885f07820f0cb2e80230b2e0ed49e393b4876b12044bb42738132273c2cd83bf07861a1424b82730cd217ec929843f246d09ce011801907820f0c2c384811356597405642378b221554330891e829f10fc92740ed8e9a1c9a04cc0ed126e273c0a7876b013226e41e283c3012625e40c089af0046165c11b89110bba4ed211bc1570aa20d5c3c4414f931609cc46f8575104902661e18023077e006437580ed0132262c13983cb015a40f204cc09312f2181c4e78763013203b42ba89a5029e120c46f414f871e15d44d283c5078606044d7854f0da215c413589490c3621cc45688ab27e103b64da83c1078612043df4093812626ca04cc601126d024e4cf86d50b36024c3428317139e009c0118597076a0efc1e083c3078a19a42aa8677053e053c04c823701da273c36a899f0aaa19dc0a7898b0126158c2b6853d0e865bcc324414f8f9e1d8c3c595f312d222cc182814e8c93267c049856d0daa273c334859b0d0a19221e6d57b207e488c22890348797165c30840eda4a2496c91a9243238646948b9864d01da0f2c1e685b30bbe4bc2324c597077e0f0c3248027077e0f140d2926d26be0d241a689248cef267c36a8555139e19a42cd80930d0a009c1df8019078a1b5c3d18677023e4d8a3d1c3c1078a34f44cf86d5139e19a42cd80930d0a15b4290878b1072068440046d7933e1b542aa89cf0cd2166c04986850b2e0efc1e186d724a248d4224861124c91b5e04985628cc3151c33b86608dab024c4e945918b22156c2ab89b88b23268c2ac899a89db4074223901e81271b5404986d70f6a151c27681530b36165c2c8827104da1f2c4c58341172a267c04b893e8dab1b5c1e28a8d122d024e36b83c5151a245c049899e81731e8c47340938dae1ed42a384ed039e0c5c05c87cb0daa024a05cc0b90dae13b40e1889d2d1e262a05cc027078a1b5c5468019023e26cc3da854709da073c18b878b0b360f041e1868910025a7c23e809391ce024c05c489d86821b5c3da854709da054c473859b0b2e164444e893e90d30efc1e183c5243e491c26390b6904b120c4d24607939e0f041e286068f7f2694b2e848f11bd1b5e4e087bf133e23644e7876b136615242cd85970b2215d44d493950dae21a430d8825129a24fcb7f88be91b3267c4c588fd11b1181e34886930c0d1efe3df899f1396123c47347bf933e1efc4d487cb1252270436bc391139e1f3c36b89b29253185c4e5453d87860f142a28d890a79248e1b7886c91fb15d43d147cf87820f1434886930f9d236613988e6919312f491348af896e42aa3c5c78b115e26f21c1c38309a212e48f645878786161a45fc26b11cd22d690884b9240d22be4d9850911f922ae1ac89368f1722ac281878b139d22ae47e8515136522a688791870476406a37fc6d10ece1bfa451c1e527c1227ea069432913b02445ca489184924462444c365205d2216124901490ff1a7c17b48778fbe200a43ac40308d20c744208d4490db058419848678b5630ea42fc019004602b241cc3bf078620e4918485d84fa) (ReplayFast.packedGroup 6 0x24dc49985cf0acd24de2e589338542167434449298b3a16642c981ff11ca27344cb893f131207b41859679082a0ed2492c43b0fc91c0e1009061210a0a9484b44878e06272447289a7090e17344cb4923837e4a549a8475f80be23c2368c6d10ebe24d248fc92b078a24ea34bc59d0b32164c3488697128a200449347a3928e1e8c493491d88fe07fc4d0897f13ae180404a821d20011c0e38188e4922f17f49cd4509970229242848b889227015caa64911a23e0ad48794905819e00a2480d4090c250fee2f285b908324a64008801307f60ff421d846d117e147496087610ba21dbca3748fd89f24fac350829a80030004004811291f300fc6fe889491cf3ec4208922e8dbb1b74392407d80fa58fa46fd3010301236608583090a1204b4ae883a2918301143fb45db805e300a24cc5bb2dd90f7e28a84990bb5006600c83de8ad300642b440fd803203f228ec0190a3922fe00c8dde9167006498348ad80324ee234dc0190d3522ae00c9700913b00649c9488d80325c1a43ec0192cb121d600c953690e70064a9d486d803250d2434c0192685217e00c92f88c530064314461d8032187241ec019263520e600c9302906f006494f482580324a3240fc019251d00a600c80288b3f00642cf44b78c8e12da404c37b128d1ff611e82491fc91fbe7e6824321a11f8e8a6823b1fdd1f060ff96ce8f7307343a683388f6b4efc86a43cf80720f3a210c4cd08411e2e2d18874855b0cec15644a98af212a23c4d2732e151e0e2de8782865303ec194413f8b4e04fa1d0c12f07410cbe03f832e84ab188c12a40cd8032094423f80cc8dab584424e46cf873e1fba313c1e326f912d618795a88967189c50143a98aae5b4a19ec4d52d690c8e0679670829711fc36a893d043a052c19e81ff04e223944ce943f012a3fd20a5c93d067a052c0ff847f0daa08748c790e3040245e48a384b50d9e03542cc860f232216947b1804b2c3a11641d492ec82970c8c36a833d029611fc2ce80250b3207fc00b85610c1e214425989b1127a0874b62918b2312131c0d09070896b0c8c19e859d0402009496488010f121e2c25a87b5034249bc4c386890a4223e4850853d2366446415889548f6b1664307814b04024ecc17b478b86465bc40a54789867a16640ff860f2d8a24f2380c6190dfd0cf610081ff02964d9c49e833d067e25ea19ec98904da0cf2360c0c70fc90cf636a87890e020cfc19e878b0ae2056c0f6847f016e0e5410089210d8223c44a1876b061e095c41181c1025604b449392c912711e2e36a8701067a0cfc3c481ed02961b3c3b883230b3a0804012893b22ca2a3433189210d82250c9a6873110fa1ed2380c70113111e2638086d511ae0cfc467470184de1b3a36ac20103fe052c9b3897a8d9f052c191940706811b060a582010d060b5210fd695043e25b2092c025002e0492330c98f1002257a326c97102aa242a191c3231279154e0f9934e86470c8c10081ff02964d9c23f8349843a25ea191c32312790d0623f825104e90c8e10081ff02964d9c4bd81ff06460d2c871820122f2009400b917f054a28244ab4323864608040ff814b26ce0d0419f87892d36242a1a0c1ff21c608048bc8025002e45fc1528a0912090c8e010801701520c8c489820103fe0d2c8a391791fea024446b87e311a60b7c13c864d11a10c8e00b8021015208040ff814b26ce0d047fa8913012209fe04b88dc82a717344b9414b82a625ec360814b08fe16640ff821d04fe0c8c8c8427f83fe052c910943f0296198430085fd04e226820a9c20103fe0cc40b083c50cc2054c2a9891282a708040ff833102c21c04047827f069219843b3815306661b3c1e286c1172a1e2c13886d48f174e8c0f588ee8e031e2c13fc14b069219843b3820103fe0cc419986cf02c20f143608021002e02a413f9221103a224c48987010aa7154c4df4349869226223c5c6c1029616640ff95052d891b06330814b069208040ff835906c61b04436890a8cc3052c1a4820103fe2644330833f06ae260c436891c8cc3052c23f8349132208040ff87b9043a260c1e283310ffa05844e2815312de24742b881e70f16256c17e866110460e8a3c5c20103fe11fc0a587b9043a260c19881610f151ee61a48991040207fc8a3917922fe0b7c4b7880113b20c3c48046d792ba20044c0466188fe0e5410081ff05fa46a48a9917f05d2094c0e043a984f2258213fc767281e1edc466421f86060c1447f414b8692080449689470ece1b5c0a5890303ce1edc40e8893043e248416982d50206198c330893b078a24ac36981552bda24d210fc349125a251c36b814b12061edc40e8893040249dc404866310fe1984493893b0f820f14495414b904a24ac1a489470dae24b4100814b124220243e0887f124d052e412892b0692251c36b892d0ece231c23f820103fe0a8416982d5020623c442781eb10fe0ea4493881f060604ac3dc91a92202454c8bf814b04fe087c01896e88f830bf43e04825840207fc43646d7925a08040ff86d706b60cc40b089029013167410082a12c451b5e36b892c9003080443f47fd840207fc19983310e9a575a1a4c26d06911e8e4908943024e24aa1a4c47f040216640ff87e313a20d24137896b0f46248c4ae860d124e17f41a6821d23211e8e4e883490fc609bc48380210b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b41bf88cd0c3623540aa88cf043a0dec46b81e70042005c05488c5067608040fa81ff0f8a03a4012809511da052c02e88d1119e0dfc13f88cc81d33f3c7f8817d020600ec07296e50efa40043e9942681b7009402e88d102960254476837f119a186c46a815506f6233c0ac847f043a235c0f38395040207fc06d88d301d2450c70e917705ca0702074c47f072a07fc07481c105d20b848a240e983fe37ec16f8e2081b7009402e88d102960254476837f119a186c46a815506f6233c0ac88d703ce11fc1ca820125920bd447081290ae60702012c05d12ae017404a847f02960cec010801702b60dec30d837f0152051c06d890312120874012940f10361fcc9948919121e1234092402582960dfc1008025002e1dac48d86832d25036e06d814b02b60dec30d847f04a203a44ba8275091a054a074c09100ba02540a5815b06f6186c1bf8021002e02a40a3822108fe02dc19d8395040207fc10e81550e663f3c7f88d4b02b217d42d287c50f5607040c1817d116203a409d8bc3099e13649c783db2d81051e110847f016e0e5410081ff028e19344858971012208740ac8d4b1fe23f940e082e902520bd44af422183da0794485415b812a27420acc47f043a052c19d87f91026055e11387372739051e0a58921101224b204ac09511c904962e6890c81b716742cc8593127d0256a1f812501b61bac2a0814b067611fc0ff893d012a2624300900103da4e8410e870481b709bc375848f01b50496375805d02960cec23f895312620494137836d06f2036c4ba890f0da605549ef41258dd611fc12882750b9a07fca1f85411262005c94c89930432104436340db80ba25642cc860b08fe09440a58941287e09d41b6891c80bb017406d826f024a051c47b830b11fd051e09288010d2d049618682ff0612198206dc05d04de01740ab814b067611fc09288cf125a02dc0f683a310461eac06d85cd0ebe24ba092c125028e052c1bb805d0c7a172c2e689d1125219ac4e6414788fe0d242b3814682af23940ab81ff127a03641da41578c7a017204ac93d012a2672092c2a102960174137838b070216640108487078a07fc1009703039e1884492411d9fa6406c159900480bb047402e8567029608041a083af024a009c1be81572362443c0ac82b105da1c0a0abc05d0402055c1768649056a0b2487841578b3218342b3805d028e047423f820103ea094c493892b118e251c13c82210cce19c48789005229e46bc107942d29e504960a5811d00ba159c01080170152055c1b88159024a24ac3df815b1fa5056610081ff236222a449382791255055e01080170152159c02e81470542052c2cc860d07120c5c0ab910f23f2056480d41578542052c1c483170b3218340108017015201740ab825382b61f02092c147054211fc100821d124e09e409291b121e20936164907a823b0b7402e811d0ace11fc2ce82010b32164c0ff8801128a051c17b82f5043a1d340e683390dad017608e859d040216642c981ff049a0b7443f82f705ea27543a681cd06721b5c02e8944849b04740a580210b32005c12682ff0612257c49382ef0dae0dbc1b880a90c1a094a177c24d05fe249c4b5805d8ace0a840a5847f040207fc10e805d05de1f8415482c120d909362b3869508fe08040ff88f111e609e410e82ef057e437a02ec05d0ace052c19d847f043a094c99482ef0bea1fd415f824c8d2f23dc17e88f28d2b1a540abc47f00ba052c19d825104ea2504495891f06de0dc4481894703ca055c3b286d08d2b11fc128814b04ea0ebc34a802711e91a5623f825104ea052c0108599002e02a412986950c19094e10081ff04a60afc1548fd10ae3437c12190fc84a7159c177825304760c06121914084a7159c10085712015047602e814b08fe08040ff811d06160c0418688f7075e23c437d866b057e0aa416090df20a20874176869704a63f4404889068df7047418688f10ace11fc177821d0d2e0c0418688f28d2f08040ff82f705ea1d34b0d88f48d2b0dc447a45718ace0a9c152906105da3f8a177c20103fe45f415290ee85db052c01080171089047608e866f05da24d208ec56705da017423f8251040246c488782b1212e09d41508025002e0474356814b04020df43d1894725920bd447889390d2e1d8c09481e90a1e577a176c5670296080401081ff002e0bb48d8910f11520ac4054819f212d0bb623f85670296094413a8147043a0ebc0108599002e19ac0ad825301523f4c3e087bf06e21832129c14b004e0df44c1415b8ace051c0a582010042005c11d82b3059240144228648828f08040ff91772806438202ec05d11d623a423f825103fe232c186893b11ba233c480943f0bfe5b3202ec80111a601741e288d504f211fc10081ff11960bfc8bb821d119d01762e788cb11c624dc0a3880111a623142b3814b0676236c365815b11aa4bdca17805c82b711fc128802704e9017609582ff08fe08040fa81ff04f246c47b79177229e43c4177805d043a088410785a9040e1a54a1641478ae22004469856702960cec23f8395040207fc41786fb11aa09e497b815b1022204c40288cb05fe04ac1768f6f22ee46b41298147038124de49b893b919a159c1508025002e232c08e81070c92425a49bc80111a60bfc46547a382960df41b787a29267431493590ae8acf) (ReplayFast.packedGroup 6 0x29ec25c8ddb037a37742708860868307746f482e58e9215e43ab82e4805f342401781dd1bd210540ec82ef0d2a3794a7687af0f26076c6e241dd9a1207640ee81cb0af64d6420281410682546493792c71bba351c07089e31bc10d0635682ef1bb60f143648ddd1bee101c1a09598880b4d643568d0905de35f41f383c50d9251a46ee8df71bb60d0426284072cf90f7e20083df080a3b3a256c40107be102469143e79bca3bf46be42e99d5e0ba47638dc109723bf478042e99d5e134425d94a11b3107660ee81d90396074c68982e90802126c736840d07be3992174c1cb03b20f9c0ee857903a612b424d8e6d0b260ba47788a951cd60f7ca5c44ad839607641f38d131ba20bbc0ee857903a615dc2b982e91cda107473181f51cfe4d6435684ac8ae700c417781dd03b2072c0e985731cc619ec3cb87b1083a39b434a8e6b01ce12f408946958e9215e43ab8ef105c919ee2438e008ae70bbc2d58b551cd63bc49618e7f0ae639021f3cdd11a2607740ec85790396074c6c683e71cda14846c68efd1cd600c417786ad0d920f14a348e7f1cca398c322840725b10f9e0a3814d1dfa39ac6e887490af21d5c281861f0d9a4b2c72f931d1cc612e41f382ef028e05349dd8247271239e22b9c5a70ae5164e0ee81d90e9215e40e581d30eae1b342c942eb82920baa338c5c70b3d19ae36686678af2173c28f44adab32190c32284ad1cd519861778a6087130394073838908923bea324cd991b4611246dd43e788020f7c1f386491d9d19362e7861e8c9310041ef8d2308263a8a310d50b07b5186e018942b261e121a305c24908c65a922cdc4b90a13104c1d54487806253e2177c4870a1239fc1778e5f058a3742177c4870a1239fc6e882c91b1a0a843ab87490c1639040ec82fb27da0c5c2cd86cd03a607740e582ef1cd9166e243861b1c46182c72085091cfe37441648d8d01e615dc2bc8e951cd60a840a3814d28d23a3c9368e631cf2166c6a9461b890e142473f8dd1059236343058e41054207643ab832705f64fb22a0c265045d1426243860b1c82142432a82a1028e0534345871f0a811426243860b1c820a840a3814d03ba07642bc81cb03a603cca22926d1cf237446938d5304921b242848e6c8c17121c30582ab1ba1182e30582b1090e3742305c4870c1636340a3814d03463b52305c4871cbd166e26287e6890f0a840a3814d090e15042cd871f0c160af415292911b09182e2438541028e05342cd871f054235f415392911b9916fe121947e8b37166c6fb82c11af9166e15e82bf1b81121e3ab81d905f6051c0a685770b7e166ca348487057e0adc74e81a30ac9121e2df8487028e053477e82a11bca37dc6e68ddb057603cc9f684c51baa49b418b83271d1e351c6e487e71be1166e3ab81d905f616fc3a4859b0d9a0bba2dfc147029a4a249658e451b9a0a8c6ea459b9e220afc6f445938a1639b22b9c2b526e5159e16f88028a9708f40df45418a82152c6c682b71b25152e15e82c31cbd15066e88d7d05723752246c2df0afd121e15482a51bed0ffe2dc83fe88cb0bfc60a42eb83ba07640e581d305d50f9e1f38d2f080e3ad2202c409081634ba1f3c40d080a34721efc5790af613ba1edc4e107cd085e06c8216878b15e42bd841b09dd0e8e2d482b32cc10d063228647068237921c4c5790aee393474a8ed886930b1412382050fb21f5c440887b0cf6162498f4341a5863732177c5790c3d0bb644a85ab272e0f52175cd2f1b5e050473642e98286051468942e58d9a187a110c013003e048a0fac57902b71b242904153998628542448cb0828f054c0fa8bed0442056c0a3427f8606307a0fac5770af20bac74a82e502a632945ba81f50af60ba49858ee704fe08f412382ef0a523a1c1768e2a85df15dc2bc8e951d1638bc176c32700fe09a411742eb85ca151c3a8874905d61c8c11042eb8aee15e45fb82e50aee054c6528b7505d60ba617482ed25b638e46f882431b910bb6773824904fd0bae0a382e50aee054c6528b750af64c2c773827f048e0bac2948e8b1c9e067c1588da885d73a1c726819f0562368a174cd751a8e359411e85291a990b9631e81f484ff37842948de484a716fc6338a83061a2f5a0adc5470396074c129815a84f309c43c441f583ea08860a985770307060c65241f5828e151c0a981f50441094e0a985470ea21d242bc85770af60dfc39487271dfa39ec98e86831c1e4d6475a8eef19323b7a110c7510e9215e42bb8ca316ea32946538c650eda2a6c1108bed06fe1c9c64d86630d060f7c6544221953607ac2bc8ca306a2236464d41f582a615dc6529407030732ac2a58c9a82fb1654307415382a611040be41818f32176a0a9ce8502a505f60be84531d5105f622d926f1abd056e1bf81aa82b30044a7141538aee15ec98592c702a63b042328d5a82a7117c2308d74828f15dc0a38b0f1616152458a41478aee523c1d48c9a8277166c4fe82f90e861f2a094d04d0476469a092c67f0b3d03a628a8cb881b7066495540bd8b5600fc26282ea81770a7c14d82cd1cd102a647e813109f502560b686e91cd20cd40b981b10301017630c939a804b01740a5833b08fe025401288ed11a20dec30d837f11ae235446688cf03ce0554054881310464cd49ce40a988fe036c05d80bd004a0174468814b012a)) (q (ReplayFast.packedGroup 6 0x92c11f918492bb473c121917e92b75b344ad82432db1256e7e9823d1fe522168f88885221125662db86aa8a5b14b461c834d18d1253e4a78c63069a30da4a7c359067e3112182c94f153229ac1828a8085b30e2417482d892ab0d441ae835f1609254e32e82d4929f3184181830f183919eea3d867b14da2a0a33dc67b1c1125360f489ea91db05140a48f3691c323b4470494b864e0a642ca952e9293007c117427baab209ec9ff494794a62edc5dd46bb8ed21aea3b1c76319b925167b991bb080e46da4a1cad3144e043452649418b4e16ac9b69140927f0e2434448f18e160f9a371c3390dc623c249ec3890d0d24ee46c90cc9273179ca43951b0d361c6436649378ba20c9438c870f07cd01f6020807c926b1d543a386cc90fb1aa443e46e78dc61b9c2b44931918e3e12497c5b927e5239e4738415081e3e82496c6e30671249e3a68926865b0cb424d492b887e40ea494c5370c1922ce05288b2924f17cc3534925abb62ad2374c6e92b592486a55860c923f16643064139803604e248ec3c52699246e19c838689572b942558aa68427084c95d41a983de06a2195c74d06560be248cc38701860e02489d10f21e20ad482949118ede0d02487c5032ca902a60d880a8921b13642c2490b8b0a13749b14101820200a2232cbdb08ca2a22484c5e30dc6167a483c7ad0d4a167a481ca61060e2f1a480d1b7056242c247ec4dd2091233660a88cd18f123d662f805f151123c6373859e905f20bc7a281451f6123b699f8f21028a3cba28ec51d2c5123ae26384dd208523a67e08fcb098a3f12470d33f1e4d19ee33d88e091cb597c85c48e39f823f242248fc291c30c1c60748df91be136426d91de91bf476c26e91f691bb135c84948db89ba136c91648d989a6135426792348d4f1a9c351859e91af165414f45ed8bda072a46ac367245d234e2f3859e8273007c09c432d865a06f2468c70f0e32072a467c8cf1f16100c7c448cf881610448fd48cd860e2a22465c363151d231e20891dc9027204c408c1491021231606196168d2b015c34a48619eee471c20991cc90bf2e8c1818a548c23184436c859e908b0464436483da38e10fc8e448378f621832417c1490282431a409cf3b028a3e42408c141214120267bb9691239920167b5814120e51fe6187964c8feb02642b247cb839e1f160e381aa8337066c0c781bc887b01fc2f8934711be10f23e0c4dd0592088a3dfd1d10592421a3d8c69b03bd1eae38883888f470b0488f479787be02b23c6c0f300511e2606f80dd03791de641c87228ecb57145984761871656d416b421f843e263c47b830712bd1d7e15e82c1227900d601a87b30f4a55c239fcc3514ea1cfa3abcc6d060630923a8c09305f616dc2e847498b523a22399ce3529e51c162d285a9219d1c0e2f38b10850b00dc14246fb8eb21d2c36646978d2e1bec81b823b23351bee11e82491ff11b9612386d7848a411a368cfd3221605dc82946c785620af48d646979fb244b412190e682d343ac7ef8243227d05960b4816500511a5627b93c88cf70c0c1878c20866b0cd4b1d40e190da0382335ce6901fd0146028891120a9199e21686e5191211f209dc28b06da04ea330c3272561177633485590bb90f562d583d48cb30334131448d8552123232bc1cf26124a14311847a842f00cc22b82168c935104258463f89022dea2d9c5a726f1164e15a956e8b173a641598e428b0b16142c590c309ae42aa2c5c4bf098242ca2c2d6ad2199021e04381bc8af707c40b0836f034d15e62bc857b0292050c829457b9e9a051479a4579abd63d5a2bbcbf10d0900be0178912893300bc24c43fb805e0fea0dac02f0369151601785448a6f00bc29b4111805e04422aec02f0ab915ce0178778895b00bc954449b805e18fa213c02f0f191016017954487cf00bcb7543df805e591a1e2c02f0cad0e260179704868300bcaf44335805e5522177c02f2aad0bae017933285d300bc32c42e5805e50820fac02f10bd03e601780f883bf00bc41e41dd805e4ad20ecc02f2581074e017883681df00bc07740f1805e03c20e5c02f0ec106f601781de82db042428a8a2881831a6c366409d801a001404e408b805e4d1c0b985f1011607fc02192fd2aca560495180c1286e05b40f78b7f282905362c28426828f00dca2a40bd8b66162a017c0bd039634bc0de802f05de051c0a681d91a02077468e82230c16074a0eec147029a3b9405e81cb05ca34ba0ecc0bd2a0e34940ec926f1a39076605e81cb1a5e06f401782ef028e05341e394dd044611240e9c2e9271234ea0e5c66726b106f6200849b017a12b469740bd817a06f43a487570cd64d6205ec75703b21d240de86cd005e0bbc0a3814d0af215dc30f85630aca3c441ef816f0b5202f41758daf2876002495b40bd8dd60bbc77e931d1dde3ad432280bc837b00bc0a3814d0aee06f40e5931d03ea0f7c75a856527120684785860b1ad5072e0de8147029a074c77281ca83a715e4200851f07bd072e0a3814d1de2076401782ef0396074c2bb81dd0b5653742b185650e361c7c0b781a72a0e19240a08389256d07760de81f51d6906f628181d90292051c0a685790eae15dc30f86611056158a017c1d9028e05343a8857903a61d5c68481dd1bd205240178d7d07ce0d04965861f0cc2375441582cf066a) (q (ReplayFast.packedGroup 6 0x91c8704b4589a2134c84b49878bfa2af24c2c5eb0bde07724b8c64928e124e60ff893892bb25744c2901892cb25c488645338a66261c4b2910c967f073c1314b3d81ee0a7a59dc71d2991258e663851519bd14ce4c389630a6514162828aa481e303740784b2f8d8e4242596c07f164b0974b214b23a1d2090488c4b2190ea1b02589c6c50d7e077c1c4868a961b3e0c3798f848a5714ac88c82bb22791efe3df9100960f44248e682c523e527ee07b829c930f40348808249239d24ce0f987770765236624789fa919321d423a48afa4d6232426788ae919349ac4648932912342b485e84bf21891b5e46c83688b071b5c4488986886710cc2c14b05891e58022c1c5832466117481840cd819a181a57fc25d05d12bd666e8a21091232ea1d4c3a9161d2bce2408cb095db132492b4ae7a266416c264913c95af12045f948918496224229cd2210a7127fe7df84452139185e30c861715ad26564ca912a93732e444dc8b5e932f12ec8164995a24a12ec89142ad89a212ec8ff4051855a01424aac4d30972427a0cec1cd12a906460ce81910379249e2458994921b11dc24e86232a6119960a5819f0cc906360cc818d037923961cd80f727dd21963aa89268b0b0a74432840481ef03dc4ff41118222161426d890c91c7238c472845108c642a2071d55b0b2a038a07dc0fb01ee265c14c4ae58bd210ea56fca9317ca041c5834a95952a55a22f6c865071117a62f485ec95bb59b455a4ad590ea1272257c531095d2b4e5fe970d13f50c6618c831c95a30d8c1ab8be0959f11dc23a9415038e0754b2b4ac588ba110c81d4ab3956605ca561c0c30ab92b0629092c9042234f255fc12512692acea0a92a2953b283464a8489194d0d866d88361292d2a5696e942294872ddc521850f16e12a3e25f9258950712246254a7b90ea11ea53ac7110a6e183a539c6a7113929c617b86a30d0929b606188d0934b26945369127089e3f5a536c44708963f7a4d2cfdb224211848974955838a069a10bc411042d05b60f1816c8117526404541fb881a07ea0dbc23b036d236e46d8ac286ab25541aa48db86a22692462c4d511b51e1613888c48a9716942a540bb8caa02ea143c30f050d16fe01c85be8ec71da43b146678c46199a249c4c90f090d1e1248492822b0d1c08a42878a1e0a1a434d61310d1298e8ec843f23c5297e8cf923f22da177c9244a558aaa2c6a526c55b161d28f680a844523c528ce16182c5212d1406280922f08ae411a49dc455087e479a46cc4cb12750da651988d906d128ce916923109b642b2514ca33211212f48eb4a039452280a49dc4d1127528ee9178459245928ce25c84d3211d24ae16b832905b50be617c9613104915362a6892a921b130c486922a9453114c22c91dc913b584c44e4a27861a31c24f1c30b06122aa24cdc99b13c6116c80748cd878a13f2232cc0911990bf62328a2714c20bf45394a2786060c245e34a1b84b20bf41848a6a84ff09fc54d4a1798362a5c1818c5e9413473c22a91c6940747d422a91da93ff03ec0de49fda3ca10fc8ed486d829621b24f8cf7908c63e124f1c99b23b5276680b844523c9275e4eb89d917b60d1c61e49d9aa7a0d4c5e849d7960254f457a455b8aae156c66349d5a1f2428488c82b123651b7639586dd0ac9274e5de8ba117762e6c0938ba4935f2a242868c7292b316542f789590395242e4858f2d08923cca485c46308963e9a088d36312164dac2c240f981f20442495c9af17be24aa4e8d5e714962cbc5b149cf94922e3c1878b5e939b271c9434907920e072a4dfcb3b137e2cc21aac355158a2d924ddc9bb16bd272e16b8375053d27261468028938f02940538028938b44649889200938704d445949bd96d226f452448458296211416d49c1970229242898b6884af079c12b49bf86b62afa4dec50d17111ca63a78728937757945c849b986862d4a4dac119023600a21aac35506a62b42396c72d0715059645681648813103c20491d2936706343c449af97be40c2422c11b108908fe7ef823f21d526b612282391ffd0f3e8e69109048a405204dc03901360f3a2cbc95515be0d6457341ab8296165c0d549ab86962b7a4d4c33f06ae2bca4d3ce5d1c3e08e46e749a5867e0d5c56e49a3a01a440411d917e9343463c811823b2235267eb57899f1ffa08e47ee499f847e091487441a99cb206a22a6c45b0882114c815411f81de047a19ccca519361534585432b87160e1c1958338933b467c89c90449337114c22b901693334604807823b2205265e1cc81bc92ff25fc7ac491b833e246c1c5497f92fe3db24c8d17f220208f48e747e38fc6436a4c7c38707160ce61458338931b187c9c7498b93163d241208f4e931708f41238f62931303bcaff491b8596246a29cd6c50a7208fc12290ec930f3f74372902082cb05941c349859fe6090480649838b1e1a124c0c4112d5525fe11c8f9492fb0afc111496f882225ba4bdc97b082210548ca497b9eca103c7b54979ab8646824bbc521083d25d640f882512b11e0e06f8789005e1e0a2efc5df00f211a4a7394de92e70afc9764971a30a08e48e7496f8096593a4b6cf53047a3d9a36bd2130dae44ea4b5c2491fcd25a6b708ace92cf3c9c7a682491f092596122901892c7091c124900c92c309248ee495fab121144940495d92ba) (ReplayFast.packedGroup 6 0x301e8c9823b223d2ea61638c0e96cb267c59c49ad861e301a42fc85f175126865c689f309122dea11fc9ad047e26825adc0b92c2d1fc645681ac8cef19dc17d434586a20d141af8c408ac35104290409981e60262272d27923bd0266ac984e5052d0146309805116b64d3c0e18265004a53142b08773280a0e5c0be82d501e6540c3f88b6510e64bec48e8839288202643934b5ba5f6304444349a993522d6a608c47904e93006600888697970914b598239088e3fea598c4d1226d28ce2f38faf274926ae6fc80af276a0a7a46dcc1116e9158616d805194660144090426191b62f2c4d58b308247098465740518ac201440208df90245014602885611bf205f4309829d1bc64ed2608c9f3091e2e322b0c613280e15824d6c9ad13411586519817d0c26158494380ed05f6564c2b7d27716d91586519861302fa4c742b082210ade3044a20959314ca49dc29d8bec9823187c290852b16d901460288b6c981f2b245fa4a33858e2db23dfd10f2d4a477a163c2c70f47303c3df87a320a91efe15d82b920c10b1e3df8a33221e0b1c8294a35946a0a7a191c133064524264848336981f0af415b82bf214d30367c38f79098a3dfa605c0f7052d30267e390490992410259fcb3f2751057e00a8045186502360af808c9807507cb134a0f992e283c2448cac9803032c43a87e49427284c24784831979284e511848114252fee25e84d524212fe68629261099249525fbc8c9110d2dfe26d8b7e97e7520c1024bef8ac235225f5c1170806104468f4be58a2a24125f0c7070e220f9a5edcfb3098a3ea23e2c47b0cae1f125dfc7e5110d22d6901844b24150ab615688b4953b00cc01e8f348aaf062c5aa43398aae0ce2443c88715392dfe26b9098962b073c0e381a6951f14545294a11891231aa482c9e71542122455a4887960a28442408a1c90b728842478cdc8197032c48240b98e8e02e21d1c7ff0b52082ca2783a28e9b03dc21340ed8e8a03b22c5d133098a44f20cbc58b1ba5062e0cb818b03791aee3b488870d75197641c872689cb1974a0f444f81b23f52210c85b09c90ea61d484208797113c23091fc87530f2c1d484d716fd0ea61e58a8f24610ce61d483388d6f1d143a6465ba576187a199ce6901fe0cca210c6b7084248d425c925a86670ccc198865b2b7d155e19c85490aae2c525daca9b2b9e307a526ca4d19351d363a68755120d2e8e94d880281f703ec14d4b7f89824892335c66b28e12db646c8bec95f7446c82a81771fa9236646c8bfc956f064c3cb4605956e18124ddc2a3056e372a475cb0f01222852474c8e911d65b2481a49a993525aec57d435993760d6463d836316010d661ac8357163515ae2b58caa969b20e43924a3785d20b52043c083010d28ae08b94dd0c05232e4658a371455232e1ab88ca96070c1c6004aeb976a0874628494f929e2d645a6834316d927a60f689e895233e1c20991de943730a41818c7091fb24c4ad9824911fa403a069c01d01a603da12cc25914362a0417f8c0c8557373c1558e3e84ff09fc6324a7394e6292251bc359146d29ce5af8303168d262eafd8a4092ff262c4bf40cf826a033a1fbc5cb07ed254e4a9891c93e317645d148fd88223c9a46fcf4109ba3eca46ec8fd1f8d1b3e16291de819f033cb1c45d391be422446e90968b8727c4793443b81221b3c5758a2b060e2c0a042c08508750fde5bf85cd177e09c4012862f0c7a2f6c134826f0b861194a2085230a022a4424b95b111ce0fdc1fe80110036033c53993cb0ba64e3c1a388571e5d2a462808a9097b718e45bf85cd04e209bc2e184652882148c2328bdb092e2f7a51dca3b08a6115492f4bdfaca2317a5edd44107ee0ff403d801101592dfe2e68bbf0c7a2dfc29296db1f024764442841113dd2dfe2e6863d04d22f6c1388bbf0a4a3e048ec91f110ba442420896a516fe09ac1508bdd0fc20c9c5974bdb8c7a17345df852510ba47347c091d923e244242088bd7848e5a9255bd2cf07a129865308bd7156e2a225ebc30d061231e25e9cc65182232a2530cbff17b60c3c5304ab786162ada5e8d59b148914b6296957c978f07944f34af78696316a2c9c363069a2bda2bfc5930afe423a5e2c033007e3d324c8d34123b9259688290e121aa177c883424192ca09044c849af935e317a5e0d441049d2efe2e585cd0a2d272e4e582da87070e0cb7d48cd925e167c45f88cc97471694a78820a97373e1c1648f3896e743d4154912a96e32dc415f82a91e952dc67ba82a51eb52d3e90a9201098a483a59ad1ab22060acc8ef491d85aa530416d44efac5e32120ddc1bb09dd02662b2891d01312c1e22e91ce95932ffc28a8a60927724ecb5391dc93df4764b529108862b471cb529100822b27bc5b88ac916e62dbc59a8b4f03ca04520bfc31502fe0822295c52b160d2e5638f856c962707fc4c2812516252e4e1f8805890832104a46422b8456098a5a2cb45211213548ef4b8b85de167a5bfd1571f02442412391cd29ba583422f80d52b2247ba1fbd44107ee486c2de82fa96f31fc44cf4b779bc658241314b238c562dda34ac2f70d2a0bd24bccb2312f2091c11e918c96472c8c89d4b7781a2098a066c22901991f3627c87cd09f52d969a781c3146912660e584990d552d560088e7c96971a9c17b43019fc60c0487742418482)))) (q (q (ReplayFast.packedGroup 6 0x2dd44f9848316f50cc60b080990661048e23a812308ed30b636586c3125118b612e862c96a353f48aa4b01985a454a30bcf8705663dba0cac2cb032915462a88b510c2e4e6c5804b5196a2154225ac2710e72593425a898098a709c439c8bd9ac9a0c3c4c04a37818628da550c271132926066158ca885b3030c16c48c3918609241238fe8918745841228fee806f00dc11d949c81d303a455047e983c6079c51f47a383d6230a3cec7a31242429236ec59f0c520322043c139010d1ade4e189108c231dbc36e45458e3609cca5a94cd0bc21514a5841bf8b4a08ec01b82b7037e1f5c10545b385b60b5402081a12d3915161fd854489f31adc27c43fb8bc618420cac0f3040203840ca87e8877713742d94017802e0eec06a89810f390eee1dd83fb2379260687f91511eea1f8480584110b56012c00b85872b1e0a84229957f23851f8622b80d913010eee00b83bb0f3b4c748dc43bb9eea102c8a890ff002e396c1dd96ab29ba55a4b5280d9054220a4805877f0fc2508ca6f91b508ce46fc12394bb23890fee8a88f75009643fc00b8e5b07f646e42d584110776563ca6e80d90542402c3f0927687f7005c20c83d88777114c21f8457238646fc29f900a802f42148a890ff18a6005c8df8f7500960eec8dc84192566402c06c844500c2092411d91c51bd645f200bcc5322a243fc72d8f7500960eec8dc841925664a64805801701b20fec8e285a5049229dc20a8bd88777454402590ff210a16ac20894ad236101861dd803b03ee01d4142879d0f3e1e943be87930fb60182629d1bd21fe4214629863d238a16948a8805321fe46c47ba8c55881652b2629d1bd21fe42148a891b11eea050415e840b090e50e43c885a50efe4714a6f92fb237d2f66a3b91c090e3104c0ed431d88220c723f0c19f01e21f823f5c0d910e245c4a6a434fab221c849e141bf80e61fac3d0887b1aa202841a781be944f280c94941518a06054430f49e3954a2f644f18a2697b32ffc1878bd893bb149428b9109212247648f889dd23dd2d360a5876f0b8a2d32567c88707d22b3a628c67d0ad11f163e293008fa31d143e84b8b8e261c241c48b8a8d6b1dac35a4c4d8dbe56ea625c62904e929d611a822f0b1a17ac1ce81de93871b6c36c85689113052c4e1928681731d543ae80b914ea1ca21b2c365111131269a683a8915b312426988ac9893448c25e90568ee31dc438386090c6e1eac5c5432186424ca25bccb790b05311614b8299003e38924b0d10312c2403a18dc31b22cd3106b0982f70caa167a61ec37905b530ee0b9895a9873100cb404c379f763f2411e8fb8913f227c3db4c1b98ca07ac54d4bf38b522fca242c5a90b56477a181c2712b9a09c456e83032d42121460d499388ae5a9212cc99304b2280a61ad5dd149130ce8ec94dd22111ca63a3872893bb136422f82ec8cd700c44ee46498c9219aa15ac2b52ae91466268822286cb14641b2903488631d1421845ef846608bc2f7958a985f17bc11941a383de06b408c811b03452ff62dd8b68932b183c2f28b20894b26542524bed97da122c5fe4be780fe4f2a074c0e919612f8e1ab964c9613317c1ab8b0894530fc45144bcd8de6321a5cbc1ef078516ee5cb8b74816716ec0594aed95da498a5cbc48b1719127e24f8c9c833b067424d819d05c92cc665c80bf177515462a88b169453207c5454781877201343c0499582e64e3a436cb33172e2f9c5e68bd52d722f8a0d1c1a310da062a3a7c7470e9e1c922c5cb310b162652288ca290a21265e2d2946529e50d961b289968d171a2c38481dc96632cc44ca4ad189763e72485c90b15a130b60258f7698575b1c66d4c29a46e3edc2039244984b12c416b4c2184e21254133950c92832504989490982962422563c595293d1b8e1258f4e8b2f0b34371435d8e964f4a1aac3550b2d0d4e1ae8ac706a62d6257cc741092d0d761a8835d15f126fe22f88668b2f165c4df4b1184e22c4260ec2310b1a56921d1c2b3074516064af83cd058a1602131c2631646594a4afc95f241930662d3939e96234c54410416584ce05ca02cc05902c9235e19388d7162130562d48a7695af2fb456b8bfc890b12146114bc78c26531432e4a358c2605f46f18a348c7f2dd431f8b8c8aa3154466a4b518aa2120465a43a7874e2d440f48a069723078c5e34b1f82e614e257bc23d2005164e2c98af7163d2d5e81e8e0e96a30e9c5444b4388aa3cca4f0c9e116152cde5668b91069e2d4a57ad19700e640ca568cfa11f36114479540a9a7d602a22cbcad10b2d2b161f488c89423281c5088c768a9f331c2a78cc0956f02bc0208ab6950b114cab4412796862e145c38b37024e2d42537ca6f15092a9e57a866902a52a7e8ef82b323552a0e5418c56915b12e482c4101915a04024ddc3ff083d26b690a920f09924282141c28305b50fae1f58a7a8d9f1e6400480668aab2a7c553848913c91526022967e882f15242aa8cd8866b0adc367416b882e05aa0acc33502b11d5e4d6875686931bd41a446d78a061b5a155c9bb055522be28188ae868b1164562422b868a2d5a064c0c904550e161b88384824717ac091478d84021e32469c1ff11a525662f58958835707bc0d548f18e2a23c21a4c5a106911e0e3ac878298271044b274c07980e409a608c2bf238d2f96a0b8be502a5) (ReplayFast.packedGroup 6 0x104444540bd877202f20cecb1503391d4e941890b0282238a371cf230dc63d623a5d4290d3a26f2396c0a5031220943c4472784da0e0236ecf7722022c0460a91d0829b01340a645bf8fce16fc451949c81c72144009801501c518fe31f827116f50016002820a8d9f00ec3a48bc30d9e1f6a13dc59504f5045638e81148c5b008436e45eb8bd618b2391c03310e11c1603b8ab6873b16741ce41f580ee07d2370c3710dc11896337958081931894064466f84e2378a302c5a30c0919b60f788b284f7167413d466b82961fc22d9d5c917b50e762c7839c837716e40dd456b915e224225ac1cf12190e6e5d19422872f3f4cb52900e868f0d1c599425395e6330a0a7c45508a6053a08bc66b0a3d0456a2e87ab0caa0974519405b8b9e18f408a83970736016c52c80d50cf634446e796ab022e49bc98241158c7a378c2b5866d096a510431e85cf0c1e178c6f192fb02fa094c13a9407015e4a4c08a899f16e90456057872106f60dc4ae9811506722672129c5cf252609b431e860f0b3205f4550866d0b66094c34491f3193632a43378ad68b67173c949826d096a51045ba863d0c1e16640be8aa10cda378c97d82a107424d342d995150e0a106498e926f14be06a419c4705a52630cc39c86fb8ff232a22d9c7210e3616cc4cf466d896a5104335c5cf0a41180e390871b00a112d631e85cf0c1e16646f192fb02fa12d420e841b1192180c13388868c07140c335827501aa19ec60d8965193632a4b2696790cde19b4a6e8f792c1e455225ac5cf0c7a183c2cc8de302fa12d43b987190e220144550867b2526460c88491cd047218fa25ac63d298a173c30785e30b3258246f192fb02fa072c34786ab0c062b1433582750cf64a4c8c191090c7e08e425a466b84da221a301c63d1bc615ae1338b23110d15460be89948a87571c5c6451d8ad629321edc23d230d0d1e4fb809115c109a619e8bf883f7418428e826921920f6c86781fb21660d1c7a3906b212e1e6c0258149106623e430d883b054a14f436b90bb0422005a28ec269219207ec85984131e8d0d1e13490c90c063d1c83581db212d09a61ed90cf03f642cc2a18603264a20a43bf851d217609a420d90b529be41aa134cdbd03f642cc2a183db219e1544830860b1f9608f483c807f164a091c853832f095a1154a6e8269092a425c1a3952e8c0707ec859803f20c115461ed90cf03f642cc22a85430aa114761ed90cf03f642cc22a854320c25a9484b83db219e07ec85984550a864184a6e823d0a390f6e0fd90b30a8641847a3909707b6180ca6e82a1058e0a9400b866b1f961f84835466b84d21986309817d1bf23554057460383f642cc1348457087e114c3098fcb217643341fccbef015d0f6e8308f4703f642cc2a180d507b65aac83543db87f207ec859854304d2115c21f84530c263f2c85d90cd01ba52ec6a487212dc609b41338be71cd20b1c43641fb9e8e0f5c20c90b5009a10748648401212e0524830803103f61e443c9877f0faa180c8678705284e19ac15082c7054a08f400b90790cc241ac1ed90c28c070fe41eb4587882a2a5a0a6c075005a03640a6959484d309a41fb4347854a0c9c00b42698c063f2c2c390790c7a433c317826902e642ec22885d7068e41822c3c5871f96180e2e692b28b0f18f486785d91e8e18bc22e824310ae41822a8d6a520c1150e2088f468a3b0b1c15290791c2e005a272c2a5002d0fe683584e5083a0fe2272c4012166139485a80530a3a1e444148f470b9e1734200803300ca035406c80511f960d3c8668a8520c114763bf94df284642ec23394bb1f9641843f08f4689cb106c1fccf472192425c200863d0292418483584870f221e6c3bf883307f242ccab4843f25f642ea1fcc40125f6106485d94df21690f9606c95aa873b1a8428e414d906a1dfc0268469029a0f92131cb2307f2098a1ccd2331f6a101c920435d8b961b2c2e2865d18590aae15584e523ed0aae15591eb098a476a155d2790982475a112c5d900da089203bc07703a30684b1b419781ea49b203bc35d14b20d7437d8117011e180c03b805b0ea61d740e8839d072e03540cb85f505560cec0cf8d3f0e5a39c4360854305420e642a885871a610e66515840117d62d5471642ab85561d4c3a587272785065ea3180d5011e1bec3018077022e0aac02d87530e9607441cb87231236065c1cc85871a6d0e6637d811703a2518c3a98397123603541cc87f708aa14b23fbc05b12de345237dc2ab0fee51a437d47f783ae1d64a34800b07b24b4c30f435d8b9a0f641fb422b881e4c920cbc399072e08ac0cb42ab80b60e6c1cb808f28c60d74a3486c9022e180c2d582ab05420b443fb80d50a4a1004b078d111a1a345411c824e8fef0d74a3484a987ee2962155c35d0d920e6c94482aa86bb0d74005839b2512075c3ac804105561fdca5385cf09fa0f6457c84ee86bb002ca31805b011e0a84168835d0b9e0f6408b8603007e22543ed87991382269c4388d0d047234521aec2d10296075c3ae874b03a21d645d884a909fa24bc342944915d203f41ae4bb18c3e002a155d46307320e6c1cb872d14ca38fc72e8e1f134e0aac5d8472da8c607441cb819f0e592f863b88be0985b0c9461685d081ff149c07f48ad815212c2214c8ad0851316e45682bd054a41fc25c908096f7)) (q (ReplayFast.packedGroup 6 0x167a2a2c0250a892566a8b859900321252055c4f901562b6a2f1c5e303b925560cf9636927f00e42d18d408e5b031c33693d486371cb418d493d8c2605f4341837f123924de7c2845d1e4d24a67e9845d2219246e7bc96a51e99244e0dc8bfb13592436a0a82748d8f14442148c5b054a1b1c84143f3954a0fcc587490b84ce2eca483c8c31f99079e3b58c9103cd23e638e814b114523c62d29383040d22d6845814d211909a645a8269217e07ea468c24f087710ec4ed4243986e090c124904e919b431c7e3824920b50936489824d03f60ac400b424d85660932462c5a5118922a645482c920de08ec7de48c58b42443a33bc67704e922d61348bf903f6130485e472d88ae11547f7400b80161cb2459c00b167922be0058a36914f002caa1411f8016047a043c00b010d0b6600582d89147002c5f0435d80160d7244ac00b1715151600585448ee3002c3b844f9801613e2444c00b11110676005819c81e3002c07841a38016068a345c00b0d1522460058c0a8aaf002c2ab418b8016062a3a6c00b0e9921c600588cc8337002c0cd479780161e5a24cc00b093121b600589fa90af002c589483b8016261241bc00b15c903de00580f68323002c0c84819801624a2336c00b0cd90636005818c8bd3002c2f4481180162b0a2f6c00b0bd903e600580f89007002c46847f9801629b23fbc00b12b11fc60058906865b002c19647e7801626ca3eac00b11e11ec6005893c8f5b002c49b479d80161ec23c4c00b106d056600581588de3002c3c441d9801607620dac00b036914de00585368abb002c2ae4573801615ca256c00b0959126e005849a884f002c213450580161eb2202c00b08090f9e00583e687bf002c1ef43c580160f121c4c00b07110bbe00582ee85d7002c17542e980160ba20efc00b03bd077600581dc83a7002c0e940ef801603ba0e5c00b039506f600581bc89df13bc28285130a1a32fa282c505155900be0058189136a064c017456b8ad614440a08faa8387002c0ff81c3130a1b142b4838904ba54320e1c00b0d0a194432781c305d615da0e1c6850d1a2b6c3ce800b2a5e1bc4b1581c3039e2624141479d80161734342864f0ca21a3456d807f2a5e08cc12e836d0ef6072a2cdd1c7239a44047bb859b2395136626c87d48b0b0afc0fd40d38016161400f80d284f309e441047658d02167a381d415110d16b661d89688b2f117c98844e789a2134c0fd44cb80162bfc381401980161b1435f85c50a6e006449442ff8b2e0e1a091d41502e6048a0dcc1b92132139c021876510d60bfa241c48328450bfe83281b921323cec025905500620bfc85285a5213a132c20084192136537c41f878f0f361f74033879d0411139e7df8f3b20aa0bfc85294f305fe429482a82490b4a1f6c3d280d925c2001c265840114ed132e0dc83d7213106e679d90550b5a428420982ff214a168c1e39087102206e4832804b03ae186c01182a50996139c224907d2146084484e45ad878e0fdc2d64791801624fa2d6c00b05fe429420887910b5a428ca6e96a50c160a8411e8fbf20e201fc59282c70d921a34389893e8b5b0bfc852841100664c94419879b10521f7c3c883c729ba5a94305823d1f7e41c42d6841b213652bc3ced087103241922d6c79d0d92174424a90650b5a543402595728fab135c0fd479185fe115485241b985fe429422a81b88ecb0bfc852876508ba11547df926f21311d9606a87651e76100482a87910fe242623c8c7e70eca3cec82a80310802035420c909b009a419403287910efe537c3ea47e785fe429482a85a50eca3cec20080d51f7e0924a7e90648fab4dec84e47658eca1f9c17f90a520aa09249598fbe8ecb3cec3b290a1082a1f523b2d06501aa0bfc85287652136102cb5b90548ecb09c4843906501aa0bfc85285b90ba2569482a826d0d92024c2d29547058e0b6c3b247e785fe429484c85a30fce3cec06a95ab20c91fc6b5590648fcf42642088f3a8fab421c4088a408f3b426482a81fb058e2dfc17642ff8c7a1e7484c87d51e76104417f90648f3b49bc7df83d70832426c3ce8f3b0c7a023c97d909d13fe05323ced4771e76105485042ff801641542d58f3b009617d40a5956929ba008c41482a10fbe18f484382c710220bfc36488030f3a426c20d8be08fab10fc97d909c86a70d4c5998bd506ae2b82276c4ed0faa447c12492188fab0914125914089db3f8c8268247204d0a8e15b82a3057241421e5c9a5047e2f2c1e584ec8eb34804909860b22311d5e1298c9a8d9f1b3ca7b8aa48d9f286c55445b18b62550203bc5a905921b3a005c07700160f5a326c75714de2a8a0ebc5a52871002e03b841900ee10740eb8759001613fc32644a98b5600e4103860b08c61f5c43d84a91c350a0602580d5182501de03b82808953118c24892d085034c142544077811e01dc14042578eda095a113c06f044d139e214842b048e25520bdc0cb08ed05e60bc90a51f9205ec865439387261a4ca2944af89ce12bc00f971882f31f540bc817520951f568128177242d0cf619e90208f573e447d986f51f611cf691786f52461069e0f881a689871cf445395ca867b412437a904684d309a419e84db098649620f3c1e710a51d761b488c50dae136493043cb879622d21dfcc19077d018e06c802d0f361e9c6c080628773) (q (ReplayFast.packedGroup 6 0xcbc208845529ba0a840ee81c30e2a1e4214ed05321122e64a6e823d053a41ba2c4d05317321f6c41884110b0b168c1e8858524de11747de458588aa422207fd053047a07ec2d4824d0b0a18ec2e980ff042242322c2c1fb20a6422411e803f049a09dc1ea8833105a1e9c43d854b0de616fc7de81fb20a6422414e858520dd03fe339863b01fe248a2c2c5d9047a00fc433867311e10a76163824d0542036e193952f00fe252c2ca81d9053a568c4368015025e1bc406d456b807200cc01f8f22886f10dc1828b9a886f3d34aa98f34884f109c21b8a2c8a53106ca6c44ff81b21694a428a770fb6001ca74422d8b2a07340ea881f116608b419b41ed83da07a451f44b994ce0c3c58143a194fe30fa0aec15102b305742e7815882bb11cc0ae815907421a7cab688010126128e25c9684874305741bf940705f905760ac81990ede501c0ae85c5169a1b340be88d30d3e4ed449e82fc82bb06643b786c3169a14dc307415982b2128c0ae8151280e54aca098886851b054413a415da80e29820acd40714c2056400e837f09460e840ae80ed09fd05760ac84a3003a0dfc40882d505e6211493f96e282b30dfc0a584a302ba056414683c3ad0a0bd2146c18f014e029441286f082b3128c1bf814b02ba0a340ac83c303de5a0c17d43c3894607bc1bf828b0fa252041e14159831e029c05289c7104a05620aec37f03de05749d984ff85f6052c09989cc89731f9c09789c68947501c232449990be293c528415782aa08740ab4495a5f6298a23ec4b1288206c221bc109021a29720e9c1d326aa3e742698fa8884f04240858ae083a73cf47a084b91e7d001616285a90c8a1bdc294888f112e21343ee80050945031613880c7018a074a202cf331e46091c79443ef88f6075427f43cb8fb216243c3437d8062517a185c6cf12b50536205814c860b0af42c242eb836a101400f81d901ed0b4e6378b0a859b4b3c2a5429f8caa0b34344425995a6505c1858a10834f173c34440c981920dfc0d341d984b608ba0d5c5030cb5032606481518b9a0fda064c1510e2603220a8c19902a2349c0d741a783324fea0a8c1990caa08040a893b50dc25604021804104ea08a42cf86890dc20664150828b0b8e16e4b5e89dd092e0c120a8d3b30caa520437781512b02005417d829e82a31ca49d98655280e19dc4d540c9803a4bfc0d387090396501c13a80c90356054429c88da82a30664a03827501920074a9c81510caa0a7c00f82350b1a1aac5678494835706646938b150caa1a2438481cb04024ed4b0a82292a7222fc24c847d110d032632a81a7040200746fc80c913560a7c11488948193080435382f30192066c12d80d1086e21920a8c6a902a214842c188da834f19543a381a7035500763838711003a072c0ec9608835711fca948274811b504ca21401d84b21c7438d801d011a49ec3aa92fb177d023600e871d0e364f4200ec2590c9e1c740a5871b033200740c981890082023406e86f100162224a6286aa811b007402082d31a920964327871d029637e4600401d85a600741f7801d0e3a1c6c3e582d30eaa1c440f780f8803b0bac136871d05d61c6c0d582d31a921d5436080a5014e09646f193b5011a1a3c0cc8663003a500439c964d06161e8a00ec01d1a921b0438e814b0e221c6c9378ad72dca109c43e85210e7215ac3ab42eb84b21c7438d87cb0e2254a45bb827485a7193c3aa871d02961c6caf08a8d086a17942de86a5276e1f140d7408d84b2193c38e814b0e3606646f182eb0b7a10d42cf82d3035e4c74046837d07ea0fc413c437dab420f2c707408da4f602340d7814b136a4f12169c64f0e3a052c12c8de303320df430f85170d5213dc1f882d30727037433642d38e0a26ac16942eb8e361c7417585030332107c28b437d8c9e066434442598e3a052c3b8419983321c1c38e814b04b2182434d81d884b3066438386830ede09644b742eba4de4c740d74259ac1206620d3c271004a18720ccc1a70cfa096423f875503321c2c17585cf281207bc58842f9893a243212cc1a70e161dbc341896e8333069c385867d0d061dbc0cc847f12dd06660d3870b0d061dbc4b781a706fa19f40cc8025072506663aa81a703321c7c1bb837d0cfa1a0c05380a501ba214443685cf05f2267c138961d04b111fe128847f0c5106d612e9630834f1dbc0da93b50dbe1a0c0d3807f164a25ba0d3c1b5253a1a0c9da86df034e4a241108b2512210e4e30e8274834f06d40b09577034e1dbc341867d189a1b7c0a5868a836b052c33e8683280e06d41c981af0e1217cc345c6bf05d6312c34545f3836a2e5c1c9c6bf036a1dbc97f814b0d06088453a853907261ca493d868304421dbc41b87e50c7d0e4e0da814b0d7e1a0c1108a750a721dbc38481cb111a18fa0dac393280e1dbc97f814b036a02940a5876f0d7e20dc62885cf0db617cc4cfc88d04f106d633e876f0d7e06d413a8c510c521b6c2f485f2872720eca97402b80560e4a261c02b0985267601592ee8f9300ac3e44995805651aa0e0c02b038122ee01588ba916f00ac45b49898e2a1c2c0e543ef9bf20fba4c2c68110e925be0ee87908b9b17341eb49658f1a0be23aec9f316d212445c646d78c7a125430744d9a98a17441fd84ac86d31b5c1b4875d09b243121c4c3890b3d178e43985d10bc6) (ReplayFast.packedGroup 6 0x12560af8612884f1dac3b48b6088172fc434344098092271a1f3cab30a710a0e141868c86a30d44aa743e3837231f415e82a721e50f3e52b858f0972254402a855686a320cc3cd8722868316e40f143198e360064a644215910e08549a781c7038a501c3b980250b9e171c02883190eaa178443989851882194c32a81212cea148430f802313aa0cfe4818bfe86331f942f28388842b1dcc0128215063200644514319804a2f1a15dc5990c1d072e38381ca857306bc7988b0a85471244642428584fa0a1438b870d04e2582420542858e2e1c6c14289350e421c34337855302be0d04366869905fa300c48e428584fa09c438b870d07cd09f613887210aa6057c2e796090e42052c2ae84650d462a846294261824200dc2138ade847314940b5c5170045057e31e87210e3608e402896090aba08540af841b28ee08e40b5872102960984290805b25f613c429d8a8b0725098638b870d05de099c10a87210aa6057ca3b816b02961c6c2fa826104fa58dc457859f0bca14ec02d427d8bea1c842a982672dc60986090826b006e12ac13086191286242a135c12114b600da0afd60902bd098673896be82bf085401182390e2e1c34390814b0e361574130866f0aa62bf430f87f1288214142f287312526300c1358851263a057c5d4426b883e20f4279833f0706313a130c6030473173c10ac721029618f413c855108e505ae38b870d0802100c0b581bb8c6e58220b5c40107ae1c5c38682ef0e42052c2ae84ad0f3a1a7401185e503761022082c1b9006e0a8c130407985760ae40fd406188ae0c62011cf8100c2008c959802300c244248ec85ab082201e48ab810523e2217410a410582a24764208806125f6298cad5888b01aa20a441a83cf288501e68ec841100f247c431e92fb14c627ba03cd1d9082211544f7402380c2442401191f10b4a10048ab807923c6041499b816b01aa2acc13594fc820b008c20091d9020a09ac13e89ee820b476403c91e3004605cc133827d004647c42008061221227bc6198247020901e68ab802323e21004030910900f2476422489ef042b5aac619826b048e0354082c2a1239a548406d8b2e80f3455c02580612212008c8f885a5080200c420c91e10886537c2ef883f23061e3c3cd87dd00fe392c03294eb04a203541238bdd051a59141b791cc804710040309109006218f48ab804b25f6478c0118419008618948f096092306537c2ef8475107e2c14a8f4023a2ae173c2009109050a018488491d90b560edc31e92fb23c6455c025803103ee298c42589ef2d56222c01182a110521f7c41a83cf282e0854a059183047201e48e6877d1556041401b421584a2099410a8a1106a227a21e7d1e308ce11e4a46852e850b476431e840101aa1254b554061a2ae05441e79109202a018497d91f10b4a13fc22e83e30802460c0b982670eb9018680a91090fc2476406c804b079e478c51e828500c21e7c01b8793109253521e7d109202a221411d83cf0c7a460c49c94872a3607fc2f387ad0e3247cc8ab86710802132c2d4804b01b22164976452fa816460a272c4130a3112e620d95a488db185c7a64447807e2a7201ec03d0076565a206c58d03c5102e256840385de078a1e2c76b0ece3382121c243186e417c11d907680a7014c20686210bb5051e0a394f287434becb048474858700ec12382c329c10d3e11e89f085e7092427f429d857e1392139c6030c25078e0a885d083bb12e41d04181a0ea417411e90ca82a7054c28a941682d7010c43540ff8dce12b207dc7df0ff614bc9fa409f8ffa1f8a038cbc30fb600240c0406f88020eaa01bc0fb211200dc9378fbc806f3ce407d908901b2361c01b909508ba03fc84690530b4a09240a884ff29e60f8c04f90630802105420587d30fb641bcaa3909121161fec3d281e30b724b849a981dd0ba201c403781fb02d61b2c3e4846d05d204ac1e2907b049a15fa07fc037212a414c01685a504921cca01bc0ff0c7a036407d908925f642342228037083222d201bd05320c6012ca6a87950f4200dc837866f141503fe07d9089082a51dc84840fb9e72414c07d8fbd0fc2418a07dd053053a425479c80ff0c5e0f1c13980fb210e08e46f1906e853b115479c841120a63ce41e380fb17ae421a07fc0ff05e63ef414e827321290a7607f845520a63ce420896a481ff0f1c07f909520a6091c14e40ff878e03fc83783f71bc503fe1e3905301fe08e414ed08701f63ce207fd053007e0bcc7de83c704e6425422a85d913e2181414e80fe84e7414c79c84112d4a3ce42089053078e10fc229908d212617941a78e1504e618ec16393ba865f01cc2d5823b042d0bce79c80d90822115c82996ab20c50a762008403081e422c84885b903b9072e38881ca83bb0544a6c40fb865e0a7483781dd211200cc07d90950b0a08f441987dd173e115407f40fb82a2422407d861325f61c848468447212503ee844829d02a20774b5294dd0542093445486132c1205f433088032b46037406f86f105e603ea14ec15103ba4224019832f053a378c84a432f8822422214ed0890b0a182c4198fbd0fba115414e41dd82a20774a8d85bc83bb418c844832f20de422401981dd0b9e256484a823d0b11077659d81dc8b7b418c84481dd065f1f847de41dda0a64254844803f0b1208f4837807f164a))))) (q (q (q (ReplayFast.packedGroup 6 0x75c7f542fb857a10040389033002a09ca156d02f1e560504089c4cf154901c62d2814300e2509a072c143080201dc81a82bd0b9e0a7c80380e502261ebc3c984871fd50aaeb0484d885135b6c24a899a84fb156404895e284d707ac210885284d316542f288c8847f10641a0414d888a0532106c45707c905662c1952f12f1047e1568b4e81fb539461240ed82aa1b4c4ce40b98602092457b407d9026202202dc91d053100563378015278609f403e855301da02e4937805b01fa05640f793b5014e03745e785730ba503f693785530cde04844eb82c7066604445fa405b84e203b497d807d278609f493784012cf6016a05cc271278601f413e80150e221c1c05c896e81f318fc5f182d281db4f0c03e827d002a4f4409093c300fa154c13e93d11ce219bc72c9349002a275c13885f5037203b4388870712de296c2558615273503b603e93c30cde39649a48553002a09f49e889d7037239c42fa827114b628942558c07047e4e6c26d8619121501f69e1827d002a19bc38e811f00fa0dc407c8e592e0603b420e84190b9e22b405482690c3e278c01140eda78601f433780f91cb25c0c1bb83710e321c3c177871d002a047c19d827d0bea072c07685e5159503e603e93c304fa09c497d93810e3a49bc1bb8371002a047c38c833b0bea037c06e80ed037603e2076c271022212ec2e789e304d600dc38084aa80fb4f0c38e8015023e09f4138807d24de09b41c081590fce029c05285d3037605f44d888030b9e25d203ec1a90e4d00562e793c304fa5a6c200866f041a01f42db80150e3a0074340814b086a119402d80ed24de5404b1b96e501760ce44fe40ed886a39644ec80fd06710056138807d041a03b497d93c304fa5a6c0e5841d08ca00520e5c4010a9a016a076d3c300fa09f4076837506fe1d1410680c301be0374b1b874d05ad01f62e393c30186200c0e5820d0cde09c403e8e59121205f448e407da786030c40181cb041a09c406f80dd05b60b54077807d14690836138820d0e8a55b4b09855105f604dcb4283ff0a42156a106c5c7041a4f0c13e944105121fe49e1969b018609c497d86c10a42314c00a428982961972106d3c32d361c4438e87070d0251040a582ef086a2c84290861f18a6008a08fc2850e3a2aac09081590b9e047c00a852128d213a4155899b1935005600a818f8c3e008a08fc7190a6e2c7204ac27112490056352869d03c60254350869d0d5209b408f842310a25a1400a804509f6272c0d88602823f1a743548755041a047c279841e823f09c423283830ead025693780950cca010406e80df083e03bc1f8811e812b49bc3aa820d0d421a743548095083e1e0c194892b0c050256138926f012a02e41b4820d0ead02560a58095031e029c052881f0de10256937841f0aca540413883e90512073427a84f70fea4c0497d85e90c220252144c6f10a6a13f414486a10c09025613394410c0a0b6c2538431012a0a5a302c26728820b6c04a82990c0709b4a2081fb14ca303c011452f81e6504223acb431e5509361d6827483f707ec12642a78a5e11d20fdc1fb057e0a9a297c02502fa21ca28ec52f0a3917ce5578ab10bfa291a2d9cabb130e292a24fc49f1706127c5c385fb16dd15c643984ac87e30fc44e3407b80f609e22add26f083d13862d9855a889b1134b8742a9853a047418082a90ae105a60b484e1047a09247ff45ed8eb2408207dc2df01f517aeab688688bcf0a7442c400f801e4f121e2c63d12b104d609a8b92817b07e405e427b8d4209ea03fc01300fd07663b683c48107020c0ec45298b7214a2064c01d01910566138815886fb00fc1be45df8c7217aa2edc5ed0b3d17460088a288b9b0a7454f41a3834655da1f5c58f07d516fe27388dc8b7b276c32684890e7d166607f89530959162614582f48977044448542a785520b0482841fb83f6005c153824c823b047414e84bb1fc50d6e3db835b277a189a2c2c0c707d24dfc9bb841f2aca5a122bfc1510e7112e63b995290aa602ba235c143006d0f5e2e783d6871f08dc4ad8141048505c613c849d08e504f631e83d702fa04f497d802508322fda09ec13d25f65824360841d04f104f697d96090d824f0c133826d1bc6306c142931d2c9a1ce431f838f0972008c01b8bc9027a050c7be8f83192a329c5d7846b2d5208744118c4703824ed40b88b0a897309e42e784b8880b10143718249048a3e5203fc01f00fe19622b5c2b707c5134e1d5802309a600da2aec2c1057e417a2adcf9f15a23e8a2abc40115f114be2ad8a551499145e219946f0a991386825823b234512ee1548fd089432d14011436791aa0d9c85884d5246d0cb631c8388862f13345e642b58c8a12ec27084a0856315ac3ff8f51005a3f5a044c0cb005202243f2400f8242066400741578fe620340ab422b80463e1412383b51eee0ac428b8f3904560ad47bc83f709a60bb215ac0432b0108ae7c283b5048e3ddc15885171e7200eca1387db10621f4c3fd807f164a07fc01180dd01be099ca86832d17ba08ac2c68317064e3de47b78043056a207c7c388570c3d145e1da8f85048e0f847bb42b18542036c7b782b10a0b2aac01b43f79ef20fdc2298f8287ef3de41fb84551f090fde0af83f70c25022604481bc89e3215c36644cb8d3e227225cc2710e7232a4187826d2c99) (ReplayFast.packedGroup 6 0x3e0a886bf0d8a173c0cc808d001e19fc168814b0ad217a45908278801f023413381990b8a1afc362872f001e048406285db03de4f540538572811b02342e781b3288502360468199025e173c00e806b04ba1d741bf8360811b00940cc85c50b9e0074092883b011a5bf41c7875c811b1714012812503320b44167883b2542173c0464199825e171435f86c500d60f6c0ff84f11076177c12e8199024a0d0c13681de87b704bc0358579003a173c1a3882f078a08f45fe43c591da20121d9c5cf08e50e3e16896370a710dfe1bf86751a1e14e21bfcaab046f256c0a4823686c325e4555938e868f01ac1b0425d804a20ec2b486550ca631440e1806b0b8a1b1435f84f1157e097409785cf003a09d40b98b25036a0a8c009806d0442009c94c85790ea6238421586c703a60d1c124814686ab08dc9c7814912b50d0e2e286bf0d8a01ac27885df03864f520efc38b06aa048403e41b384ea171435f86c500d62c8c31584f0833322340ef412f8b9e2a5c55a88fb0b8a1afc362812f0cfe04942f48425164259b2097c5cf152e04bc1368424825f1afc2e7812f11f62ad40d98a97033210920d9c67d131221d4b364199956a099c529861914922a2447d833b15720e2c2fe86ff05fa55b42518750825f171400e86bf0d8a01ac0978a49048214cc59684f0825f17142e786bf0d8a1ab4035819905ba55b4a20875110fe31041fe81cd038a04bc41d93a907664b5453e8a8905421a0c1898ab909de201c1a1915f10ee48220ccc5cf152e2ad41bf867505fa10942e2814b024a20ec33a8a8903322ae400e826714a629240d9853914fa029c373957886ff2ad41bf826d04ce2a2417e8e7114a6292434186191196245c55c437f8b9e11ba085d63d0212042c571436185f611ac011434181a21f9219cc0370046144417d81430aa90c6634982bc85b30b3ca9142bd8d6a2e7442942a592f254342c141b792f22f742c14181a8fa02aa0bdc0af0b05056e89a82bd054a060484084bf20fd053e552830d1989033e88082ed238d028e5a58a64807b00f482b40598b2a1674340950d2c6e0a0c17f81cd00b101ae534841d08360c640358025014615140a7815b019e2e542b685650e121c4c298866705de167c3b28655015e56141f396db024215ac59c40cf8836053ca0a806b051a053c0ad80a302f6158c21786c90d1a01ac01283790506033c346417b883601ac0a79415280e0a320adc41b029e01ac01288c90ca62bc40ad414f80d6054444340a380d606dc051814e819f148406789b4829f106c381828c8147107418c82d9036e145c03586130d92009420d80af1bf2221c19c814f119205ec23b88db10b6195402081cf0c02028c2d7890111b10ce605780810cae02b434680410b5d06de2e082d900d6009436481b685b301ac20e8319003a10cc50181d182ba02ba098ca13120a1204247830f140902eea998a7080d7005418c841b083a1b24136806b2db610cc81e8ac108c901ae2e3826d0632106c20e86c900d6127436a87550c463104091833902b612d40e880cf0de204c405d86e908ca0b640a5871f109d0b6624e8747002a2b543968b950ada282416c89d6867300542328a02865b09c412785ff0e7d01ae136827106321b2428186630e7259340f5806b18550c6620d86c906320cb41368a9b0b8e054433d86fb066712743aa862318810cb618c826d18ca306c36485030cc659e4654431982a21b24281866306320cb49fe8c6526962832196c6c906320cb40a8841b110e5054a3e801d06661a34a99852106f22bc41b0824116e90cce281866327fa1ae445287bb1616278454d8503193654cc290810925922ed2196c151110e0c6400e841b280e2c2c54d832d06f612e446d812312b50cb65b68121020e00da18cc6c902a24ff454d83070ac2307a0dbcadb036d0bee00e82fb0632008c4e083298b9e1cc218ccf4d0456259a17dc151003a3e142948f7b14d2100420e8f7908aa3d747a6891b152a0ed4233846925463df2156cc49075203d41b442a7a5ca082a151ca151986173c15142698a3e008a12cc9710221051e02f8146842b0fa415341b78c820cb208acb91129904160a8847281831ddc06040e587b647e200ec151003200542e780e52992007405740e58032054407285c7002a009418c8105002a009430987650bca072a082c1510032005401285c70b9e0394a64823f0eca09a4443401981ca054400c8105022a05062e28982822b078c33f85e2820b0f140a540e582a2039400c840b0d7e1b1440c401982a223e438e814b003103962e793c502a2173c00a93311242085413a80e5047e505400e80af04a200942e3859f022a4cec4eb825922fe454c8808b01036e4032072c1510b9e248400e812102a2173c49087110f2205442e780152662248410a8275003a009443985e104ba18ac329865516964cec4eb810507c629948e591c7098e27e203bc26702e609b413892fb035201dc73880e50a720e3c0b4833b1536294c22c8ab500ba2a22072c5cf0802035431f8a490b0a15e447095a1004620bc22e85a509fe386c7b5407784e22ff411b938f071e161a038cf2b02823f5c15e82b1080240bc156903102a20bec81684bd00ee01c407290352066052c18c42fb855a40c48178f2b02823f5c15e82b1080205442e782fb09aa40d432994b12066)) (q (ReplayFast.packedGroup 6 0x51042324057804a003c0a8944102f216f202ac00f00d6008c17d8a2700d6008c007840d0802054411f931d006e050c30f80550d7a0a84089810080ab35e4443405380d60e9c00e8025001e014c0118057140608fc98e8059121e015202cc00f00d619c432984f90c3d015e007929280a7003c5e9801d00520094029872900360544007805708720164219823f05f101660e8802880af00a4012805302ba02bc014815d003a10cc98e8131025d014e0078151053e1f542e380868053003c046829f00a60224055814101761b3c56d868528fa028c16880570b8e0074200801b00d60e1c03880d504ce08cc4968295039e3964014804308560cb433d40298542003c035802900b2012411f842b085257d40e940718156015c00e808d025a0314007808902a20a7c029814101761cfc3678adb28fa028c16882a10802006c035828d11a202b411f85bd085610a459185ff29ba070c0388fc0828307fc10f961305ea1ee41c3412d801e023404480ab00ae014c00d9441043e01ac007868d05a21a140c0819904f608fc0e6804703860502055c08900ae014c046801b001e01ac331802305f602aca20868d05a200dc0a1812d03221a140e1818c8323003c055806b032207340ccd47d0d0a193c27e41918cc6003c029808901565104035802305f6023434682d1006e050c096814100ad06360c0827b047e011a0a0c5c705fd04b647788f711fe05044794101a2b247d40eb910a81570bec035808900a60234007833b02a20e2c16880370cc6008c0a18e71150e599451881d904ae207444980ab0dfe1cec39b81e70dfa2af2055c5b30be61a4415e4089801e01ac08080230c3e003c0a8808d015601ac13680570202008c17d82650b8e009400e8171011252ac168803702862412080c00f0156099402b85c700d609b4012801d02a2066400780ab047e023413280570b8e01ac1368025075e0074029801b02a204b456d8389046602cc0808b57271d040613680ae815701ac136802500ae0074029801b001e107ca3e80ab031e5914056806b011a006c00794ab04ca0db4062822f1319015e0a8800f0aed0156007806b0cc6008c1a382fb082a2a64540831914d5014e00781510aee023400d800f00d602ec427947d0d1a1a1456d82d106f20dcc02a823f0302014c056818e80a701ac007884f011a054405d947d0d0a2b6c34682a105a20de41b98055047e060400d8235003a100406a8267031e1b3c12781dd093208741e2805700a63dac7b484bd1e6d014e0268101229a41dc8d08053233904062d985f32bea141c8744057a336452c4b681d721cd015600e800f053e006c0a8806b083e01540ea805702025a140d2866d0c3e008c51d867a8203003c0a8806b282616f419c4055883e193c27e810107da01540c681910352221a080c9bb0202504c053804682f30544007806b02e2107c206960b117e0fba0b8c5b907d2078a051d5232956028a046c171011a052c00d8151001e01ac2bb868d0506107c0179636811b02340b8d31d001e0a0a097c06b025e28c2098c34502f104be470845d105d01f64d4807c811b04bc0a58151001e01ac3bd8131003a06cc0468171081a1fdc2f884010e6a40f42968e0f0bd905c6097800f02a21dec00d8131011a2c940a581710711023600e800f00d6023429c80c48367007400d800f00d6548ca5587b116962c94532808c82e3054403585b90b6a107c0b84131825e003c00e944108ca14ccb6d8b74825f05440a5800f00d6198c136801d04ca04c4097857713062b6c0c083e9011104be09796db207a2c7c092412f9c1e04ba0ccc1e307d22b6c044413184da099400e8151001e01ac331823f28fa1f3430f812f8046160c09240e182a2003c035840d2c1621c4285408796961d94532401f801e01ac30f85830189006e00d801302a2003c0358851083e582c0b8401b801e01ac2dc823f03c6007400d83e9003e008c0988e0e803f006c12a8087004216e42cf800f0caa2d2c232401b810e003c0a8801d047e006c33183ff288204bc23281310042007c009964d033203840f08c1f063232a20ccc021003e006c4e38b0b1952307c0a0c69303cd04c649d80812db504be007815100360ffca2080870cc616f4a0b8a11074e0af43498130810f04bc007815104da021c00d83ff288204e6a0b8905060e04c66188c2309122802097c06b001e0544136808717ca008a044c59f0bb6194432a83af2aba08c4044802304821cc2044c9a1036e25fc0a48904810f003c0a885b904da0994035801d03c608fc010825507d2167c32a8b4b027202240598131010e0f7c81e8e0f011a04bc0624131801e16e4132825503c60fa4010859f0caa2d2c09c80890ca209b4035801d075a55740da813100460904ad04131803a00840a8800f00d604c406240898042007c00d801307120ec404441318c3e04be152829f049a2d2c043813907be4e3a056c12f003a0314007806b0282167c32a8b4b02620994119898d008602b2098c151001e09d433d873f282a04c2097c151001e01ac20f8576825b0544007866304da0492062c00f018a09944e740c5801e054433180c5024b56845c68a4904ea2cac1ca8619171e30d44f98b890ed20c340f480b70d2204b459c89950d6604ec452889b16a607043f98320818b003c13689ce811b256c01196db1485) (q (ReplayFast.packedGroup 6 0x3c0b982db0386173c0ac41c38a725a1472c81a30386540c11741c384da14ccb42858908c906d601184151ef106ce2a482da81634354106910280f701ec05841b1a3ba06be06a8f852b56456a0d5c7e9159905e66cd84510bae4eba0a7c2711406053615d82aa81cf09c420080e70dae16ec3ad80c704ce05345f3817304da053a0a6c4012882148c4bd88e7047a56c2073c69f2ada1004a20851f0aad002e0058d0e80c73d3ca3b911900c6447431e9101029210540bc8015152d018ea3b91191e9e1054007911f0b4206ac88b80e728ee44647a7814d25660f640319267037208fc0a186ad058e124a0a6c0e728ee053488c41ab81ce06ac1ec81b8829b447c2fa814d223506aea3b911901ce06ac88f84d51e9e050c20a8a92835751dc88c8f4f0286052c32992b30356446c071844f082a277c1388b2115b906ae959810328ee44647a7854703550536395831681cf100420c81af223649bc031d1130bea51dc88c8f4f1faa053407183e7263a445c0dc80e7001e050c88f806310aa0ad20a6d113029a44520d7d477223206bc2a385f50cc61334379872b198d06be007911e83572bec0d781b92236133c0a18a2e83530b3444c41a78a4e11320ccc02312b656820c8c32705d5049609282da82b30f640ac418f8c7a1c74a8d832505fd063606c839682bf057c7bd4181802a05ee31e817988e6221c20c83a082e314840c741679e4e3d8411d8f4c82bf11a47be4033801e07ea00bc033002e43d4138815f0279005e0198f4b04e2434c007801701aa169c208815f2b5500ce31e8613001e301431e803305aa15ba019d0f7002e1c8487d8441027a378c443954b21ea3d2c86f84670b4e135c420803282bf057c7e8844525f643da0afd0f102be00540e8861282bf4acc87a861308a610fc87d90f7050a0fe20aec15d1f463cf426a8f9e82bb139c46f415ba88212c49f7934c807300e4a7d4159a07a31fc0a7c2712d0a40f40a788fd17f9053e138969915360c3c654809304fd050659a841308d9042e090803702160fca09cc50b0a46008a019c03307a504be138812f18ed04c628194290e9620aa097c27119b60c3c55a412d90021ada092c2d7030e252446b41138eda109c5b14101801e250207ad25d06ca09242c5409f8fc6027c3f740e181920b62062c36f066102eeb3f8120816709b415140ad8b4a082a028c01500a102ae35881490625028e14293c2811b0844219408994ca063a043c08708ba116c8fa4087a032116480b407d8a820e1a03ccc1d093501deb6d80719336057c31e946f0a7501660a88b8c80af14f49378c0915ce015c1248aed1199015e29e8401083249bc604805900ae498c27f8fb280af21bc975805680b33d0427f90c680af132491d94a31f510156029805500ae529c11080450f1a099493b8ac9167249bc5bc405780a60b1c564805524de0b1c136826f00a601442c18b3880ab01540298121294e0884a9482650e8a015c4b2804100b249dc295847d035501665648b791671015e110812100ae03d40d8950f24ee17bc5648b6480af0e0c08f858b056e0cfa02ac38d094214f403c805305b60cfc23e87ce80a7054449983b28053106c091401f8be2181a00dc6850b2a194432a955c801f01ac00f826d0036008c012805300521dcc0a8800f04ca171c0c780550bb60fa402c405580d6003c0a88029003e014c136801b031e008c2ca805506f61a2202ad34f038a071c9bb8be4803700940298029003e1dcc035800f02a209942e3801b00aa01642ed81710c3d015630f859528821a241bd934f038a071c9bb81388037003c00d8055018a510461a40558052007c00e940700d605ec2ca801f00a600a41bd81a68037014c2e3801f04ca009400e80290ee6501c035801b001e054433186710eca176c11986530caa193c090961905ee0494152938f0e3e591419f815b029d014e014801f0ee601ac00d8151001e198c945840d03c623e43ea840304da09949a786df185e071402a80e1125e0564092401f8052006c007815100d6014c133801f081a078cb0588f90faa16e417c823300aa0c0ca20890f054a031202ac023048250a200fc02900aa057400e806b00a6099c00784652882187c02b80c50e3e159400f82a5036e25e40b3842d0a6210f202bc06b001e015423294410c3e00740468055003a003c0a8805304ce01ac2329441018a171c30f823f24de0ccc5ec84a51535015600e806b00a6003c011929300aa280c98e926f00ee25a202ac00f00d6008c01492930c3e1c7c0a580570e6224ec0bc92a30481014e0128151001e01ac02980550046015c0388a9b1936383c28a8179141d01c6012802900a61c240078713080601ac02a82fb00ae107c011801d0036054449d82890a7e00dc0a1807d00e2225203ec591016501c649d871f278a17c4a0d86490a22330c24789e480af01ac0118029001e1c7c00e926f0a661cc202ac02900a61c2438982ef001e100c38f802500d6057402a931d00e2015c33d8a9b2a5601f202bc02900a601ac007815102ba1c7c00e805702f62f0406240578c3e510439f848f13b5015600780570c3e0152038c1a7278a1954043405580d600a400e80530e3e057402b817b0189014e00e800f00d6014c02a80710112023651d8bd28113054413a800f047e05443814071803a014c02a800f0c3e) (ReplayFast.packedGroup 6 0x2d4c6408b0718b1011e136800714c100761338e5900320054005826d003a173c01080c727aa4f2c024903d08665b6c02381c914c211944c783231392506a024c267002a173c01080c727964f5472c968504da10742c2819914c2119419580c308321272010c267001609b462985ad0c7d007600a800b003a0b2c0ca804522d210ca00ec3c3002a09b42e78465003a002a00cc015001609b401082010296173c00c83c92d0a0bd410f801da63a5b6a00cc00f04020b5c0fd8956802f09b41de8387123204b2005c00b0b9e005c00583d701ce31fa005c26d17a6002a00bc26d04fe002e00583d70472005c937800a802f005400b895b0436173c00c833b04ce002c136823f083a048c011827115fa56bc3b683a5103603a43f98b31017e2a3c4854017802e002a00cc00b07ae002c09e80190a4a05ac00cc00b083a008c93785330651005e20e83290045002e136804904e2002c00a809a8017002c00c801d002e012433780150bea01948818f792302477c242803104ce30148ea807308ce523442387dd04121d24150850480e709c464795cd17561bfa032c01901aa01947a6910f0b4e56ac86a4065978a002c00c8049002e005406a94dd2ad20a844198aab01be03743cd81fb086e019410080f708120982005c019003a005c024866f0296471c880807329ba0a841639277008203c400580988033012400a8018803b012419d807304e2005464780a30bea007497d8b5b04ce1b04ae68add17565b5a039c14b014600540c0801d06ba149200bc049002a09c400b833b000e01cc04dc14d030101ce19d8e59002a0d4c5f481ef050a06b200bc2671cb25a1402480150bea09c40398c8f002e229cae68add17560592039c2670cde01cc4cc841102cd01ce2fa8271171a2d7c3808b2a802f39c41338049002a17d41388c8f002e2d6402e8b26802f0124337810101aa26640b380172d563f9c024866f02ce26641979144802f012400a82611fa601243378999002e059c72c827106ea247c0c7910f0b4e02c200bc2b1009219bc06a8381070e0a84375871d050a5374887910b1fa6438426b807301360efc36886470596005a080c9a3062901260ac80d502ea03fc02491dd22063de44c88267001e091c5ee9155238e0c9c59a960c80932f140ac817501fe037406a80df04ce003c08081af036605cc0d883d110521dfc0da8c130502012486a915d03ea1f0401b41b59e9a3d747be822b29be106c7bd41b181ba06c20d9c3b505021ed20d8c26717ce09e207fc401030206c420880ff076906c60c08401132203fe13381ff165a2f7407f8c2082eb09c42dd891b02ea5a94886828121a905d606a910302022d420acc271001e25040ac81b10b7605d20d8c96112ce0a044b590d48337031c0cd93d48177010405d41ab8542041c28240e581ca443a0d4c36f24fa009a0c0c023081e06d20bcc27115ae1ce4184964c82ef13bc134417592360e5c27f80b082cb07ac9cd4159926206c20a3c4170a9d04c6012858d0b2a0ff453d4129807e1bcc26b81a882130544647407580ea3d3a056c65f19f901d60568f8902123e5422a80751eed04260568f890c7a3ddc03a843f25f63e3203ac075015a3e2415f82ed29ba134426b84c509ba233c7c88f931f1e0f3c0dc40ada4de02b47ca863d02f606047bb80072d0a1d4413682fc815b49bc98e8f290492003c7cb81b910de0b2405687da81730edc97a893e815b17d40dc8f2908ba138c7c680ad1f26038c64d9477001e244a056c4051e5205dc01a84db00eb003c7cb4069a3f20acc8d74039860202e4094402da53a0ddc064872a800f5a1472c80070cde0054138800f0ea21e140168bf1081a24749a4860c805b052c2e287891212165448e40078542051c003802d2d0a39640d18178805b1014080803908220184016912880c3091c12290328073101406a80392c1e230a01cc40501aa5614016815921b500b6202824b120e0a047eb4007828e5a1472c81a301aa0a840848131000e05e4080802d2b0a3d447918061007201d47a481651ea900b60168f3313263e82016c2b1015a1f6c41893250b4a3cac22e8e35037e3e6c13381731ec9001e098814702120354150802d0062080cb2d87db000e012c007879910620b6c034814902ea13fc9928fed28d23faa0bad1751fde45bc2d4821728d2459a016c14702125a1472c81a301aa00b486d800f03660404ac28159ab5644a2016d6851cb2068c0168fcd001e0a040d98fd6805b051c08496851cb2068c06a802d02ea012c14080650fd6099c3ca87a1289a05640bcc00f036505d622e80d5001e43742d086f502f24e9c86b816521a10566890817321c904c60a381092d0a39640d18acd01aa0a840988175006e071c01681591252443400788c5221e1bd40bc93a70355071e7a689372d02070e98e8f78835743840b2910682b313fcb61915a82633c9c7e98fe72c1a4062084d6851cb2068c5668159262a29240f98109038e04c2084c109170105661388542826309c45c684012d0a4c5452481f319020d645af858902621db45a3812b0b61051eb428e59034609c406a82a102b22e34566826d04ce003c0d581c3091629245958b5f0c324d949cd881b0fe6071c7bb900d220251841138146838f273c0498a7283871b740e1898b01262f7a0e1c5cf139d056629c826d04ce)))) (q (q (ReplayFast.packedGroup 6 0x2b404c8f79022a3e14a3680a5004601d47a684d5069102be79380371f0e02b404c8f79022a3e147a6843709c63df40718f7f0992326a056c0991ef204547c28443126e4dec7be40998132039c7c24099878e02b40578f2701323e0c2d185f51e9a259c0688b0d09ae04fc1d18597105a3dbc162887b00ea4a9419393471ef902b604c8f831e9a02b403a8247137e0f1c0be40ad82d23d3404c8f8307c23d8409480d0813305a42fa8099015a3df422480ef05f63d345e28f8707aa20cc3ee92e900ea0f841da886681df02641e380ee815b02640b483c7292203ba04cc181078e17d404c85c3015a326a04cc1690bea0684a4881971e9a3df41508449015a4c4404c83b4815b0f1c17d817905f63e1c268802302d23c9c0568f7d0f160f3c7bd4181878e0bec60640ad878e17d42e181691e9a259c068866309a2303401183cf015a3dec0bb8c3882d30f1c2fa816912ce3d341fb8f7905f610dc0bc82ec82d300dc7a68f7905f605a47c3417d85f605e67bc8f87181a137426b803715d23e0a0b4c45518b903be2fa85c31ef23d344b3886681a30bec7c340af9e4e3d847bc81791e9901ee01c816909ae086200fc0d108f229e4057801f00f60a4c077416582a202ba047c13906f6173c2e5808f02c9059e0b38218811f023c315882082cb05942564139801e039c5a640b384de02ca09bc1370271006647a80188253117c09441138c5e044a0bdc30f04d5051e0a38182805b039c0164139838a04e20bcc23d0951055e1a5815682ef2dc4236400589820012026c04d18a905ae2d292d707964e1a0b3c24309ba00e2028c5cf00a1050614e81410bcd0566591814a827b1d7c182905a81ff33141868bf481cf522c0b3863d01ce05f4a62816b083a4bec07f8159027a072a0b5c1bb291618f404a9407011e4bec1a080d481cf18f407341678c7a05f408a800f0c1e179407380d50b9e04f40b382ad02d505d64c0830f0e7105ae31e8cc31936123c0214097812e06f2031c063222104c6098847508ba3e82042c53119fa3adc2ca84eb2ab602140c595028263115c23a403d888e0df401e4007800e04c2016c00700590456003817a81c3001c07040c1800e045200ac0150181059e003821482cb00544e14105800e04120b1c0070849056600a857082a7001c126414f802a16620a6c00702a5052e003828c827b001c1394139802a08b2064c007019104be003843a825b001c47540d3800e034a017c015005d040600a867081ff00541fd40fd800e502207cc0150ef103de0038aa681e3001c5c840ef802a2d2a074c00711b5039e00384728197005406540df800e2db206ec0070f2d03560038886818f001cac040c3802a15a205fc0070abd02c600a88aa815f001ca0940a7800e370a052c0072b21028e003954a8137001c4314099800e4d7204bc0151049025600380ae811f001c13a4089800e27ca03dc0150b3d01ce00389f480cb001c50f405d800e27b202bc007143101260038a1c808f001c5004043800e2852012c00713cd008600389ea803b001c5114019800e281a00bc007144100560038024801708f4153854a800f09c4005826d000e09e45fe96992c42031c00a81ef27aa029c0528267011e005c24585ff175a1fb462182e5103e209450b8176802f002c0038279002a4f5405280a704e258841368017003204bc09c8023103e51b40cd814e8033005c0038109001609e400a93d5014a029c138962117fa09b426589270031005e138800702122ad413c801527aa029405396210a0602542868ccf07261a741fa95f6802b09c400380170212005455a85131985005e005826d1ce209c4003969917fa122c2ff8b0904ce01745d64015801609c4136800717fa042458b8097002a005c00e89272566039a00ec271000e58845fe82790033008ca36855101fd005e00381092d0a005c7938023082251dc807401784e2002c0038109156a09b4b4c812f124e0c241de8bec802b002c138800717fa042458b809704da5a641ab827918ae0054b4282671772013c10e8ff31fea04bc49380170701005600382712c4209e42a8800b04e209b4003969917fa042458b8357002a246403d804301ce249c07f4015800e002c13682712566039c4938a08800f001c00a801d00425974ab2841f00d6006424e88750daa173c1368521073a129c25996d508ca15b4061810a802b006401080c707d6001c005801d2a02173c00a826d07d258dc290861f0046298407e8419147615b42b288390186506c1ee842d0ce21d9414780570d9d0086005801d0b9e09b4138964d0c7e1ce416989812c66094a00ec5cf000e00641368271014a0084023898118a60074a368023009217441c94049801609c439c850f2cc612046594047800e07bc06e80a5014e173c00c86d502c606f4937881f12ed008600381ef01ba173c00c826d0832106c007801d07da0fa44e388e501de03dc16b8088803b099c2e78007002a002c136863f18a6280c49d81a502e60902003c5cf0032001cb4280150016008412a80472db600743384047a58a001a00ec26d08ca28e45304007802a007402380070c7e3964b42826d034605e42994007801618fc136827105a603e404b900d000e05e2023c01d002a173c13380c727964f5472c800b04da09c4023895d12d2021c5c68113159a07242a3833716be) (ReplayFast.packedGroup 6 0x2e82069cbbb01be034c1868bb70045034e10989d28183037c18680c081970de406f40c18106008a056c0df010614aa054c0a9012a041420c841d263a02cc2e780e701d223842bc83550492048c41780c08153041420e85cf0832003c056931d033e03741bc80a901be187c02b40c1829a008a056c1050832052ca0a841d0b9e15fc0a6801f0045024e2fd8c9280bf05242354057827a008a00cc5a904161f5c43d87db0f4a1f4c421800b28c23544a2b88b90159001e2e7800f2882024c43f81d50266006406f828f0186001c071401982c6015c18489af00323d5c15f8fb280af008c001850d00be015a04fc5cf0209021e02c8b5913160f0452040438296010c082404d88360132041c105007203a203ec4010006123c0c6407b96ba05ec5c2404da82a18fa021c41b02a100e6010841b02f100b6819923701b225ca010c5cf004100ae4a0808b29ba01348ee402180421482014c3630bba1f1c13e40218036140c28d802914622c3c58c802104ca2b62010c0d10ed2245401080c10c3202dca208aef060e04ac34984c319c60bc4107802b0d76580c075831f0baa192c2fc81fc805302cc28d801b005233140bb8769008604b40788265176651041ca8619016e309c183812b0d26042c016837b06da331c0768c4e805b039c016834b189e031c299402d976640340638bdd2d12313a014d4410036039c20e800f005a00e429c802901a900e60738265075e0eb401c81212a060dec1b6807d0ada01ea01cc0e701ba04940b3402d812a006e04f96fd0072021c01680e70a72034c12d8b150106046c08c801b019603da069c0fd001e034a07ec09f2dfa1492069c0870072027c07385392dfa07c4b79819f02c21d0c290811b026a19ac0c5813704ca08c4b158100813f0994043803901ce14e406f81f1005a06740b9867504421a342f784ed0a5e16042e4403986f20dbc01c83af03e20bac06f8265001e08bc11081fa80730994007837901be0dbc1d7808703e2039c4ad809f022200e406982c108ce090c9f682dd020a10041cd841b0d2d021e040800f187a021a016c0fd005a11e406a401f803e052a09fc0e71ea209247d0401f820a04fc00f8464832f0dec06f4049966a17345b94017802e17f40244125824a0642030c0e700c201c4125912882d30dd406f416185aa49dc06f406381ce018c80e82492409049e063857a80d30a7403441118552256a045c08b221a00148fc407180e2407206ec2d703f6037a059c1971535021e04381a5280e037ca368081018e07ec95881110166522c0b4808a8167037c04081fb018e07c4a038087034a51b49588111006e0374059944102e103760bb80b301be0a646228891024e52d407283af05920ba4870910d04be17f45754087a80e020433a81a2810300bc06f8aab1a1e19d4a03808101e61a3493b4081aa1e00beb1b8041018e07c41bc9529269e1d0c3a38265005e075406e402f97ba0204017847b01a9020607381a10102021c33c80e8818f009c1b78094804f06b40b080270e860cdc06381ad04ca05840138743066e543433a819b15b6067a063c041018d06b6b1b81a7801e067a0d1c68d033f0b1c16d80de83371dcc1b886df01ce1c9404a80c981924a720cbc19701690666358800f2099065e2478024832b067c16a41558da605541c8819505ce0b8c0e0961e832b1b4c1c888bb032a20541709432832b0794076418f873e052a026d21d216201347d0418392a61c920c0d019209a3f8482390331e660afc272417d8db21b6c080417b96fa05ec522402da80e00b40ac80d4805b54e4016934682f3052c0a8d41501a903de07b941c827f054409f417584a2052a0a8c15102e9007e0a8801e80a30544028417782a2330a0b4c151093d058e0a8816282a705440a9415f82a2150a0a6c1510299051e0a88bfc81a70544069414382a22a0a07ec15101f903de0a880f6827f0544b2640e982a203a206fc15101bd03560a880d4825305443b1411582a256ba077c1512b4d028e0a880a281c705443ad40d782a24c5a068c151162d02d60a88ab480930544024401d82a20072057c151177102b606b93e0813302dc05a955e81170c142ae9140810f14749c5814680e301847eb401b803613b2022c0230286000a01dcfd3007601dc0018115010e25a498e80e328ee00dc99f90131142003c80d403b808a01c401d9282808b04544b4803b92b6301401d900f08462aca01dc3c72db50016164803680073d3404c8f79022a011417d8f87161a00140018f83015a3e1401d8f27011651a401184cd02d605dc193934705f600ec793808b01323de408a8967008a3e1c5868f850b423df406883d8811702647bc8115008a3e1c5868f83015a3e1401b843709b605aa01dc0991ef2045402282fb1f0e2c347c2800500063e0c1f0808b006e10dc7be803b1a1651b4115400581323de4002926f1e4d00167a680991ef204547c28f610bb2011405682fb1f0e2c344cb400385f63e1c04c8f79022a3e140578f7d0bae01147c180750df202b47a682c3048e0b1471e8037000a342c43c8f7f000620d446081a708e102be05780370132070a057c045020602647bc80ad26f60ae2022c2fb01323de493780af01323de40228129109203ba094c2a1252e05da077c0991ef204544b381c7015d0346594841902bd02be7c38037015e)) (q (ReplayFast.packedGroup 6 0x1e003800504ca0a84007800104ee004c015824f090a08143ec88810012006402880350522040423f807e806b000402d94710c86166c1c183ab011100ae0098007000a09940078001027224d42e7803528e200ac4c5894f0b3500d6148807f018500ae00980010272001c0028265137229cc4304013800e001413282770026093c004804d0031004e2818007000a0994000800f05b6040c2e7814f002a18ac0af4007a8820a2c147800504ca000400782db02060a841288013000e00d401d80510b8e250431682050fa61f7c0ad802b09c20ea492e80bf05e60d92015c3ab00f62f44015403b96d62d64520828716cd00d6200840d092e1d0499e8262800f099400385cf16d1006602c811300ba2d045ac8b6b148207b470695d4802b2d04043812b1481001600280150002052c33a81a70106020400780e701be02b4008805500be01bca144005854200540008005059e052c33a80e7005e25043ff82090fb620c400c803500c61cc461a8022806b00bc33a807480330014000814b005e1ffc15082cf01ce250410487d9102e1f6c41880152a521d1433a839f0236040c0b7827702760a3c2f5806d0ac2018c398944100320dac3d5873d042e0cf2013c50300d602b200ac00501e6000401a928900fa037c041829b052e039c01d80110b1e16540a5801503c6009c02a840109da25f4299407d800a00d49448001054201f40a5802f01ce1ffc4a082090fb620c407480638b0613b4202954f00c301840314089a3ba22f48ef407d800a00d4000814b005e014c03ac525007201640448c3500f900d60028001001e00d406f80e70076052c040805f89da0afc299403b81be004401f80e7128202b410387db00ae0adc16291f915221efc3058d0f0075015e418879900ea553c209916303b6474201ad441001e0014081800104ee0a843ba828f006a052c017805301ce00640218b370b26091412386e5033214ca021d34f0fa257ba00cc7ff128208243ed883100ea006403184ed2a9e06da00cc0750ffe010cad08173242a40849099201231a118c00c4043928208143ec880b05ba257c021815b023d010e03a82ed019e27140559206806b052c02985608027510408b4011866a30449034005834e000600082cb013e003c94b80130022001401a93ed018a048201ac001059611f4041944122d20ea405980ff02e1001600082cb252e004c0088aab08fa003c04f808301ce001401a80f5061500d606f8b4907062e02015ce4b22a900461658327158e08d2002c1052882000416592970022020c0ac89ba8003003c01580010146039c00280a30056000415080b3006a010c111400581be036c1828005006e134c16480e4808702941b44035816e000c7cf81451e7900ae00080a30056010c0638035007b00e4082403580020eac05282588057001406f8001005600d408280390c7d00d6048814a80570de404a40098802051a000c0e7000204142008009013603041d58437060a022c02b824900be186c7f340098b56100401e8039040e0eacb5287db1062002404680ae8013238c1dd83cc8003039c0028105080200f413b894104121f6c3d98799001200d405b848700ce41a400090668013250401e800504121f6c3cc8105080207dc20d802b207a04c4b6d8e1701920bcc06c882715ea487400487808057041420d8941007a001410487db0f321004015809905e603248074099820a100420d802b0072001401e833b04ee3cac2718f9b1c2e3d9404c834e800b0c1400282ae81933f04a5190288183026c1114035807a250410487db0f66000c7958f3d02ba3e7c01a8145021e009205bd319136d00d601e894104121f4c42187db00063cac7d08f3d1f4605747cf813f028a1ac40b5803502fe1bac0b7839f113e1d846a88f648133250410487d910161f6c3d287d31086000c68b8f2b1f423e8c7b286330c62002ca308d5128ae026437681e52866227c0aa880f06221abc45b40af9f5a0c74474409b8b7e182c1b3409182ca061c591407f84522cfa027c0e702de02440828039009e025400780a901ae0602027c09b00fe013c0a5800f0122035459184791c2e4d1c08e8168813705bc04a407f801e067c0b780e701220414007804f0e9e052c01c807100fe026a038c4ed0b06241c202853301520d44038404f815e0dec06f8105007209940598107003602dc19d800f01ce0e143b980910b8e03e42a381850f7a1f0c0ab87a91162050c02783550102017c02b40af801e039c3b980e3020901ce30f83e9029900a6132801b81ce063c0578ba700522ecc00d809f177a2eec1c2876914a6198c064851515b205b45d0813b0181006e0698bb3031e2e9c01480af01ce2cac2fe801b06c60d7c56c80df0cea049c09d8bbb03522e843348a5301c20c1c8fc401b81a62ecc0c78ba7005201cc05780e70bfa031c812809115b2006c33a9213151e2eea069cbb3031e2e9c0148073015e0cec1b7837106da2b645de80df165602442ac810d0ce606143e394248053294c0148bbd165602bc03980d309222eb2069c00f0042039c3b980d301c705f439240d380e6501c56c8091013e2eec1bd80df01820c340838947035600dc10993ed023900a604f8073165602bc2fe8bbb01a62b640148bb281a71bac5dd8ba516560d3405785fd01ce006c06983792426473c4a383072882) (q (ReplayFast.packedGroup 6 0x41400385cf00c900260039441013e029a000c00700020c340124007800600340748009020a0004059830d000e501c01d40078006008401186ad000d002e00180e90802039c00080270022002c2fb85f903f2083c054853312b600bc4b083ad075e00f405c86470031003600180e9009e002404f8cdf280e2c62005c00f0019002608280090016000c07480210027000405a830d01de008a005c009013e5062004c00301d2041401085fd0166002407380270292002a004c0e70011001e4b18ab88003000c01480a9001e03a40418013013e039c003801b0002005a003c007004d00060598003009e039c00d8001010208dc10d80150252045430c93290fe6220c06b8634802b000c073801b28322c6466f80cb0bfa001c2994013810603a4073800f003600d400a804b002602a4015800918260052009c0030052013c009401b8006065c3b98043070a00fa009c00301ce002400980cb163617f40684013800600dc06385828007041400f8003013e10040ba80130072003c0088023015200340258031178a553c41488330fbe1e6c725806700e600ca009c01f013e041420081750022004c01195a109be567c01983e90c7d004e20d801a800f004c004800b005a0d44003401f813e007a00dc01b0c7d00fe0c180de807b0a840c8403b8542042a01bc251036d000600085788037505400d403580024362019c001220900c60009102805f00047e9402d800244a2015c0012249009e000910c80330004878401580023d5a009c00121b5004600090d4801b0004887400b80023d62004c0012275001e0009140800b011401b4001801e0014000816112aa0372002c0e701521ffc0038003000a0a84000800f128208243e987db0fb21f7c3fd87a5101604140058f5f1ee23cac7d1800905be04fc323841b2a4e3e7c098800d01d61ac40508c1717e60c441ad84b68017041420080a9000e0014150813129b90026003800300023d7c7b885671f31001e073800f001200140008007032a0252003c031000a0a84054894104121f6c4188011002a001c00880a9001600c400282a1128208243ec880b00020062008c0a9002a002400282a10002004c008800f083605844a0810912aa0c6c247960e8023004c00480a9001600141508001001e45ac0b0894125da255406c8010802700240548015001600c400282a10002003c0b0894112aa082403b87d30ff6004c81e8433095e104401340138062001415080a90012002c00a800f128208243e987fb0fbe00040b0895500ee004c0088c29128a56dc2258461080e123491c8399010a48f200ac00900020054007895502c100560058031000a0a8400080a9002a003c4a082090fb61f64418880b003255a400588e6803347748db9167245e48dc16f80aa802b02a40058005054201ac4a0801529ba47748b3804b005900560548001001601ac4a08031000a0a8410487d30fb620c400a87a5007a0062013d1b7246e459c24692288033231c20880d9236e459c04e80fa802b0ee48194013a3ba46dc90e856722cd00468268fef2066402480c8575206d002e0078013001602a401880050542509c3ed8831001200040b08955000e0024000816112aa02a4051800b0062001415094270fb2202c0084013800a0a8405194dd001602a401894270fb2202c0048001001e058400a8251004e092411e801907c2004a013c0010062001415094270fa653740b087d91016210c179801907c20f241128012802b001415094dd0062509c3ec880b02960204008c2f30031002e0548009000a0004035816112aa002c05180110836042401596dd0bfe0dec047959c8023028c0058009000201ac0b0895501520054017860b00210056051800b00120004035816112aa02a401381732079002e004800100d6140c0548103000a0a8405194dd0016099401e802f08361a5400a402f84a200040b089550062001415094270fa61f7c17995c08017001415094dd000201ac0b089550062509c3e987df0296054c1b682f3001600bc20d8078805f3fac814900f0ace401a013c0a90012009c17980108057024c0844011815200c400282a1284e1f6c41887d30ff61dfc0048001063610cc992960d09060042013c0050542537401882f30017001415094270fa61fec2d28001206a401c7fb800b1fd6191c2ec80bd0021004e0009199229246548bd80132301006600090351fd6403c803902f00271ac40a48c168017169481a8ff720621bcc0054011a06a3fac8079007205212341e7902c8013000400780dc800f15f4aa78500800b037c0008005001e49da002c0df000e020c07380a91556003c0024007800200ca002c001023a01a40a0860b009100060548005000e037c073800f0002017ca88819e800b002400380df001e00140008265004e02b400889d10006142423e83828013001c00080530272037c00785cf015a004401f8b990fb6015c15b82c515222fa2003c001001e0a840038105080200e400982db0b9e00bc2e380088027039c03085830a3213b2004c001000a041401c82db01e60a8400980190236002414880cd0201002608280390802039c000805b28e2165400481a12a5e0ea436782408033039c04a8533025e01c2009c001000a0414200803905b60a84147815b0c5a002405d80410326062405880968013039c03080f50445) (ReplayFast.packedGroup 1 0x301d2001c08280210002027c009801c8003000c0748105001a000401080b3000a02040148023000e00240058046801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34883 : (runProg 6 (evenMask 217) (s34883,get4 s34883 0) p34883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h84 h86 h88 h102 h104 h106 h112 h114 h116
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,Z6944,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4834 u48 48) u112 112),Z7692,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1818,Z5587,Z1818,Z1818⟩,⟨Z2773,(R (R Z6248 u83 83) u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),Z3823,Z7101,(R u65 Z227 65)⟩,⟨Z1248,(R Z5002 u76 76),Z1248,Z1248⟩,⟨(R u40 Z2033 40),(R Z5759 u102 102),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2998,Z6494,Z2998,Z2998⟩⟩,⟨⟨Z455,(R Z4118 u76 76),(R (R Z7227 u82 82) u92 92),Z455⟩,⟨Z1398,(R (R Z5144 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2241,(R Z5956 u68 68),Z2241,Z2241⟩,⟨Z3201,Z6672,Z3201,Z3201⟩⟩,⟨⟨Z694,Z4506,(R Z7424 u92 92),Z694⟩,⟨(R Z1547 u86 86),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2511 49),Z6110,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R (R Z6824 u68 68) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,Z6987,(R u65 Z29 65)⟩,⟨Z1038,(R (R Z4900 u48 48) u112 112),Z7746,Z1038⟩,⟨Z1873,(R Z5623 u102 102),Z1873,Z1873⟩,⟨(R u127 Z2840 127),(R Z6303 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z272,Z3861,Z7123,Z272⟩,⟨Z1288,(R (R (R Z5032 u48 48) u76 76) u112 112),Z1288,Z1288⟩,⟨Z2107,(R (R Z5801 u102 102) u106 106),Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z6535,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4258 u86 86),(R Z7249 u82 82),(R (R Z508 u76 76) u106 106)⟩,⟨Z1467,(R Z5313 u86 86),Z1467,Z1467⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5995 u68 68),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3223,(R Z6713 u68 68),Z3223,Z3223⟩⟩,⟨⟨Z715,(R Z4610 u102 102),Z7481,Z715⟩,⟨Z1625,(R (R Z5439 u48 48) u112 112),Z1625,Z1625⟩,⟨(R u49 Z2546 49),Z6139,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R Z6846 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,Z7022,(R u65 Z66 65)⟩,⟨Z1085,(R (R Z4942 u76 76) u86 86),Z7792,Z1085⟩,⟨(R u40 Z1926 40),Z5662,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6404 u92 92),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3885,Z7161,(R u79 Z328 79)⟩,⟨Z1304,(R Z5075 u86 86),Z1304,Z1304⟩,⟨Z2142,(R (R (R Z5843 u48 48) u106 106) u112 112),Z2142,Z2142⟩,⟨Z3100,Z6564,Z3100,Z3100⟩⟩,⟨⟨Z579,(R Z4302 u86 86),(R Z7292 u82 82),Z579⟩,⟨Z1503,(R Z5342 u86 86),Z1503,Z1503⟩,⟨Z2344,Z6030,Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R Z6743 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4696 u48 48) u112 112),Z7626,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5510,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2679 116),Z6168,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3454,Z6891,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3726,(R Z7052 u82 82),(R Z162 u20 20)⟩,⟨Z1171,(R (R (R Z4975 u48 48) u76 76) u112 112),Z7845,Z1171⟩,⟨Z1942,Z5715,Z1942,Z1942⟩,⟨Z2961,(R Z6454 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4026,(R (R Z7190 u82 82) u92 92),(R (R Z401 u68 68) u104 104)⟩,⟨Z1344,Z5105,Z1344,Z1344⟩,⟨Z2191,Z5872,Z2191,Z2191⟩,⟨(R u127 Z3162 127),Z6615,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4434 u102 102),(R Z7351 u83 83),(R u79 Z647 79)⟩,⟨Z1519,(R Z5370 u86 86),Z1519,Z1519⟩,⟨Z2384,Z6078,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R (R Z6781 u68 68) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z758,(R (R Z4742 u76 76) u102 102),(R Z7655 u92 92),Z758⟩,⟨Z1786,Z5541,Z1786,Z1786⟩,⟨(R u113 Z2727 113),(R Z6204 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,(R Z6915 u82 82),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3582,Z6969,(R u1 Z9 1)⟩,⟨(R Z888 u20 20),Z4857,Z7700,(R Z888 u20 20)⟩,⟨(R u40 Z1823 40),Z5596,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2781,(R Z6258 u83 83),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R Z7108 u92 92),(R u65 Z238 65)⟩,⟨Z1260,(R (R (R Z5008 u48 48) u76 76) u112 112),Z1260,Z1260⟩,⟨(R u40 Z2040 40),Z5774,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3015 u106 106) u114 114),Z6510,(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩⟩,⟨⟨Z472,Z4142,(R (R Z7233 u82 82) u92 92),Z472⟩,⟨Z1406,(R (R Z5153 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2246,(R (R Z5964 u68 68) u82 82),Z2246,Z2246⟩,⟨Z3209,Z6683,Z3209,Z3209⟩⟩,⟨⟨Z702,(R (R Z4538 u48 48) u112 112),Z7434,Z702⟩,⟨(R Z1551 u86 86),(R (R (R Z5404 u48 48) u86 86) u112 112),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2518 49),(R Z6122 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z6829 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z6992,(R u65 Z34 65)⟩,⟨Z1064,(R Z4908 u76 76),Z7757,Z1064⟩,⟨Z1896,(R Z5636 u106 106),Z1896,Z1896⟩,⟨(R u127 Z2850 127),Z6311,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3866,Z7129,(R Z294 u86 86)⟩,⟨Z1292,(R (R Z5040 u76 76) u106 106),Z1292,Z1292⟩,⟨Z2122,(R (R (R Z5812 u48 48) u102 102) u112 112),Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z6540,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4263 u86 86),(R Z7255 u82 82),Z512⟩,⟨Z1479,(R (R Z5320 u86 86) u106 106),Z1479,Z1479⟩,⟨Z2300,(R Z6007 u68 68),Z2300,Z2300⟩,⟨Z3227,(R Z6720 u68 68),Z3227,Z3227⟩⟩,⟨⟨Z719,(R (R Z4636 u48 48) u112 112),(R Z7567 u92 92),Z719⟩,⟨(R Z1630 u24 24),Z5462,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),Z6148,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R Z6869 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z7030,Z88⟩,⟨Z1095,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z7808,Z1095⟩,⟨Z1930,(R Z5679 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2927 49),Z6411,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3959 u48 48) u112 112),Z7166,(R u79 Z340 79)⟩,⟨Z1308,(R (R Z5079 u86 86) u102 102),Z1308,Z1308⟩,⟨Z2146,(R Z5851 u106 106),Z2146,Z2146⟩,⟨(R u116 Z3111 116),Z6579,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z585,(R Z4344 u106 106),(R Z7297 u83 83),Z585⟩,⟨Z1507,(R Z5350 u86 86),Z1507,Z1507⟩,⟨Z2353,(R Z6038 u83 83),Z2353,Z2353⟩,⟨(R u127 Z3251 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4710 u48 48) u112 112),(R Z7635 u92 92),(R u79 Z745 79)⟩,⟨Z1723,Z5519,Z1723,Z1723⟩,⟨(R u116 Z2690 116),(R Z6176 u82 82),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3460,Z6899,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3741,(R Z7063 u83 83),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4980 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z1978 40),(R Z5724 u102 102),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2977,(R Z6470 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z420 1),Z4038,(R Z7197 u82 82),(R u1 Z420 1)⟩,⟨Z1355,Z5115,Z1355,Z1355⟩,⟨Z2218,(R Z5891 u83 83),Z2218,Z2218⟩,⟨(R u127 Z3166 127),Z6627,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4456 u48 48) u112 112),(R Z7361 u83 83),(R u79 Z658 79)⟩,⟨Z1525,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1525,Z1525⟩,⟨(R (R Z2398 u102 102) u112 112),Z6083,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3269 63),(R Z6787 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4749 u76 76),(R Z7673 u92 92),(R u15 Z763 15)⟩,⟨Z1796,Z5550,Z1796,Z1796⟩,⟨(R u113 Z2738 113),(R Z6216 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3519,(R Z6921 u83 83),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R Z6974 u92 92),(R u65 Z19 65)⟩,⟨Z936,(R (R Z4879 u48 48) u112 112),Z7722,Z936⟩,⟨(R u40 Z1831 40),Z5600,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),(R Z6278 u83 83),(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩⟩,⟨⟨Z261,Z3845,(R Z7113 u92 92),Z261⟩,⟨Z1268,(R (R Z5012 u76 76) u102 102),Z1268,Z1268⟩,⟨(R u40 Z2049 40),(R (R Z5784 u48 48) u112 112),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3024 63),Z6519,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z482,(R Z4164 u106 106),(R Z7238 u82 82),Z482⟩,⟨(R Z1416 u20 20),(R Z5175 u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2256,(R (R Z5982 u68 68) u92 92),Z2256,Z2256⟩,⟨Z3214,Z6688,Z3214,Z3214⟩⟩,⟨⟨Z707,Z4550,Z7442,Z707⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z6127,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R Z6834 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z6997,(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z4917 u48 48) u76 76) u112 112),Z7762,(R Z1071 u86 86)⟩,⟨Z1913,(R (R Z5647 u48 48) u112 112),Z1913,Z1913⟩,⟨(R u40 Z2862 40),Z6330,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3875,Z7135,(R (R Z298 u86 86) u102 102)⟩,⟨Z1296,(R Z5046 u76 76),Z1296,Z1296⟩,⟨(R Z2133 u106 106),(R (R (R Z5819 u48 48) u106 106) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,Z6550,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4278 u86 86) u102 102),(R Z7270 u82 82),(R u79 Z551 79)⟩,⟨Z1494,(R Z5329 u86 86),Z1494,Z1494⟩,⟨Z2326,(R Z6014 u68 68),Z2326,Z2326⟩,⟨(R u63 Z3233 63),(R Z6727 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z723,(R (R (R Z4658 u48 48) u106 106) u112 112),(R Z7577 u92 92),Z723⟩,⟨(R u88 Z1652 88),(R Z5489 u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2609 49),Z6154,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3417,(R Z6876 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3703,(R Z7040 u82 82),(R u1 Z102 1)⟩,⟨Z1129,(R Z4955 u76 76),Z7814,Z1129⟩,⟨Z1934,(R Z5692 u106 106),Z1934,Z1934⟩,⟨(R u113 Z2943 113),Z6430,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3994,(R (R Z7173 u82 82) u83 83),(R u79 Z346 79)⟩,⟨Z1333,(R Z5087 u86 86),Z1333,Z1333⟩,⟨Z2150,(R (R Z5858 u48 48) u112 112),Z2150,Z2150⟩,⟨(R u63 Z3127 63),Z6587,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z590,Z4379,(R Z7331 u83 83),Z590⟩,⟨Z1511,(R (R Z5356 u86 86) u106 106),Z1511,Z1511⟩,⟨Z2357,(R Z6054 u92 92),Z2357,Z2357⟩,⟨(R u127 Z3255 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4718 u48 48) u112 112),(R Z7642 u92 92),(R u79 Z749 79)⟩,⟨Z1735,(R (R Z5528 u48 48) u112 112),Z1735,Z1735⟩,⟨(R u116 (R Z2694 u114 114) 116),(R (R Z6188 u82 82) u92 92),(R u116 (R Z2694 u114 114) 116),(R u116 (R Z2694 u114 114) 116)⟩,⟨Z3467,(R Z6904 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3763,Z7071,(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4984 u76 76) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2019,(R Z5736 u106 106),Z2019,Z2019⟩,⟨Z2983,(R Z6478 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4058 u76 76) u86 86),(R (R Z7215 u82 82) u92 92),(R u65 Z437 65)⟩,⟨Z1366,Z5125,Z1366,Z1366⟩,⟨Z2225,Z5911,Z2225,Z2225⟩,⟨Z3190,Z6658,Z3190,Z3190⟩⟩,⟨⟨Z678,Z4470,(R Z7391 u83 83),Z678⟩,⟨Z1530,(R (R Z5384 u86 86) u102 102),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6094,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6808 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4791 u86 86),(R Z7680 u92 92),(R u79 Z787 79)⟩,⟨Z1800,(R Z5559 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2745 113),(R Z6228 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3531,Z6933,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z6980 u92 92),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R (R Z4890 u48 48) u112 112),Z7732,(R Z941 u20 20)⟩,⟨(R u116 Z1847 116),Z5606,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u63 Z2815 63),(R Z6291 u83 83),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z268,Z3854,Z7118,Z268⟩,⟨Z1283,(R Z5019 u76 76),Z1283,Z1283⟩,⟨Z2084,(R (R Z5797 u102 102) u106 106),Z2084,Z2084⟩,⟨(R u127 Z3045 127),Z6530,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z491,Z4178,(R Z7243 u82 82),Z491⟩,⟨Z1452,(R (R Z5188 u48 48) u112 112),Z1452,Z1452⟩,⟨(R Z2264 u48 48),(R Z5990 u68 68),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3218,Z6698,Z3218,Z3218⟩⟩,⟨⟨Z711,(R (R Z4576 u48 48) u112 112),Z7452,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5424 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),Z6132,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z6839 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,Z7011,(R u1 Z42 1)⟩,⟨Z1081,(R (R Z4938 u76 76) u86 86),Z7774,Z1081⟩,⟨(R Z1920 u102 102),(R Z5654 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6344,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,Z7150,(R u15 Z309 15)⟩,⟨Z1300,(R (R (R Z5053 u48 48) u76 76) u112 112),Z1300,Z1300⟩,⟨Z2138,(R (R Z5833 u48 48) u112 112),Z2138,Z2138⟩,⟨(R Z3095 u52 52),Z6555,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4290 u86 86),(R Z7283 u82 82),(R Z562 u76 76)⟩,⟨Z1499,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1499,Z1499⟩,⟨Z2330,(R Z6023 u68 68),Z2330,Z2330⟩,⟨(R u63 Z3239 63),(R (R Z6736 u68 68) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4672 u106 106),Z7596,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5503 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6163,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3434,(R Z6884 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3719,(R Z7047 u82 82),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1154 u24 24),(R Z4967 u76 76),Z7836,(R Z1154 u24 24)⟩,⟨(R u40 Z1938 40),(R (R Z5703 u48 48) u112 112),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2953 113),Z6442,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4008,(R (R Z7183 u82 82) u83 83),(R u40 Z366 40)⟩,⟨(R Z1339 u82 82),(R (R Z5098 u48 48) u112 112),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2154,(R (R Z5865 u48 48) u112 112),Z2154,Z2154⟩,⟨(R u127 Z3151 127),Z6608,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4410,(R (R Z7339 u83 83) u92 92),(R u15 Z630 15)⟩,⟨Z1515,(R Z5363 u86 86),Z1515,Z1515⟩,⟨Z2367,Z6063,Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4730,(R Z7647 u92 92),(R u79 Z753 79)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5535 u106 106),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u49 Z2707 49),(R Z6195 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3493,(R Z6908 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3810,Z7081,(R u1 Z213 1)⟩,⟨Z1236,(R Z4991 u76 76),Z1236,Z1236⟩,⟨(R Z2027 u104 104),(R (R Z5748 u48 48) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2989,(R Z6488 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4094 u76 76) u106 106),(R Z7222 u82 82),(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),Z5138,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2236,Z5939,Z2236,Z2236⟩,⟨Z3197,Z6667,Z3197,Z3197⟩⟩,⟨⟨Z690,(R Z4488 u106 106),Z7412,Z690⟩,⟨Z1538,(R (R Z5389 u86 86) u102 102),Z1538,Z1538⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6099,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4819 u106 106),(R Z7687 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1813,(R (R Z5573 u48 48) u112 112),Z1813,Z1813⟩,⟨Z2766,(R Z6234 u83 83),Z2766,Z2766⟩,⟨Z3542,Z6937,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z6945,(R u1 Z4 1)⟩,⟨(R Z885 u20 20),Z4836,Z7693,(R Z885 u20 20)⟩,⟨(R u40 Z1819 40),(R Z5589 u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2775,(R Z6250 u83 83),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z232 65),Z3826,Z7102,(R u65 Z232 65)⟩,⟨Z1256,(R (R Z5003 u76 76) u102 102),Z1256,Z1256⟩,⟨(R u40 Z2034 40),(R (R Z5764 u48 48) u112 112),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3004,Z6495,Z3004,Z3004⟩⟩,⟨⟨Z459,(R Z4126 u86 86),(R (R Z7228 u82 82) u92 92),Z459⟩,⟨Z1400,Z5146,Z1400,Z1400⟩,⟨Z2242,(R Z5958 u68 68),Z2242,Z2242⟩,⟨Z3202,Z6674,Z3202,Z3202⟩⟩,⟨⟨Z695,Z4510,(R Z7429 u92 92),Z695⟩,⟨(R Z1548 u86 86),(R (R Z5400 u86 86) u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2512 49),Z6118,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3320,(R (R Z6825 u68 68) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,Z6988,(R u65 Z30 65)⟩,⟨Z1044,Z4901,Z7747,Z1044⟩,⟨Z1892,(R (R Z5628 u48 48) u112 112),Z1892,Z1892⟩,⟨(R u127 Z2846 127),(R Z6304 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z273,Z3862,Z7124,Z273⟩,⟨Z1289,(R Z5034 u76 76),Z1289,Z1289⟩,⟨Z2108,(R (R (R Z5803 u48 48) u102 102) u112 112),Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z6536,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4259 u86 86),(R Z7251 u82 82),(R (R Z509 u76 76) u106 106)⟩,⟨Z1470,(R Z5314 u86 86),Z1470,Z1470⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5996 u68 68),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3224,(R (R Z6714 u68 68) u82 82),Z3224,Z3224⟩⟩,⟨⟨Z716,(R Z4620 u102 102),Z7484,Z716⟩,⟨(R Z1627 u24 24),Z5441,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z6140,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3376,(R Z6847 u68 68),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,Z7026,(R u65 Z68 65)⟩,⟨Z1086,(R (R (R Z4943 u76 76) u86 86) u102 102),Z7793,Z1086⟩,⟨(R u40 Z1927 40),(R (R Z5668 u48 48) u112 112),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2912,Z6406,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),Z3886,Z7162,(R u79 Z331 79)⟩,⟨Z1305,(R Z5076 u86 86),Z1305,Z1305⟩,⟨Z2143,(R (R (R Z5847 u48 48) u106 106) u112 112),Z2143,Z2143⟩,⟨(R u116 Z3105 116),Z6566,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z580,(R Z4306 u86 86),(R Z7294 u83 83),Z580⟩,⟨Z1504,(R (R Z5345 u86 86) u106 106),Z1504,Z1504⟩,⟨Z2345,Z6031,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z6744 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4698,Z7629,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5511,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R (R Z6170 u82 82) u83 83),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3455,Z6893,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z163,Z3733,(R (R Z7056 u83 83) u92 92),Z163⟩,⟨(R Z1181 u83 83),(R Z4976 u76 76),Z7848,(R Z1181 u83 83)⟩,⟨Z1943,Z5716,Z1943,Z1943⟩,⟨Z2965,(R Z6456 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z406,Z4030,(R Z7191 u82 82),Z406⟩,⟨Z1345,(R (R Z5111 u48 48) u112 112),Z1345,Z1345⟩,⟨Z2212,(R Z5875 u68 68),Z2212,Z2212⟩,⟨(R u127 Z3163 127),Z6616,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4444 u106 106),(R Z7352 u83 83),(R u79 Z648 79)⟩,⟨Z1520,(R Z5371 u86 86),Z1520,Z1520⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6079,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R Z6782 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4743 u76 76),(R Z7662 u92 92),(R u15 Z759 15)⟩,⟨Z1787,(R Z5542 u102 102),Z1787,Z1787⟩,⟨(R u113 Z2731 113),(R Z6210 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3505,(R Z6916 u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3585,Z6970,(R u1 Z11 1)⟩,⟨Z889,(R (R Z4864 u48 48) u112 112),Z7708,Z889⟩,⟨(R u40 Z1825 40),Z5597,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z6262 u83 83),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R Z7109 u92 92),(R u65 Z239 65)⟩,⟨Z1262,(R Z5009 u76 76),Z1262,Z1262⟩,⟨(R u40 Z2042 40),(R (R Z5775 u48 48) u112 112),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z3016 u106 106) u114 114),Z6512,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨Z475,Z4146,(R (R Z7234 u82 82) u92 92),Z475⟩,⟨Z1407,(R (R (R Z5161 u48 48) u102 102) u112 112),Z1407,Z1407⟩,⟨Z2250,(R (R Z5966 u68 68) u83 83),Z2250,Z2250⟩,⟨Z3210,Z6684,Z3210,Z3210⟩⟩,⟨⟨Z704,(R (R Z4540 u48 48) u112 112),Z7438,Z704⟩,⟨(R Z1552 u86 86),(R (R (R Z5408 u48 48) u86 86) u112 112),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2524 49),(R Z6123 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z6830 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z6993,Z35⟩,⟨Z1065,(R Z4910 u76 76),Z7758,Z1065⟩,⟨Z1897,(R Z5637 u106 106),Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z6320,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3868,Z7131,(R Z295 u102 102)⟩,⟨Z1293,(R (R Z5041 u76 76) u106 106),Z1293,Z1293⟩,⟨Z2125,(R (R (R Z5813 u48 48) u102 102) u112 112),Z2125,Z2125⟩,⟨Z3068,Z6546,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),(R Z4266 u86 86),(R Z7256 u82 82),(R u15 Z518 15)⟩,⟨Z1480,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1480,Z1480⟩,⟨Z2312,(R Z6010 u68 68),Z2312,Z2312⟩,⟨Z3228,(R Z6721 u68 68),Z3228,Z3228⟩⟩,⟨⟨Z720,Z4648,(R Z7568 u92 92),Z720⟩,⟨(R Z1631 u24 24),Z5465,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),Z6150,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R Z6870 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,Z7032,(R u1 Z91 1)⟩,⟨Z1096,(R (R Z4950 u76 76) u86 86),Z7810,Z1096⟩,⟨Z1931,(R (R Z5683 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u49 Z2930 49),Z6418,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3974 u76 76),Z7168,(R u79 Z341 79)⟩,⟨Z1320,(R (R Z5081 u86 86) u106 106),Z1320,Z1320⟩,⟨Z2147,(R (R Z5853 u48 48) u112 112),Z2147,Z2147⟩,⟨(R u116 Z3114 116),Z6582,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z586,(R (R Z4354 u48 48) u112 112),(R Z7298 u83 83),Z586⟩,⟨Z1508,(R Z5352 u86 86),Z1508,Z1508⟩,⟨Z2354,Z6043,Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4712 u48 48) u112 112),(R Z7637 u92 92),(R u79 Z746 79)⟩,⟨Z1729,Z5521,Z1729,Z1729⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z6182 u82 82),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3462,Z6900,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3745,(R Z7067 u83 83),(R Z167 u20 20)⟩,⟨(R u88 Z1218 88),(R Z4981 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z1981 40),(R (R Z5728 u48 48) u112 112),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2978,(R Z6472 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z423 1),Z4042,(R Z7198 u82 82),(R u1 Z423 1)⟩,⟨Z1356,Z5116,Z1356,Z1356⟩,⟨Z2219,Z5895,Z2219,Z2219⟩,⟨Z3177,Z6654,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4458,(R Z7368 u83 83),(R u79 Z659 79)⟩,⟨Z1526,(R Z5380 u86 86),Z1526,Z1526⟩,⟨(R (R Z2399 u102 102) u106 106),Z6084,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),(R Z6788 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4764 u48 48) u112 112),(R Z7674 u92 92),(R u15 Z764 15)⟩,⟨Z1797,(R (R Z5552 u102 102) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2739 113),(R Z6218 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,(R Z6922 u83 83),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z6976 u92 92),(R u65 Z20 65)⟩,⟨Z937,Z4881,Z7725,Z937⟩,⟨Z1833,(R Z5601 u106 106),Z1833,Z1833⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),(R Z6280 u83 83),(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩⟩,⟨⟨Z262,Z3847,(R Z7114 u92 92),Z262⟩,⟨Z1274,(R (R Z5014 u76 76) u106 106),Z1274,Z1274⟩,⟨(R (R u40 Z2051 40) u48 48),(R (R Z5785 u48 48) u112 112),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u63 Z3025 63),Z6520,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z483,(R (R Z4174 u48 48) u112 112),(R Z7239 u82 82),Z483⟩,⟨(R Z1418 u20 20),(R (R Z5179 u48 48) u112 112),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2257,(R (R Z5984 u68 68) u92 92),Z2257,Z2257⟩,⟨Z3215,Z6694,Z3215,Z3215⟩⟩,⟨⟨Z708,(R Z4554 u102 102),Z7443,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5415 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z6128,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z6835 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z6999,(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R Z4918 u76 76),Z7764,(R Z1072 u86 86)⟩,⟨Z1917,(R (R Z5648 u48 48) u112 112),Z1917,Z1917⟩,⟨(R u40 Z2873 40),Z6331,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3876,Z7136,(R (R Z299 u86 86) u102 102)⟩,⟨Z1297,(R (R (R Z5047 u48 48) u76 76) u112 112),Z1297,Z1297⟩,⟨(R Z2134 u106 106),(R (R Z5824 u48 48) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3092 u52 52),Z6551,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4279 u86 86) u102 102),(R Z7278 u82 82),(R u79 Z555 79)⟩,⟨Z1495,(R Z5330 u86 86),Z1495,Z1495⟩,⟨Z2327,(R Z6015 u68 68),Z2327,Z2327⟩,⟨(R u63 Z3234 63),(R Z6729 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4660 u48 48) u106 106) u112 112),Z7583,(R u15 Z726 15)⟩,⟨(R Z1655 u92 92),(R (R (R Z5490 u48 48) u106 106) u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2610 49),Z6155,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R Z6877 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,(R (R Z7041 u82 82) u92 92),(R u1 Z104 1)⟩,⟨Z1141,(R (R (R Z4962 u48 48) u76 76) u112 112),Z7817,Z1141⟩,⟨(R u40 Z1935 40),(R (R Z5694 u48 48) u112 112),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2946 113),Z6431,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z3998,(R (R Z7175 u82 82) u83 83),Z349⟩,⟨(R (R Z1335 u82 82) u92 92),Z5088,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2151,(R (R Z5859 u48 48) u112 112),Z2151,Z2151⟩,⟨(R u63 Z3128 63),Z6588,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,(R Z4386 u102 102),(R (R Z7332 u83 83) u92 92),Z618⟩,⟨Z1512,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1512,Z1512⟩,⟨Z2358,(R Z6056 u92 92),Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4720 u48 48) u112 112),(R Z7643 u92 92),(R u79 Z750 79)⟩,⟨Z1736,Z5531,Z1736,Z1736⟩,⟨Z2700,(R Z6190 u82 82),Z2700,Z2700⟩,⟨Z3488,(R (R Z6905 u82 82) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3765,Z7077,(R u1 Z200 1)⟩,⟨(R u88 Z1228 88),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2022,(R (R Z5739 u48 48) u112 112),Z2022,Z2022⟩,⟨Z2984,(R Z6480 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),(R Z4070 u76 76),(R Z7216 u82 82),(R u65 Z440 65)⟩,⟨Z1383,(R Z5129 u102 102),Z1383,Z1383⟩,⟨Z2229,Z5915,Z2229,Z2229⟩,⟨Z3194,Z6659,Z3194,Z3194⟩⟩,⟨⟨Z685,Z4474,(R Z7394 u83 83),Z685⟩,⟨Z1532,(R (R Z5385 u86 86) u102 102),Z1532,Z1532⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6095,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R Z6816 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z7681 u92 92),(R u79 Z792 79)⟩,⟨Z1808,(R (R Z5562 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2750,(R Z6230 u82 82),Z2750,Z2750⟩,⟨Z3536,(R Z6934 u92 92),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R Z6981 u92 92),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z4894 u48 48) u112 112),Z7736,Z1023⟩,⟨(R u116 Z1852 116),(R (R Z5613 u48 48) u112 112),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u63 Z2826 63),Z6298,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z269,Z3858,Z7119,Z269⟩,⟨Z1285,(R (R (R (R Z5025 u48 48) u76 76) u102 102) u112 112),Z1285,Z1285⟩,⟨Z2096,(R (R (R (R Z5798 u48 48) u102 102) u106 106) u112 112),Z2096,Z2096⟩,⟨(R u127 Z3049 127),Z6531,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z502,Z4182,(R Z7244 u82 82),Z502⟩,⟨Z1464,(R (R Z5189 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2276,(R Z5991 u68 68),Z2276,Z2276⟩,⟨Z3220,Z6699,Z3220,Z3220⟩⟩,⟨⟨Z712,(R (R Z4596 u102 102) u106 106),Z7459,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5427 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6134,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z6840 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z7012,(R u1 Z43 1)⟩,⟨Z1082,(R (R Z4939 u76 76) u86 86),Z7782,Z1082⟩,⟨(R Z1922 u102 102),(R Z5656 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2896 116),Z6346,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u15 Z314 15),Z3882,Z7151,(R u15 Z314 15)⟩,⟨Z1301,(R Z5054 u76 76),Z1301,Z1301⟩,⟨Z2139,(R (R Z5834 u48 48) u112 112),Z2139,Z2139⟩,⟨(R Z3096 u52 52),Z6556,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z567,(R Z4294 u86 86),(R Z7285 u82 82),Z567⟩,⟨Z1500,(R Z5339 u86 86),Z1500,Z1500⟩,⟨Z2338,(R Z6024 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3241 63),(R Z6737 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4678 u48 48) u112 112),Z7603,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5504 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6164,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,Z6886,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z150,Z3722,(R Z7048 u82 82),Z150⟩,⟨(R u88 Z1158 88),(R Z4968 u76 76),Z7839,(R u88 Z1158 88)⟩,⟨(R u40 Z1939 40),Z5707,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2955 113),Z6446,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4010,(R (R Z7186 u82 82) u83 83),(R Z374 u24 24)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5102,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2155,(R (R Z5869 u48 48) u112 112),Z2155,Z2155⟩,⟨(R u127 Z3152 127),Z6610,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4418,(R (R Z7341 u83 83) u92 92),(R u15 Z634 15)⟩,⟨Z1516,(R (R Z5364 u86 86) u102 102),Z1516,Z1516⟩,⟨Z2368,Z6064,Z2368,Z2368⟩,⟨(R u127 Z3260 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4738 u76 76),(R Z7648 u92 92),(R u79 Z754 79)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5538 u48 48) u112 112),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u49 Z2713 49),(R Z6196 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3495,(R Z6909 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3813,(R Z7095 u92 92),(R u65 Z221 65)⟩,⟨Z1241,(R (R Z4995 u76 76) u106 106),Z1241,Z1241⟩,⟨(R Z2028 u104 104),(R (R Z5749 u48 48) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2990,(R Z6490 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4106 u48 48) u76 76) u112 112),(R Z7223 u82 82),(R u65 Z449 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5139 u102 102),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2237,Z5947,Z2237,Z2237⟩,⟨Z3198,Z6668,Z3198,Z3198⟩⟩,⟨⟨Z691,(R (R Z4498 u48 48) u112 112),Z7413,Z691⟩,⟨Z1539,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1539,Z1539⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3316 u112 112),(R (R Z6820 u68 68) u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4822 u48 48) u112 112),Z7688,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1814,(R (R Z5577 u48 48) u112 112),Z1814,Z1814⟩,⟨Z2767,(R Z6235 u83 83),Z2767,Z2767⟩,⟨Z3553,Z6938,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z6959 u92 92),(R u1 Z5 1)⟩,⟨(R Z886 u20 20),Z4851,Z7695,(R Z886 u20 20)⟩,⟨Z1820,(R Z5591 u106 106),Z1820,Z1820⟩,⟨Z2776,(R Z6254 u83 83),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z233 65),Z3827,Z7106,(R u65 Z233 65)⟩,⟨Z1257,(R Z5004 u76 76),Z1257,Z1257⟩,⟨(R u40 Z2036 40),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z3012 u106 106) u114 114),Z6502,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨Z462,Z4134,(R (R Z7229 u82 82) u92 92),Z462⟩,⟨Z1401,Z5147,Z1401,Z1401⟩,⟨Z2244,(R Z5959 u68 68),Z2244,Z2244⟩,⟨Z3203,Z6675,Z3203,Z3203⟩⟩,⟨⟨Z696,Z4524,(R Z7432 u92 92),Z696⟩,⟨Z1549,(R (R Z5401 u86 86) u106 106),Z1549,Z1549⟩,⟨(R u49 Z2514 49),Z6120,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,(R (R Z6827 u68 68) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z6990,(R u65 Z31 65)⟩,⟨Z1046,(R (R Z4905 u76 76) u86 86),Z7754,Z1046⟩,⟨Z1893,Z5630,Z1893,Z1893⟩,⟨(R u127 Z2847 127),Z6306,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z275,Z3863,Z7126,Z275⟩,⟨Z1290,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z1290,Z1290⟩,⟨Z2109,(R (R (R Z5807 u48 48) u102 102) u112 112),Z2109,Z2109⟩,⟨(R u127 Z3061 127),Z6538,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4260 u86 86),(R Z7252 u82 82),(R Z510 u106 106)⟩,⟨Z1471,(R Z5316 u86 86),Z1471,Z1471⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6000 u68 68),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3225,(R Z6716 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z717,(R Z4624 u106 106),Z7485,Z717⟩,⟨(R Z1628 u24 24),(R (R Z5450 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2548 49),Z6146,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R Z6851 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,Z7027,(R u65 Z70 65)⟩,⟨Z1093,(R (R (R Z4945 u76 76) u86 86) u106 106),Z7796,Z1093⟩,⟨(R u40 Z1928 40),Z5671,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2920 49),Z6408,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3895,Z7163,(R u79 Z334 79)⟩,⟨Z1306,(R Z5077 u86 86),Z1306,Z1306⟩,⟨Z2144,(R (R (R Z5848 u48 48) u106 106) u112 112),Z2144,Z2144⟩,⟨(R u116 Z3108 116),Z6567,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z581,(R Z4308 u86 86),(R (R Z7295 u83 83) u92 92),Z581⟩,⟨Z1505,(R Z5346 u86 86),Z1505,Z1505⟩,⟨Z2347,(R Z6034 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z6746 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4706,Z7632,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5514 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R (R Z6172 u82 82) u83 83),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3456,Z6895,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3735,(R Z7057 u83 83),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4977 u76 76),Z7851,(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1944,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1944,Z1944⟩,⟨Z2968,(R Z6460 u92 92),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4034 u48 48) u112 112),(R Z7192 u82 82),(R u1 Z414 1)⟩,⟨Z1349,Z5112,Z1349,Z1349⟩,⟨Z2214,Z5879,Z2214,Z2214⟩,⟨(R u127 Z3164 127),Z6622,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4446,(R Z7357 u83 83),(R u79 Z656 79)⟩,⟨Z1521,(R Z5372 u86 86),Z1521,Z1521⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6080,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z6783 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4744 u76 76) u106 106),(R Z7663 u92 92),(R u15 Z760 15)⟩,⟨Z1788,(R Z5544 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2732 113),(R Z6212 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3506,(R Z6917 u83 83),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z6971 u92 92),(R u1 Z12 1)⟩,⟨Z934,(R (R (R Z4872 u48 48) u102 102) u112 112),Z7710,Z934⟩,⟨Z1827,Z5598,Z1827,Z1827⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z6270 u83 83),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩⟩,⟨⟨Z244,Z3832,(R Z7110 u92 92),Z244⟩,⟨Z1264,(R Z5010 u76 76),Z1264,Z1264⟩,⟨(R u40 Z2043 40),(R (R Z5779 u48 48) u112 112),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R (R Z3017 u106 106) u114 114),Z6514,(R (R Z3017 u106 106) u114 114),(R (R Z3017 u106 106) u114 114)⟩⟩,⟨⟨Z478,Z4150,(R (R Z7236 u82 82) u92 92),Z478⟩,⟨Z1410,(R (R Z5168 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2251,(R Z5970 u68 68),Z2251,Z2251⟩,⟨Z3211,Z6686,Z3211,Z3211⟩⟩,⟨⟨Z705,Z4544,Z7439,Z705⟩,⟨Z1553,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2530 113),(R Z6124 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,(R Z6831 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z6995,(R u1 Z36 1)⟩,⟨Z1069,(R Z4911 u76 76),Z7759,Z1069⟩,⟨Z1911,(R (R Z5639 u48 48) u112 112),Z1911,Z1911⟩,⟨Z2855,Z6326,Z2855,Z2855⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3873,Z7132,(R (R Z296 u86 86) u102 102)⟩,⟨Z1294,(R (R (R Z5043 u48 48) u76 76) u112 112),Z1294,Z1294⟩,⟨(R Z2130 u106 106),(R Z5814 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,Z6547,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),(R Z4270 u86 86),(R Z7263 u82 82),(R u15 Z519 15)⟩,⟨Z1481,(R Z5327 u86 86),Z1481,Z1481⟩,⟨Z2318,(R Z6011 u68 68),Z2318,Z2318⟩,⟨Z3229,(R Z6723 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z721,(R Z4652 u106 106),(R Z7573 u92 92),Z721⟩,⟨(R u88 Z1646 88),(R (R Z5469 u48 48) u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2594,Z6151,Z2594,Z2594⟩,⟨Z3412,(R Z6873 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,Z7036,(R u1 Z92 1)⟩,⟨(R Z1098 u24 24),(R Z4952 u76 76),Z7811,(R Z1098 u24 24)⟩,⟨Z1932,(R Z5688 u106 106),Z1932,Z1932⟩,⟨(R u49 Z2932 49),Z6420,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3978,Z7169,(R u79 Z343 79)⟩,⟨Z1321,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1321,Z1321⟩,⟨Z2148,Z5854,Z2148,Z2148⟩,⟨(R Z3120 u92 92),Z6583,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z587,(R (R Z4356 u48 48) u112 112),(R Z7305 u83 83),Z587⟩,⟨Z1509,(R Z5353 u86 86),Z1509,Z1509⟩,⟨Z2355,Z6044,Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4714 u48 48) u112 112),(R Z7638 u92 92),(R u79 Z747 79)⟩,⟨Z1730,Z5522,Z1730,Z1730⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z6184 u82 82),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3463,(R (R Z6901 u82 82) u83 83),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z194,Z3746,Z7069,Z194⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4982 u76 76) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2015,Z5730,Z2015,Z2015⟩,⟨Z2979,(R Z6474 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z426 1),Z4046,(R Z7200 u82 82),(R u1 Z426 1)⟩,⟨Z1362,(R Z5118 u102 102),Z1362,Z1362⟩,⟨Z2223,Z5903,Z2223,Z2223⟩,⟨Z3182,Z6655,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),Z4462,(R Z7388 u83 83),(R u79 Z660 79)⟩,⟨Z1527,(R Z5381 u86 86),Z1527,Z1527⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6087,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R Z6791 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4789 u86 86),(R Z7677 u92 92),(R u15 Z766 15)⟩,⟨Z1798,(R (R (R Z5555 u48 48) u102 102) u112 112),Z1798,Z1798⟩,⟨(R u113 Z2743 113),(R Z6220 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3527,(R Z6927 u83 83),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z6977 u92 92),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4885 u48 48) u106 106) u112 112),Z7726,(R Z938 u20 20)⟩,⟨(R u40 Z1836 40),(R (R Z5604 u48 48) u112 112),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2806,(R Z6286 u83 83),Z2806,Z2806⟩⟩,⟨⟨Z263,Z3848,(R Z7116 u92 92),Z263⟩,⟨Z1280,(R Z5015 u76 76),Z1280,Z1280⟩,⟨(R (R u40 Z2052 40) u48 48),(R (R (R Z5792 u48 48) u102 102) u112 112),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u63 Z3031 63),Z6526,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z484,(R (R Z4175 u48 48) u112 112),(R Z7240 u82 82),Z484⟩,⟨(R Z1420 u20 20),(R (R Z5183 u48 48) u112 112),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2258,(R Z5986 u68 68),Z2258,Z2258⟩,⟨Z3216,Z6695,Z3216,Z3216⟩⟩,⟨⟨Z709,Z4570,Z7448,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5420,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6130,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R Z6837 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7000,(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),(R Z4919 u76 76),Z7765,(R Z1074 u86 86)⟩,⟨(R Z1918 u102 102),Z5650,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6334,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z302 15),Z3879,Z7144,(R u15 Z302 15)⟩,⟨Z1298,(R (R (R Z5051 u48 48) u76 76) u112 112),Z1298,Z1298⟩,⟨Z2135,(R (R Z5828 u48 48) u112 112),Z2135,Z2135⟩,⟨(R Z3093 u52 52),Z6552,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4286 u86 86) u106 106),(R Z7279 u82 82),(R u79 Z556 79)⟩,⟨Z1496,(R (R Z5331 u86 86) u102 102),Z1496,Z1496⟩,⟨Z2328,(R Z6016 u68 68),Z2328,Z2328⟩,⟨(R u63 Z3235 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4664 u106 106),Z7587,(R u15 Z728 15)⟩,⟨Z1659,(R Z5493 u106 106),Z1659,Z1659⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6156,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3420,(R Z6879 u68 68),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,(R Z7042 u82 82),(R u65 Z127 65)⟩,⟨Z1142,(R Z4964 u76 76),Z7833,Z1142⟩,⟨(R u40 Z1936 40),(R (R Z5698 u48 48) u112 112),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2947 113),Z6434,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z4002,(R (R (R Z7176 u82 82) u83 83) u92 92),Z353⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5093 u102 102),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2152,(R (R Z5863 u48 48) u112 112),Z2152,Z2152⟩,⟨(R u63 Z3136 63),Z6599,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4394 u106 106),(R (R Z7333 u83 83) u92 92),(R u15 Z621 15)⟩,⟨Z1513,(R Z5361 u86 86),Z1513,Z1513⟩,⟨Z2365,Z6058,Z2365,Z2365⟩,⟨(R u127 Z3257 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4722,(R Z7644 u92 92),(R u79 Z751 79)⟩,⟨Z1737,Z5532,Z1737,Z1737⟩,⟨(R u49 Z2705 49),(R Z6192 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3489,(R Z6906 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3773,Z7078,(R u1 Z201 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4988 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2024 u104 104),(R (R Z5743 u48 48) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2986,(R Z6486 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),(R Z4074 u76 76),(R Z7217 u82 82),(R u65 Z441 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5134 u48 48) u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2230,Z5931,Z2230,Z2230⟩,⟨Z3195,Z6660,Z3195,Z3195⟩⟩,⟨⟨Z688,(R Z4478 u102 102),(R Z7397 u83 83),Z688⟩,⟨Z1533,(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),Z1533,Z1533⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6096,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R Z6817 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z811,(R (R Z4809 u48 48) u112 112),(R Z7683 u92 92),Z811⟩,⟨Z1809,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1809,Z1809⟩,⟨Z2753,(R Z6231 u82 82),Z2753,Z2753⟩,⟨Z3538,Z6935,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,Z6982,(R u65 Z25 65)⟩,⟨Z1025,(R (R Z4898 u48 48) u112 112),Z7739,Z1025⟩,⟨(R u116 Z1858 116),Z5615,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 Z2834 127),Z6299,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z270,Z3859,Z7120,Z270⟩,⟨Z1286,(R (R Z5027 u76 76) u102 102),Z1286,Z1286⟩,⟨Z2104,(R (R Z5799 u102 102) u106 106),Z2104,Z2104⟩,⟨(R u127 Z3050 127),Z6532,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4186,(R Z7246 u82 82),(R Z506 u76 76)⟩,⟨Z1465,Z5190,Z1465,Z1465⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5992 u68 68),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3221,Z6700,Z3221,Z3221⟩⟩,⟨⟨Z713,(R (R (R Z4606 u48 48) u102 102) u112 112),Z7477,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5432,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z6135,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R Z6842 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,Z7014,(R u1 Z44 1)⟩,⟨Z1083,(R (R Z4940 u76 76) u86 86),Z7785,Z1083⟩,⟨Z1923,(R (R Z5659 u48 48) u112 112),Z1923,Z1923⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6347,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u15 Z317 15),Z3883,Z7158,(R u15 Z317 15)⟩,⟨Z1302,(R Z5056 u76 76),Z1302,Z1302⟩,⟨Z2140,Z5835,Z2140,Z2140⟩,⟨(R Z3097 u52 52),Z6562,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z569,(R (R (R Z4298 u48 48) u86 86) u112 112),(R Z7286 u82 82),Z569⟩,⟨Z1501,(R Z5340 u86 86),Z1501,Z1501⟩,⟨Z2342,(R Z6026 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3242 63),(R Z6738 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4680 u48 48) u112 112),Z7604,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5505 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6166,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R Z6889 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z156,Z3724,(R Z7049 u82 82),Z156⟩,⟨(R u88 Z1159 88),(R Z4969 u76 76),Z7842,(R u88 Z1159 88)⟩,⟨(R u40 Z1940 40),(R Z5708 u102 102),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2956 113),(R Z6450 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4014 u102 102),(R (R Z7187 u82 82) u83 83),(R u88 Z382 88)⟩,⟨Z1341,Z5103,Z1341,Z1341⟩,⟨Z2156,(R (R Z5870 u48 48) u112 112),Z2156,Z2156⟩,⟨(R u127 Z3153 127),Z6611,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4422,(R (R Z7342 u83 83) u92 92),(R u79 Z645 79)⟩,⟨Z1517,(R (R Z5366 u86 86) u106 106),Z1517,Z1517⟩,⟨(R Z2369 u48 48),Z6071,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3261 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4740 u76 76),(R Z7650 u92 92),(R u79 Z755 79)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),Z5539,(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R u49 Z2718 49),(R Z6200 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3496,(R Z6912 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3816,Z7096,(R u65 Z225 65)⟩,⟨Z1242,(R (R (R Z4998 u48 48) u76 76) u112 112),Z1242,Z1242⟩,⟨Z2029,Z5750,Z2029,Z2029⟩,⟨Z2992,(R Z6491 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7225 u82 82),(R u65 Z450 65)⟩,⟨Z1395,Z5140,Z1395,Z1395⟩,⟨Z2238,(R Z5954 u68 68),Z2238,Z2238⟩,⟨Z3199,Z6670,Z3199,Z3199⟩⟩,⟨⟨Z692,(R (R Z4500 u48 48) u112 112),Z7422,Z692⟩,⟨Z1542,(R (R Z5397 u86 86) u106 106),Z1542,Z1542⟩,⟨(R u49 Z2509 49),(R Z6104 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R (R Z6821 u68 68) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4827,Z7689,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1815,(R (R Z5581 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2768,(R Z6242 u83 83),Z2768,Z2768⟩,⟨Z3557,Z6941,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3581,Z6961,(R u1 Z8 1)⟩,⟨(R Z887 u20 20),(R (R Z4855 u48 48) u112 112),Z7696,(R Z887 u20 20)⟩,⟨Z1822,(R (R Z5594 u48 48) u112 112),Z1822,Z1822⟩,⟨Z2778,(R Z6255 u83 83),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z237 65),Z3828,(R Z7107 u92 92),(R u65 Z237 65)⟩,⟨Z1259,(R (R Z5005 u76 76) u106 106),Z1259,Z1259⟩,⟨(R u40 Z2037 40),(R Z5773 u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z3013 u114 114),Z6504,(R Z3013 u114 114),(R Z3013 u114 114)⟩⟩,⟨⟨Z471,Z4138,(R (R Z7230 u82 82) u92 92),Z471⟩,⟨Z1404,(R Z5150 u106 106),Z1404,Z1404⟩,⟨Z2245,(R (R Z5962 u68 68) u82 82),Z2245,Z2245⟩,⟨Z3208,Z6682,Z3208,Z3208⟩⟩,⟨⟨Z697,(R Z4526 u106 106),(R Z7433 u92 92),Z697⟩,⟨(R Z1550 u86 86),(R (R Z5402 u86 86) u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2515 49),(R Z6121 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R (R Z6828 u68 68) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z6991,(R u65 Z32 65)⟩,⟨Z1048,(R Z4906 u76 76),Z7755,Z1048⟩,⟨Z1894,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1894,Z1894⟩,⟨(R u127 Z2849 127),Z6310,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,Z3864,Z7127,Z284⟩,⟨Z1291,(R (R Z5039 u76 76) u106 106),Z1291,Z1291⟩,⟨Z2121,(R (R (R Z5811 u48 48) u102 102) u112 112),Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z6539,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4262 u86 86),(R Z7253 u82 82),(R (R Z511 u76 76) u106 106)⟩,⟨Z1478,(R Z5317 u86 86),Z1478,Z1478⟩,⟨Z2295,(R Z6006 u68 68),Z2295,Z2295⟩,⟨Z3226,(R (R Z6719 u68 68) u92 92),Z3226,Z3226⟩⟩,⟨⟨Z718,(R (R Z4634 u48 48) u112 112),Z7488,Z718⟩,⟨Z1629,(R (R Z5460 u48 48) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6147,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R Z6861 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3670,Z7029,(R (R Z87 u68 68) u82 82)⟩,⟨Z1094,(R (R Z4946 u76 76) u86 86),Z7804,Z1094⟩,⟨Z1929,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1929,Z1929⟩,⟨(R u49 Z2921 49),Z6410,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3911 u86 86),Z7165,(R u79 Z335 79)⟩,⟨Z1307,(R Z5078 u86 86),Z1307,Z1307⟩,⟨Z2145,(R (R (R Z5849 u48 48) u106 106) u112 112),Z2145,Z2145⟩,⟨Z3109,Z6568,Z3109,Z3109⟩⟩,⟨⟨Z583,(R Z4310 u86 86),(R Z7296 u83 83),Z583⟩,⟨Z1506,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1506,Z1506⟩,⟨Z2348,(R Z6036 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R Z6747 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4708,(R Z7633 u92 92),(R u79 Z744 79)⟩,⟨Z1712,(R (R Z5517 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6174 u82 82),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3458,Z6896,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3739,(R Z7058 u83 83),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4979 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1977,(R Z5723 u102 102),Z1977,Z1977⟩,⟨Z2972,(R Z6462 u92 92),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4036 u48 48) u112 112),(R Z7193 u82 82),(R u1 Z415 1)⟩,⟨Z1351,Z5114,Z1351,Z1351⟩,⟨Z2217,Z5883,Z2217,Z2217⟩,⟨(R u127 Z3165 127),Z6624,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4454 u48 48) u112 112),(R Z7360 u83 83),(R u79 Z657 79)⟩,⟨Z1522,(R Z5376 u86 86),Z1522,Z1522⟩,⟨(R (R Z2397 u106 106) u112 112),Z6082,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3268 63),(R Z6784 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z7665 u92 92),(R u15 Z761 15)⟩,⟨Z1789,Z5548,Z1789,Z1789⟩,⟨(R u113 Z2733 113),(R Z6214 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,(R (R Z6920 u83 83) u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z6972 u92 92),(R u1 Z18 1)⟩,⟨Z935,(R Z4874 u102 102),Z7718,Z935⟩,⟨(R u40 Z1829 40),(R Z5599 u102 102),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),(R Z6274 u83 83),(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩⟩,⟨⟨Z247,Z3842,(R Z7112 u92 92),Z247⟩,⟨Z1265,(R Z5011 u76 76),Z1265,Z1265⟩,⟨(R u40 Z2046 40),(R (R Z5783 u48 48) u112 112),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3018,Z6518,Z3018,Z3018⟩⟩,⟨⟨Z480,(R Z4154 u102 102),(R (R Z7237 u82 82) u92 92),Z480⟩,⟨Z1413,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1413,Z1413⟩,⟨Z2252,(R Z5978 u68 68),Z2252,Z2252⟩,⟨Z3212,Z6687,Z3212,Z3212⟩⟩,⟨⟨Z706,Z4546,Z7440,Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),Z6126,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R Z6833 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z6996,(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),(R (R Z4914 u76 76) u106 106),Z7761,(R Z1070 u86 86)⟩,⟨Z1912,(R (R Z5643 u48 48) u112 112),Z1912,Z1912⟩,⟨Z2859,Z6328,Z2859,Z2859⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3874,Z7133,(R (R Z297 u86 86) u102 102)⟩,⟨Z1295,(R Z5044 u76 76),Z1295,Z1295⟩,⟨(R Z2131 u106 106),(R Z5816 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3075,Z6548,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z550 79),(R Z4274 u86 86),(R Z7268 u82 82),(R u79 Z550 79)⟩,⟨Z1482,(R Z5328 u86 86),Z1482,Z1482⟩,⟨Z2319,(R Z6012 u68 68),Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R Z6726 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z722,(R Z4656 u106 106),(R Z7576 u92 92),Z722⟩,⟨(R u88 Z1647 88),(R (R (R Z5477 u48 48) u102 102) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2607 49),Z6152,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3413,(R Z6874 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,(R Z7038 u82 82),(R u1 Z100 1)⟩,⟨(R Z1100 u24 24),(R Z4953 u76 76),Z7813,(R Z1100 u24 24)⟩,⟨Z1933,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1933,Z1933⟩,⟨(R u113 Z2940 113),Z6428,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3986 u86 86),Z7172,(R u79 Z344 79)⟩,⟨Z1324,(R Z5086 u86 86),Z1324,Z1324⟩,⟨Z2149,(R (R Z5857 u48 48) u112 112),Z2149,Z2149⟩,⟨Z3124,Z6584,Z3124,Z3124⟩⟩,⟨⟨Z588,Z4374,(R (R Z7320 u83 83) u92 92),Z588⟩,⟨Z1510,(R (R Z5354 u86 86) u102 102),Z1510,Z1510⟩,⟨Z2356,Z6050,Z2356,Z2356⟩,⟨(R u127 Z3254 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4716 u48 48) u112 112),(R Z7641 u92 92),(R u79 Z748 79)⟩,⟨Z1734,(R Z5525 u106 106),Z1734,Z1734⟩,⟨(R u116 (R u84 Z2693 84) 116),(R (R Z6186 u82 82) u92 92),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3465,(R Z6902 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3756,(R Z7070 u92 92),(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4983 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2016,(R (R (R Z5734 u48 48) u106 106) u112 112),Z2016,Z2016⟩,⟨Z2981,(R Z6476 u92 92),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z434 65),(R Z4050 u76 76),(R Z7201 u82 82),(R u65 Z434 65)⟩,⟨Z1364,(R (R Z5123 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2224,(R Z5907 u92 92),Z2224,Z2224⟩,⟨Z3188,Z6656,Z3188,Z3188⟩⟩,⟨⟨Z671,Z4466,(R Z7390 u83 83),Z671⟩,⟨Z1529,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1529,Z1529⟩,⟨Z2401,Z6088,Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4790 u86 86) u102 102),(R Z7678 u92 92),(R u79 Z786 79)⟩,⟨Z1799,(R Z5558 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2744 113),(R Z6226 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3528,(R Z6930 u83 83),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R Z6978 u92 92),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z4889,Z7728,(R Z940 u20 20)⟩,⟨Z1846,Z5605,Z1846,Z1846⟩,⟨(R u63 Z2814 63),(R Z6290 u83 83),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z267,Z3849,(R Z7117 u92 92),Z267⟩,⟨Z1282,(R (R (R Z5017 u48 48) u76 76) u112 112),Z1282,Z1282⟩,⟨Z2083,(R Z5794 u102 102),Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z6527,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z485,(R (R Z4176 u48 48) u112 112),(R Z7242 u82 82),Z485⟩,⟨Z1447,(R (R Z5187 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2262,(R Z5989 u68 68),Z2262,Z2262⟩,⟨Z3217,Z6696,Z3217,Z3217⟩⟩,⟨⟨Z710,(R (R Z4574 u48 48) u112 112),Z7451,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5421,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),Z6131,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3355,(R Z6838 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7007,(R u1 Z41 1)⟩,⟨Z1075,(R Z4920 u76 76),Z7768,Z1075⟩,⟨(R Z1919 u102 102),Z5653,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2886 116),Z6336,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,Z7148,(R u15 Z308 15)⟩,⟨Z1299,(R (R (R Z5052 u48 48) u76 76) u112 112),Z1299,Z1299⟩,⟨Z2137,(R (R Z5832 u48 48) u112 112),Z2137,Z2137⟩,⟨Z3094,Z6554,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4288 u86 86) u106 106),(R Z7282 u82 82),(R u79 Z557 79)⟩,⟨Z1497,(R (R Z5333 u86 86) u106 106),Z1497,Z1497⟩,⟨Z2329,(R Z6022 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3238 63),(R Z6733 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4666 u106 106),Z7595,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5495 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6162,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3433,(R Z6883 u68 68),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7043 u82 82),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R Z4966 u76 76),Z7835,(R Z1153 u24 24)⟩,⟨(R u40 Z1937 40),(R (R Z5702 u48 48) u112 112),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2952 113),Z6436,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,Z4006,(R (R Z7180 u82 82) u83 83),Z364⟩,⟨(R (R Z1338 u82 82) u92 92),Z5094,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2153,(R (R Z5864 u48 48) u112 112),Z2153,Z2153⟩,⟨(R u63 Z3140 63),Z6607,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4406 u48 48) u112 112),(R (R Z7338 u83 83) u92 92),(R u15 Z622 15)⟩,⟨Z1514,(R Z5362 u86 86),Z1514,Z1514⟩,⟨Z2366,Z6062,Z2366,Z2366⟩,⟨(R u127 Z3258 127),(R (R Z6759 u68 68) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4726,(R Z7646 u92 92),(R u79 Z752 79)⟩,⟨(R (R (R Z1759 u102 102) u106 106) u114 114),(R Z5533 u102 102),(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R (R Z1759 u102 102) u106 106) u114 114)⟩,⟨(R u49 Z2706 49),(R Z6194 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,(R Z6907 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3774,Z7080,(R u1 Z207 1)⟩,⟨Z1235,(R Z4989 u76 76),Z1235,Z1235⟩,⟨(R Z2025 u104 104),(R (R Z5747 u48 48) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2987,(R Z6487 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z446 65),(R Z4078 u76 76),(R Z7219 u82 82),(R u65 Z446 65)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5136,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2235,Z5935,Z2235,Z2235⟩,⟨Z3196,Z6666,Z3196,Z3196⟩⟩,⟨⟨Z689,Z4484,(R Z7411 u92 92),Z689⟩,⟨Z1536,(R (R Z5388 u86 86) u102 102),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6098,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4816,(R Z7684 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1812,(R Z5569 u106 106),Z1812,Z1812⟩,⟨Z2757,(R Z6232 u82 82),Z2757,Z2757⟩,⟨Z3540,Z6936,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,Z6984,(R u65 Z28 65)⟩,⟨Z1037,(R (R Z4899 u48 48) u112 112),Z7744,Z1037⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R (R Z5621 u48 48) u102 102) u112 112),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2837 127),(R Z6302 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z271,Z3860,Z7122,Z271⟩,⟨Z1287,(R (R Z5029 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2105,(R (R Z5800 u102 102) u106 106),Z2105,Z2105⟩,⟨(R u127 Z3051 127),Z6534,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4188,(R Z7247 u82 82),(R (R Z507 u76 76) u106 106)⟩,⟨Z1466,Z5192,Z1466,Z1466⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5994 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3222,Z6711,Z3222,Z3222⟩⟩,⟨⟨Z714,(R (R (R Z4608 u48 48) u102 102) u112 112),Z7479,Z714⟩,⟨Z1606,(R Z5436 u106 106),Z1606,Z1606⟩,⟨(R (R u113 Z2540 113) u114 114),Z6138,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3373,(R Z6843 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,Z7015,(R u1 Z45 1)⟩,⟨Z1084,(R (R Z4941 u76 76) u86 86),Z7787,Z1084⟩,⟨(R u40 Z1925 40),Z5661,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u88 Z2900 88),(R Z6402 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3884,Z7159,(R u15 Z320 15)⟩,⟨Z1303,(R Z5074 u86 86),Z1303,Z1303⟩,⟨Z2141,(R (R (R Z5839 u48 48) u106 106) u112 112),Z2141,Z2141⟩,⟨(R u116 Z3099 116),Z6563,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z577,(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7288 u82 82),Z577⟩,⟨Z1502,(R Z5341 u86 86),Z1502,Z1502⟩,⟨Z2343,(R Z6027 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3244 63),(R Z6742 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4694 u48 48) u112 112),Z7611,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5509,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2678 116),Z6167,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3452,Z6890,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z3725,(R Z7051 u82 82),Z159⟩,⟨(R u88 Z1165 88),(R (R Z4970 u76 76) u102 102),Z7844,(R u88 Z1165 88)⟩,⟨Z1941,(R (R Z5713 u48 48) u112 112),Z1941,Z1941⟩,⟨(R u113 Z2958 113),(R Z6452 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4024 u106 106),(R Z7189 u82 82),(R u88 Z393 88)⟩,⟨Z1343,Z5104,Z1343,Z1343⟩,⟨Z2189,(R (R Z5871 u48 48) u112 112),Z2189,Z2189⟩,⟨(R u127 Z3154 127),Z6612,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4426,(R Z7348 u83 83),(R u79 Z646 79)⟩,⟨Z1518,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1518,Z1518⟩,⟨(R Z2372 u48 48),Z6072,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3262 127),(R (R Z6769 u68 68) u83 83),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4741 u76 76),(R Z7651 u92 92),(R u79 Z757 79)⟩,⟨Z1783,Z5540,Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R Z6202 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R Z6913 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3817,Z7097,(R u65 Z226 65)⟩,⟨Z1247,(R Z5000 u76 76),Z1247,Z1247⟩,⟨(R u40 Z2031 40),(R (R (R Z5757 u48 48) u102 102) u112 112),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2995,(R Z6492 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z452 65),(R Z4114 u76 76),(R Z7226 u82 82),(R u65 Z452 65)⟩,⟨Z1397,(R Z5141 u106 106),Z1397,Z1397⟩,⟨Z2240,(R Z5955 u68 68),Z2240,Z2240⟩,⟨Z3200,Z6671,Z3200,Z3200⟩⟩,⟨⟨Z693,Z4502,(R Z7423 u92 92),Z693⟩,⟨Z1545,(R (R Z5398 u86 86) u106 106),Z1545,Z1545⟩,⟨(R u49 Z2510 49),(R Z6106 u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R (R Z6823 u68 68) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4831 u106 106),Z7691,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R (R Z5582 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2769,(R (R Z6246 u83 83) u92 92),Z2769,Z2769⟩,⟨Z3559,Z6942,Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34883 ok34883)
