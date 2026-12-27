import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s33755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859854393368) (lf 8707755006783841157158) (lf 57349)) (node (lf 33538393350157) (lf 1135020364117164056) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 909801897895477256) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 8559955859918876213260) (lf 8389615675) (lf 8389615675))) (node (node (lf 92368171745412) (lf 107214061436974) (lf 1098999263142838320) (lf 92368171745412)) (node (lf 16577388711) (lf 116554675683356) (lf 16577388711) (lf 16577388711)) (node (lf 876645) (lf 936842187357421610) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 8560199054298754662412) (lf 3326221) (lf 3326221))) (node (node (lf 83418980732527781374738436) (lf 94560953008144) (lf 8707854102468317904964) (lf 83418980732527781374738436)) (node (lf 963883583311200390) (lf 7600842279266732589100) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282128667113555558440) (lf 5460866824533992112136) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342661) (lf 7453367392674450538516) (lf 3342661) (lf 3342661))) (node (node (lf 100617059377319) (lf 1135023662652096528) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412365) (lf 1116992771199860790) (lf 53331750412365) (lf 53331750412365)) (node (lf 7718199347) (lf 891787497708060680) (lf 7718199347) (lf 7718199347)) (node (lf 3285391) (lf 882795691481989156) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 113262784528412) (lf 882798990016872490) (lf 1597575)) (node (lf 129753983254668) (lf 92364077334556) (lf 129753983254668) (lf 129753983254668)) (node (lf 67626072629275) (lf 909804096918732812) (lf 67626072629275) (lf 67626072629275)) (node (lf 68726792364093) (lf 9002749775282748817420) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 42332338626571) (lf 5100863523) (lf 8117504239017405317170) (lf 42332338626571)) (node (lf 137451504287914) (lf 7822194198753371848744) (lf 137451504287914) (lf 137451504287914)) (node (lf 1925315) (lf 909824987639660594) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 738671705970737172) (lf 3440925) (lf 3440925))) (node (node (lf 153933305790472) (lf 92364077334544) (lf 9002947967751213940810) (lf 153933305790472)) (node (lf 50033081294923) (lf 1116987273641525292) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 6051198663690790535176) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 8707773011286746021908) (lf 3359055) (lf 3359055))) (node (node (lf 57727649128487) (lf 6442680344) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618231379) (lf 136347495530568) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121131109) (lf 891787497708158984) (lf 8121131109) (lf 8121131109)) (node (lf 3359103) (lf 9002893903664964468772) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630683653) (lf 107213658619944) (lf 120952453562416) (lf 4630683653)) (node (lf 11215841098488869093392) (lf 94564442800156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 68725718605901) (lf 909808494965243924) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007735) (lf 8707628891700623392780) (lf 1007735) (lf 1007735))) (node (node (lf 9463480452) (lf 113260637192270) (lf 936859778536783932) (lf 9463480452)) (node (lf 516143) (lf 9297978760649094119464) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 990899676537126980) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 8707610881700160389140) (lf 3309863) (lf 3309863))) (node (node (lf 10478164998020038606860) (lf 1135001672419213328) (lf 8707854110164899299410) (lf 10478164998020038606860)) (node (lf 51132458688581) (lf 1116987273641721900) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788191944845393964) (lf 6272631650169745866760) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3342675) (lf 747687702123823140) (lf 3342675) (lf 3342675))) (node (node (lf 15637749897) (lf 94562832187416) (lf 15637749897) (lf 15637749897)) (node (lf 8929206032956583854226) (lf 116554675683404) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982748884) (lf 7674737322161552801800) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 102265520603152) (lf 8117513238520078680100) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 4765048839) (lf 107213927022636) (lf 1098987168514752560) (lf 4765048839)) (node (lf 7852154917) (lf 1116992771199516700) (lf 7852154917) (lf 7852154917)) (node (lf 105181121517887267174711324) (lf 1062939679261450276) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3260675) (lf 1044912086343712780) (lf 3260675) (lf 3260675))) (node (node (lf 10035389090457605750792) (lf 1135043458626453624) (lf 1099008059235991612) (lf 10035389090457605750792)) (node (lf 125358554259650) (lf 1134999473396219944) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040927463) (lf 1098989367538212938) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 801722101559345172) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 113254932742160) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 927837187193028654) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 7231871349203642138632) (lf 16040943791) (lf 16040943791)) (node (lf 3195235) (lf 909817289648767012) (lf 3195235) (lf 3195235))) (node (node (lf 8633913990596238000266) (lf 100062001020952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916693) (lf 981901273442500692) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 8560280116893024223240) (lf 2039929) (lf 2039929)) (node (lf 107213926793240) (lf 936839987327270950) (lf 107213926793240) (lf 107213926793240))))) (node (node (node (node (lf 90119) (lf 138546786885656) (lf 8560235097389424853030) (lf 90119)) (node (lf 59927477723173) (lf 117654187327512) (lf 59927477723173) (lf 59927477723173)) (node (lf 16577650899) (lf 1044909887320743944) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 6272631652368769122316) (lf 16980599003) (lf 16980599003))) (node (node (lf 1138699) (lf 878304194132918326) (lf 990889780730888242) (lf 1138699)) (node (lf 16711606441) (lf 119853210615836) (lf 16711606441) (lf 16711606441)) (node (lf 942187) (lf 1098971775352168490) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 8560226075896518934540) (lf 3457297) (lf 3457297))) (node (node (lf 116558232961156) (lf 5100503056) (lf 8117477228414757322822) (lf 116558232961156)) (node (lf 57729259987013) (lf 9150368781461153497132) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016103) (lf 630578717843881992) (lf 16712016103) (lf 16712016103)) (node (lf 3260743) (lf 8707745989688981749780) (lf 3260743) (lf 3260743))) (node (node (lf 100617059360903) (lf 136347495694352) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412305) (lf 1116994970222919738) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 990866690986606600) (lf 16443662515) (lf 16443662515)) (node (lf 3252619) (lf 945846087204700196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 6442999836) (lf 9002893906963499352106) (lf 1335443)) (node (lf 26941189316623) (lf 92365419511836) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003542139091) (lf 1044912086343999500) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 7231871351402665394188) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 42332338626565) (lf 119859854393416) (lf 9003001997752602951730) (lf 42332338626565)) (node (lf 4094124077) (lf 9297933724652820332584) (lf 4094124077) (lf 4094124077)) (node (lf 1597603) (lf 107758515421244) (lf 1597603) (lf 1597603)) (node (lf 3359007) (lf 7305649324896429572116) (lf 3359007) (lf 3359007))) (node (node (lf 3959660571) (lf 1116985074618007568) (lf 8707854105766852788298) (lf 3959660571)) (node (lf 99740291233316286277107722) (lf 981879282807177260) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 6567707497755597504520) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 8707800032884510294036) (lf 3490127) (lf 3490127))) (node (node (lf 57727112224777) (lf 783718697226534936) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438002440724053245970) (lf 981901273039798344) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 990866690986704904) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539327) (lf 9002902910864219226148) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074084997) (lf 107213658783784) (lf 891820483057057840) (lf 11074084997)) (node (lf 3959873587) (lf 95662343831580) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057749) (lf 1044916484390510612) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 882782497342357516) (lf 2056439) (lf 2056439))) (node (node (lf 11543879812) (lf 116559172075604) (lf 1098989367538040892) (lf 11543879812)) (node (lf 680003) (lf 837761896110571560) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 909835982755938374) (lf 15638241445) (lf 15638241445)) (node (lf 3195179) (lf 8707628896098669903892) (lf 3195179) (lf 3195179))) (node (node (lf 778267) (lf 95663954444304) (lf 9003056064037875679324) (lf 778267)) (node (lf 51132458688525) (lf 819750796135940142) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726061) (lf 7231862342004387381256) (lf 15906726061) (lf 15906726061)) (node (lf 3359067) (lf 8560036937906308562980) (lf 3359067) (lf 3359067))) (node (node (lf 90068884478223274941366282) (lf 963864884028997656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045651) (lf 119853210615884) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 7674755336560062316552) (lf 8121147479) (lf 8121147479)) (node (lf 13086851088) (lf 8560280132286187012132) (lf 13086851088) (lf 13086851088)))) (node (node (node (lf 1122313) (lf 927848737165393964) (lf 1062960569982206000) (lf 1122313)) (node (lf 7852236821) (lf 5100863516) (lf 7852236821) (lf 7852236821)) (node (lf 16913244378) (lf 91265840939046) (lf 16913244378) (lf 16913244378)) (node (lf 3326211) (lf 7453367388276404027404) (lf 3326211) (lf 3326211))) (node (node (lf 5570453523) (lf 95660598820880) (lf 8707755023276515573828) (lf 5570453523)) (node (lf 1026937276495052932) (lf 9150539916047970631720) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 1062963868517261392) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 8560090972305744085012) (lf 3506487) (lf 3506487))) (node (node (lf 125905692598437) (lf 136347495497744) (lf 125905692598437) (lf 125905692598437)) (node (lf 100949364644900102929432590) (lf 1116988373153349678) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960233) (lf 8117315064743311228936) (lf 16040960233) (lf 16040960233)) (node (lf 3342691) (lf 1044925280483147812) (lf 3342691) (lf 3342691))) (node (node (lf 33538393350187) (lf 1116994970222805016) (lf 33538393350187) (lf 33538393350187)) (node (lf 117112149942421) (lf 1135024762163822678) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693423836756607080) (lf 9003056017858387312648) (lf 1693423836756607080) (lf 1693423836756607080)) (node (lf 107214061027352) (lf 1062940778772693030) (lf 107214061027352) (lf 107214061027352))))) (node (node (node (node (lf 1106053) (lf 107213658325020) (lf 9003056034351061729318) (lf 1106053)) (node (lf 95119232770189) (lf 136347495694360) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711868629) (lf 738667311078342668) (lf 16711868629) (lf 16711868629)) (node (lf 16846250203) (lf 7231862344203410636812) (lf 16846250203) (lf 16846250203))) (node (node (lf 2885902347) (lf 963877534855512118) (lf 8560172053591711318066) (lf 2885902347)) (node (lf 33539064487979) (lf 138546787385372) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 111057050353712) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 9002956940865608237068) (lf 3408153) (lf 3408153))) (node (node (lf 1677910023) (lf 6442680336) (lf 8560235114981610897478) (lf 1677910023)) (node (lf 57729259986953) (lf 819749696624312364) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016041) (lf 7305541231908302716936) (lf 16712016041) (lf 16712016041)) (node (lf 3457353) (lf 8117459186528457113620) (lf 3457353) (lf 3457353))) (node (node (lf 8486285992611741450374) (lf 94560953008152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750363153) (lf 1135009369000869946) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 7231925392399170682888) (lf 16846315699) (lf 16846315699)) (node (lf 3449251) (lf 1098968476816998436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 138551552344092) (lf 936846584397054000) (lf 872488965)) (node (lf 130853629149350) (lf 819749693805658140) (lf 130853629149350) (lf 130853629149350)) (node (lf 120960977617098) (lf 747678908379611156) (lf 120960977617098) (lf 120960977617098)) (node (lf 139104664527069) (lf 8707610877302113878028) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 42334217805837) (lf 138551552344136) (lf 936856480001851452) (lf 42334217805837)) (node (lf 68723570860077) (lf 8043564134837543878696) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852597349) (lf 115455096930364) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 8117306064141126238228) (lf 3178789) (lf 3178789))) (node (node (lf 51129237069837) (lf 837764092583575568) (lf 9003074068540780544074) (lf 51129237069837)) (node (lf 1053962173398212802) (lf 927836087681400876) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 7453151213295266594824) (lf 15772246187) (lf 15772246187)) (node (lf 3260753) (lf 8707809040083765051412) (lf 3260753) (lf 3260753))) (node (node (lf 92919941079177) (lf 92364077334552) (lf 92919941079177) (lf 92919941079177)) (node (lf 133605092925651) (lf 136347495694408) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 7305793433487435923464) (lf 139104933028053) (lf 139104933028053)) (node (lf 13086457872) (lf 8560199067492894195748) (lf 13086457872) (lf 13086457872)))) (node (node (node (lf 13221601413) (lf 1134999476013858856) (lf 990899676335603760) (lf 13221601413)) (node (lf 1089973376620322978) (lf 1116988373152940060) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057693) (lf 90166329311268) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 1044912086343614476) (lf 8658067577) (lf 8658067577))) (node (node (lf 26939175854093) (lf 117660831187030) (lf 1098992666072973372) (lf 26939175854093)) (node (lf 1728707) (lf 954855485617012776) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1044943972181205062) (lf 16443547845) (lf 16443547845)) (node (lf 3440941) (lf 882786895388868628) (lf 3440941) (lf 3440941))) (node (node (lf 303139) (lf 100060658843664) (lf 303139) (lf 303139)) (node (lf 44535388872717) (lf 95662612480046) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 7748371176069194350600) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3318163) (lf 765702100633337892) (lf 3318163) (lf 3318163))) (node (node (lf 129204361732267) (lf 1135001672419213336) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158293) (lf 1135043453861691468) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 8117504215927661133832) (lf 16712130791) (lf 16712130791)) (node (lf 10939531280) (lf 9003056033251550101540) (lf 10939531280) (lf 10939531280)))) (node (node (node (lf 40134926016521) (lf 1116987276527599660) (lf 1044949469739221040) (lf 40134926016521)) (node (lf 1387172460931350548) (lf 113254932774940) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 778327) (lf 945847187588923430) (lf 778327) (lf 778327)) (node (lf 3227913) (lf 8707745985290935238668) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 5100470288) (lf 8707773037675025088580) (lf 1220629)) (node (lf 98531217821735768226848834) (lf 9150566937645734903848) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 1062964968028889170) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 909808493555843092) (lf 3506491) (lf 3506491))) (node (node (lf 8412490009117514285188) (lf 119852807847952) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 131405532717255) (lf 100062001168438) (lf 131405532717255) (lf 131405532717255)) (node (lf 130857723298000) (lf 765686706665242632) (lf 130857723298000) (lf 130857723298000)) (node (lf 3309929) (lf 7231925407792333471780) (lf 3309929) (lf 3309929))) (node (node (lf 24741897609229) (lf 138546787188760) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443416773) (lf 630578720997998600) (lf 16443416773) (lf 16443416773)) (node (lf 16712130793) (lf 6567707499954620760076) (lf 16712130793) (lf 16712130793)) (node (lf 13086818328) (lf 1044926379994873894) (lf 13086818328) (lf 13086818328))))) (node (node (node (node (lf 1597573) (lf 107214597963804) (lf 936842186350526506) (lf 1597573)) (node (lf 95119165653132) (lf 783718697226534940) (lf 95119165653132) (lf 95119165653132)) (node (lf 2031830) (lf 801717705861644300) (lf 2031830) (lf 2031830)) (node (lf 2072701) (lf 7748371178268217606156) (lf 2072701) (lf 2072701))) (node (node (lf 13624254603) (lf 1135014320695902262) (lf 9002902918560800620594) (lf 13624254603)) (node (lf 94905178124558541550600218) (lf 6862963506918730334248) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 127550328922160) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 8707908114877520871436) (lf 3522841) (lf 3522841))) (node (node (lf 5838921751) (lf 783718697226534928) (lf 9003074066341757288518) (lf 5838921751)) (node (lf 57729796874249) (lf 9150422824656682041388) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742795) (lf 8117197971152999383048) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 7674755343157132083220) (lf 3260747) (lf 3260747))) (node (node (lf 26940786663461) (lf 5100503064) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502292496) (lf 113254932774984) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 66528306159701) (lf 8560090965708674318344) (lf 66528306159701) (lf 66528306159701)) (node (lf 3391869) (lf 7748515306650433257508) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409392645) (lf 878301994170105896) (lf 1098976173398310960) (lf 1409392645)) (node (lf 26941189365777) (lf 927836086473162780) (lf 26941189365777) (lf 26941189365777)) (node (lf 1810525) (lf 81368088805396) (lf 1810525) (lf 1810525)) (node (lf 139105000063196) (lf 7231889365801174908940) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 81000834017453136398098442) (lf 10939531340) (lf 1062957271447273532) (lf 81000834017453136398098442)) (node (lf 8389107741) (lf 819747495990444072) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 891820484734795844) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 747678905225494548) (lf 3309861) (lf 3309861))) (node (node (lf 51131384569869) (lf 954857684640038928) (lf 8560280156475442823248) (lf 51131384569869)) (node (lf 44535388921925) (lf 963864884700430380) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 8559955857719852957704) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195219) (lf 9003001981259928535060) (lf 3195219) (lf 3195219))) (node (node (lf 128104447402121) (lf 1134999473395925016) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361377491) (lf 113256140750924) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 8117450172732132589576) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 107213926793232) (lf 8117504231320823922724) (lf 107213926793232) (lf 107213926793232)))) (node (node (node (lf 7231862348606289805445) (lf 878301994438541356) (lf 936857579513495600) (lf 7231862348606289805445)) (node (lf 4094058533) (lf 927841584031383580) (lf 4094058533) (lf 4094058533)) (node (lf 68725718491165) (lf 936838888822538276) (lf 68725718491165) (lf 68725718491165)) (node (lf 3187075) (lf 882782497342455820) (lf 3187075) (lf 3187075))) (node (node (lf 44533509398541) (lf 1117012567442522202) (lf 1062970465587003452) (lf 44533509398541)) (node (lf 97926681079912863791333380) (lf 927833887450169384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 945866978798223434) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 990873288056373268) (lf 3244337) (lf 3244337))) (node (node (lf 1351843) (lf 1135007169977434128) (lf 1351843) (lf 1351843)) (node (lf 59929625468997) (lf 95663954690094) (lf 59929625468997) (lf 59929625468997)) (node (lf 1958119) (lf 9002749773083725561864) (lf 1958119) (lf 1958119)) (node (lf 3473761) (lf 801730896981262372) (lf 3473761) (lf 3473761))) (node (node (lf 102816082649227) (lf 95663954444312) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 1117005965339394126) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 8117513223126915891208) (lf 16577781975) (lf 16577781975)) (node (lf 138551552344080) (lf 8707628905994274553894) (lf 138551552344080) (lf 138551552344080)))) (node (node (node (lf 79791760605869319544422404) (lf 837765199141748782) (lf 1044950569250865200) (lf 79791760605869319544422404)) (node (lf 11437512784544503578646) (lf 136347495530524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585337444088922204) (lf 1098969576328912934) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3195149) (lf 8707754992490189996044) (lf 3195149) (lf 3195149))) (node (node (lf 1677893637) (lf 6442647568) (lf 8707800059272789360708) (lf 1677893637)) (node (lf 98531217821735768159698950) (lf 9298275998224501112872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 1098999263142862940) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195205) (lf 1044916484390223892) (lf 3195205) (lf 3195205))) (node (node (lf 30239724216359) (lf 113256140750864) (lf 30239724216359) (lf 30239724216359)) (node (lf 130855844044998) (lf 1135007169977614390) (lf 130855844044998) (lf 130855844044998)) (node (lf 15839592656) (lf 8707628889501600137224) (lf 15839592656) (lf 15839592656)) (node (lf 3244397) (lf 8117369123332002562084) (lf 3244397) (lf 3244397))) (node (node (lf 59926403964941) (lf 138546787221528) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330671253) (lf 765686709819359240) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040053) (lf 7453151215494289850380) (lf 2040053) (lf 2040053)) (node (lf 116559171977240) (lf 8117450189224807006246) (lf 116559171977240) (lf 116559171977240)))))) (node (node (node (node (node (lf 90117) (lf 13087014936) (lf 9002902911963730853926) (lf 90117)) (node (lf 59927477755949) (lf 116554675683352) (lf 59927477755949) (lf 59927477755949)) (node (lf 12618104422856248672278) (lf 936823495659749384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 8707529812508821061644) (lf 8255135803) (lf 8255135803))) (node (node (lf 92368171745412) (lf 1116988376039227438) (lf 1062977062656868400) (lf 92368171745412)) (node (lf 135252212596902) (lf 1117009263874179100) (lf 135252212596902) (lf 135252212596902)) (node (lf 942181) (lf 945849386612178986) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 8707773006888699510796) (lf 3375377) (lf 3375377))) (node (node (lf 10000416900) (lf 95660598853648) (lf 9003002007648207601732) (lf 10000416900)) (node (lf 1035941177349128326) (lf 7822203208151649861676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751456828358694338600) (lf 6051162634893771505672) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162439) (lf 7674728321559367811092) (lf 3162439) (lf 3162439))) (node (node (lf 96218610196615) (lf 117654187327504) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523155985) (lf 1135007169977778230) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 909801896485978120) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 891802890870947876) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 117660831105052) (lf 1044928579018129450) (lf 1204363)) (node (lf 1433647) (lf 954855485616750620) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 936825694683004940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 6272640659568023879692) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 42333143932939) (lf 13086851144) (lf 8707800049377184710706) (lf 42333143932939)) (node (lf 16778748082) (lf 7895981175048344272936) (lf 16778748082) (lf 16778748082)) (node (lf 1925283) (lf 936846585403932722) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 6567779561946705330196) (lf 3473693) (lf 3473693))) (node (node (lf 153933305774088) (lf 927833887449874448) (lf 8117513259410799607882) (lf 153933305774088)) (node (lf 99740291233317385855918146) (lf 1135001672419442732) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846266603) (lf 6124985639985762959368) (lf 16846266603) (lf 16846266603)) (node (lf 3408207) (lf 9002920916466635718676) (lf 3408207) (lf 3408207))) (node (node (lf 57727112241161) (lf 136347495137304) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033483997203) (lf 138546787221576) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121131093) (lf 909801896486076424) (lf 8121131093) (lf 8121131093)) (node (lf 3383707) (lf 7748524313849688014884) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 927848736896958504) (lf 127550328635440) (lf 4630814725)) (node (lf 1369121227842846736) (lf 1116987273641295900) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 51133398229021) (lf 936830092729516052) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007711) (lf 9002776796880513089548) (lf 1007711) (lf 1007711))) (node (node (lf 94567463469188) (lf 113262784675918) (lf 990902974870536252) (lf 94567463469188)) (node (lf 565315) (lf 837761894499958824) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1044942872669577284) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 9002758786880050085908) (lf 3326247) (lf 3326247))) (node (node (lf 10478164998020038557708) (lf 95662343831568) (lf 9003002015344788996178) (lf 10478164998020038557708)) (node (lf 59928551710789) (lf 1135001672419639340) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824868412175078228012) (lf 738665108900970504) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3359063) (lf 7231871364596804927524) (lf 3359063) (lf 3359063))) (node (node (lf 1044928033423917192) (lf 94563100622872) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929206034056095482002) (lf 1135023662652096588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 7748524298456525225992) (lf 2023543) (lf 2023543)) (node (lf 107214866432016) (lf 8560235096289913225252) (lf 107214866432016) (lf 107214866432016)))) (node (node (node (lf 11208302727) (lf 94568939356204) (lf 936859778536783920) (lf 11208302727)) (node (lf 7852154901) (lf 1135007169977434140) (lf 7852154901) (lf 7852154901)) (node (lf 139103053766869) (lf 1098968476817285156) (lf 139103053766869) (lf 139103053766869)) (node (lf 3285391) (lf 1062926485121630220) (lf 3285391) (lf 3285391))) (node (node (lf 1204243) (lf 1879244816) (lf 7674737355146901635140) (lf 1204243)) (node (lf 116561454579844) (lf 927833888658145320) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577798375) (lf 945870277333106768) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 7231925398996240449556) (lf 3359031) (lf 3359031))) (node (node (lf 3020234789) (lf 116553870278672) (lf 3020234789) (lf 3020234789)) (node (lf 1695823) (lf 9150512897748741242926) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7453232278088559411208) (lf 16040911055) (lf 16040911055)) (node (lf 3228003) (lf 936838887815643172) (lf 3228003) (lf 3228003))) (node (node (lf 8633913991695749628042) (lf 1135007169977434136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785989) (lf 1135023662652194900) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693423836756623476) (lf 8707854069482969071624) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 95660598911000) (lf 945847186716229670) (lf 95660598911000) (lf 95660598911000))))) (node (node (node (node (lf 155655) (lf 138546787147800) (lf 8560280133385698639910) (lf 155655)) (node (lf 59926403915789) (lf 119853210615832) (lf 59926403915789) (lf 59926403915789)) (node (lf 16577650887) (lf 1062924286098661384) (lf 16577650887) (lf 16577650887)) (node (lf 16980598971) (lf 738667307924226060) (lf 16980598971) (lf 16980598971))) (node (node (lf 1006739467) (lf 107214598111286) (lf 1062947375842558002) (lf 1006739467)) (node (lf 2039977) (lf 1117012562409111580) (lf 2039977) (lf 2039977)) (node (lf 106994141370981130044981282) (lf 6375833648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 8707800028486463782924) (lf 3490065) (lf 3490065))) (node (node (lf 116558232961156) (lf 113254932381712) (lf 9002920943954426413126) (lf 116558232961156)) (node (lf 40136939708425) (lf 9297942734051098345516) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 6567671468958578475016) (lf 15638257833) (lf 15638257833)) (node (lf 3293511) (lf 9002893894868871446548) (lf 3293511) (lf 3293511))) (node (node (lf 127005875364007) (lf 138546787385360) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395977) (lf 1135009369000837178) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 1044909887320358920) (lf 16577880275) (lf 16577880275)) (node (lf 3375481) (lf 990882084149493796) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 13087014940) (lf 8707908131370195288106) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 1116985074618007580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003542139083) (lf 1062926485121916940) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 7674593209172499939340) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 24740957921293) (lf 10939531336) (lf 9003056040948131495986) (lf 24740957921293)) (node (lf 4094124061) (lf 783718698971414568) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 108858027065404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 7453223277486374420500) (lf 3440927) (lf 3440927))) (node (node (lf 6107144219) (lf 1134999473395925008) (lf 9003002010946742485066) (lf 6107144219)) (node (lf 99740291233317385788735498) (lf 94564443062316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 666607515668217864) (lf 16040943787) (lf 16040943787)) (node (lf 3178833) (lf 9002947938064399990804) (lf 3178833) (lf 3178833))) (node (node (lf 57727649128457) (lf 819747494782369816) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020455122562727954) (lf 116554675683400) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641320661) (lf 1044909887320457224) (lf 136905641320661) (lf 136905641320661)) (node (lf 10938941456) (lf 7674755351953225105444) (lf 10938941456) (lf 10938941456)))) (node (node (node (lf 13221568645) (lf 1116985074618007587) (lf 909834881834975280) (lf 13221568645)) (node (lf 133603213631667) (lf 95662612267036) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555767837) (lf 1062930883168428052) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 909804095509233676) (lf 2056431) (lf 2056431))) (node (node (lf 3154255887) (lf 1117009268907638868) (lf 990906273405468732) (lf 3154255887)) (node (lf 1614019) (lf 9150422822457658785832) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 936857580520210502) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 9002776801278559600660) (lf 3244331) (lf 3244331))) (node (node (lf 188431) (lf 1116988373152940048) (lf 9003074078436385194076) (lf 188431)) (node (lf 59928551710733) (lf 9150404811357684154414) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484325) (lf 7305649318299359805448) (lf 16980484325) (lf 16980484325)) (node (lf 3178845) (lf 8707610890496253411364) (lf 3178845) (lf 3178845))) (node (node (lf 90068884532266470469812234) (lf 981879282806915096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995624981) (lf 1135026961187029068) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 8117477194329896861704) (lf 8121147447) (lf 8121147447)) (node (lf 113262784528400) (lf 8707854084876131860516) (lf 113262784528400) (lf 113262784528400)))) (node (node (node (lf 13745036271623) (lf 981891932693938220) (lf 1098989367538040880) (lf 13745036271623)) (node (lf 7852040213) (lf 6443040796) (lf 7852040213) (lf 7852040213)) (node (lf 16913244372) (lf 882796792805621798) (lf 16913244372) (lf 16913244372)) (node (lf 3350935) (lf 7674728317161321299980) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 100059182202896) (lf 9002902928456405270596) (lf 12013707411)) (node (lf 1630279) (lf 963862685677174824) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1098992666073096272) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 9002812830075578630164) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565637) (lf 138546787188752) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912858300615) (lf 1135002771931267118) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040960209) (lf 8560036922513145774088) (lf 16040960209) (lf 16040960209)) (node (lf 3178857) (lf 1062939679261065252) (lf 3178857) (lf 3178857))) (node (node (lf 26941055131661) (lf 5100863512) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832804037) (lf 1117012562409160794) (lf 14832804037) (lf 14832804037)) (node (lf 136905775554793) (lf 9003074032256896827400) (lf 136905775554793) (lf 136905775554793)) (node (lf 107214597963800) (lf 1098969576328527910) (lf 107214597963800) (lf 107214597963800))))) (node (node (node (node (lf 1138821) (lf 94568939094044) (lf 9003074048749571244070) (lf 1138821)) (node (lf 130303739125925) (lf 138546787385368) (lf 130303739125925) (lf 130303739125925)) (node (lf 16644751572) (lf 747674510333100044) (lf 16644751572) (lf 16644751572)) (node (lf 16846250171) (lf 7305649320498383061004) (lf 16846250171) (lf 16846250171))) (node (node (lf 5033385995) (lf 981891933365026870) (lf 8707746006181656166450) (lf 5033385995)) (node (lf 94902964506261946789871642) (lf 1135043453861691420) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876163) (lf 114355585286192) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 8560280119092047478796) (lf 3424537) (lf 3424537))) (node (node (lf 3691192343) (lf 136347495137296) (lf 9002956972751445442630) (lf 3691192343)) (node (lf 57729796874309) (lf 9150404810258172526636) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425576) (lf 7453115184498247565320) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162443) (lf 8560181044298291658772) (lf 3162443) (lf 3162443))) (node (node (lf 8486322021408760414342) (lf 95660598853656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396644407632502292552) (lf 963872581281824826) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16309182643) (lf 7305712368694143107080) (lf 16309182643) (lf 16309182643)) (node (lf 3506553) (lf 7305793448880598712356) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409359877) (lf 774711505823563816) (lf 990889780730806320) (lf 1409359877)) (node (lf 15973343402) (lf 837764092583575580) (lf 15973343402) (lf 15973343402)) (node (lf 137453719216338) (lf 765693306889125908) (lf 137453719216338) (lf 137453719216338)) (node (lf 1139548161054703836) (lf 9002758782482003574796) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 80999653353768227677749252) (lf 113262784528460) (lf 945863679390810172) (lf 80999653353768227677749252)) (node (lf 68723570860061) (lf 783718700582027304) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 120952655151164) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 8560027921910960783380) (lf 3195173) (lf 3195173))) (node (node (lf 33537050976269) (lf 94562832187408) (lf 8560235120479169036368) (lf 33537050976269)) (node (lf 981897982089117834) (lf 9150512896649229615148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 7674512142180183867400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293521) (lf 9002956945263654748180) (lf 3293521) (lf 3293521))) (node (node (lf 128104447402149) (lf 954855485616750616) (lf 128104447402149) (lf 128104447402149)) (node (lf 118211795902611) (lf 138546787385416) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641205973) (lf 7453367386077380771848) (lf 136905641205973) (lf 136905641205973)) (node (lf 92369915805712) (lf 8707773020082839044132) (lf 92369915805712) (lf 92369915805712)))) (node (node (node (lf 11074183301) (lf 1135014319756378152) (lf 1044942872669356080) (lf 11074183301)) (node (lf 1089971177395601554) (lf 837769590141796380) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718556749) (lf 882795693293994020) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067553) (lf 1062926485121531916) (lf 8658067553) (lf 8658067553))) (node (node (lf 26939175854089) (lf 119853210615843) (lf 1044950569250865212) (lf 26939175854089)) (node (lf 1613893) (lf 92365419773992) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1062958370959122502) (lf 16443547813) (lf 16443547813)) (node (lf 3506479) (lf 909808493555744788) (lf 3506479) (lf 3506479))) (node (node (lf 319523) (lf 954863182198259728) (lf 319523) (lf 319523)) (node (lf 59929625501773) (lf 1135002771931070510) (lf 59929625501773) (lf 59929625501773)) (node (lf 1957999) (lf 8117306057544056471560) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 7231889378995314442276) (lf 3375457) (lf 3375457))) (node (node (lf 102815948431499) (lf 95662612267032) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045637) (lf 954876377143345230) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 8560226073697495678984) (lf 16712130775) (lf 16712130775)) (node (lf 13087014928) (lf 9003074047650059616292) (lf 13087014928) (lf 13087014928)))) (node (node (node (lf 40134926082057) (lf 1135001675037114412) (lf 1062963868517138480) (lf 40134926082057)) (node (lf 1499191) (lf 116553870311452) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 990883183862710310) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 9002893890470824935436) (lf 3293449) (lf 3293449))) (node (node (lf 1946329107) (lf 113254932348944) (lf 9002920942854914785348) (lf 1946329107)) (node (lf 98530627489893313900199942) (lf 9298140890235679752232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 1098993765584724050) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 936830091722719252) (lf 3350935) (lf 3350935))) (node (node (lf 1026913085091496068) (lf 6443073552) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1071971074416656582) (lf 1135007169977581622) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 15973843176) (lf 765686707470549000) (lf 15973843176) (lf 15973843176)) (node (lf 3342697) (lf 7305712384087305895972) (lf 3342697) (lf 3342697))) (node (node (lf 59926403964965) (lf 116553870311448) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295802005) (lf 666607518017028104) (lf 14295802005) (lf 14295802005)) (node (lf 2040055) (lf 666609714691473420) (lf 2040055) (lf 2040055)) (node (lf 10939367448) (lf 1062940778772791334) (lf 10939367448) (lf 10939367448))))) (node (node (node (node (lf 1138823) (lf 102265520603164) (lf 1044928579018031146) (lf 1138823)) (node (lf 129753983303844) (lf 819747494782369820) (lf 129753983303844) (lf 129753983303844)) (node (lf 2031828) (lf 76972189777932) (lf 2031828) (lf 2031828)) (node (lf 68727329366109) (lf 8117306059743079727116) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624500363) (lf 107214866546746) (lf 8117477217419641045042) (lf 13624500363)) (node (lf 94905178124557991190806554) (lf 774711499716657192) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892547) (lf 129749620613168) (lf 1892547) (lf 1892547)) (node (lf 3244315) (lf 9003056020057410568204) (lf 3244315) (lf 3244315))) (node (node (lf 1261021641035644936) (lf 819747494782369808) (lf 8117504252211544850506) (lf 1261021641035644936)) (node (lf 12101532530700077023240) (lf 94563100852268) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7315742763) (lf 8559919828922833928200) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 7748542319452104507412) (lf 3293515) (lf 3293515))) (node (node (lf 22542605918217) (lf 113254932381720) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644407632502259728) (lf 116553870311496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121131123) (lf 8707664918298619166728) (lf 8121131123) (lf 8121131123)) (node (lf 3416479) (lf 8117450188125295378468) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 878304193193394216) (lf 107756703416368) (lf 2483134469)) (node (lf 26941189333009) (lf 954857684640038940) (lf 26941189333009) (lf 26941189333009)) (node (lf 53332555817037) (lf 81370236289044) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104597410012) (lf 7674611223571009454092) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 81000834017453136196747268) (lf 13087014988) (lf 1098986069003108412) (lf 81000834017453136196747268)) (node (lf 68723570745373) (lf 819747496258879528) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 909834883244310596) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 747678906030800916) (lf 3326245) (lf 3326245))) (node (node (lf 10478020865789331144716) (lf 963864884028997648) (lf 8707854109065387671632) (lf 10478020865789331144716)) (node (lf 51132727140427) (lf 981879283209945132) (lf 51132727140427) (lf 51132727140427)) (node (lf 13429788191944845590604) (lf 8707529810309797806088) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227987) (lf 9003056024455457079316) (lf 3227987) (lf 3227987))) (node (node (lf 11342749833) (lf 783720896249823256) (lf 11342749833) (lf 11342749833)) (node (lf 8929206034056162730178) (lf 1117005965339246668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863572) (lf 8560172030501967134728) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 95668450738192) (lf 8560226089090658467876) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 1105927) (lf 837764099630121004) (lf 990900775847247920) (lf 1105927)) (node (lf 4094058517) (lf 963870381587218460) (lf 4094058517) (lf 4094058517)) (node (lf 105181121531399715726983244) (lf 945846088077295652) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3195139) (lf 891789696731414540) (lf 3195139) (lf 3195139))) (node (node (lf 44533509398537) (lf 136352529055840) (lf 1098999263142838332) (lf 44533509398537)) (node (lf 97926681115941660810297348) (lf 981877083783921704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 990902975072010314) (lf 7047274567) (lf 7047274567)) (node (lf 3326257) (lf 1044916484390125588) (lf 3326257) (lf 3326257))) (node (node (lf 1368227) (lf 102261024309264) (lf 1368227) (lf 1368227)) (node (lf 51132458639373) (lf 1116988373153185838) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958095) (lf 6272640657369000624136) (lf 1958095) (lf 1958095)) (node (lf 3514795) (lf 90163980402724) (lf 3514795) (lf 3514795))) (node (node (lf 6862972516324592599178) (lf 1116988373152940056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832804051) (lf 1135020364117311566) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 8560235080896750436360) (lf 16577781943) (lf 16577781943)) (node (lf 13086457880) (lf 801731996492890150) (lf 13086457880) (lf 13086457880)))) (node (node (node (lf 79791760605869320014209028) (lf 927837191689322542) (lf 1098993765584617520) (lf 79791760605869320014209028)) (node (lf 11437512784544503480342) (lf 138546787221532) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12987084341976450695248) (lf 93464864096298) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3244301) (lf 9002902897670079692812) (lf 3244301) (lf 3244301))) (node (node (lf 5704458261) (lf 136347495104528) (lf 9002947964452679057476) (lf 5704458261)) (node (lf 127008023109831) (lf 6715398563727063498796) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500509225) (lf 1062977062656868447) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227973) (lf 1062930883168141332) (lf 3227973) (lf 3227973))) (node (node (lf 88859811084653856798556166) (lf 1117005965339246608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130855776895174) (lf 927841585239539766) (lf 130855776895174) (lf 130855776895174)) (node (lf 1990771) (lf 801715503818473480) (lf 1990771) (lf 1990771)) (node (lf 3260781) (lf 8560090981101837107236) (lf 3260781) (lf 3260781))) (node (node (lf 33538393350181) (lf 954876376337989656) (lf 33538393350181) (lf 33538393350181)) (node (lf 134705007206549) (lf 74773166424072) (lf 134705007206549) (lf 134705007206549)) (node (lf 2040041) (lf 7674512144379207122956) (lf 2040041) (lf 2040041)) (node (lf 116561319460888) (lf 8560172046994641551398) (lf 116561319460888) (lf 116561319460888)))))) (node (node (node (node (node (lf 155653) (lf 136350381572120) (lf 7674755353052736733222) (lf 155653)) (node (lf 59926672416781) (lf 1117009263874179096) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856248573974) (lf 945830694914506760) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 9002677717688710758412) (lf 16980599027) (lf 16980599027))) (node (node (lf 11275411590) (lf 1116999921649516590) (lf 1099005860212703280) (lf 11275411590)) (node (lf 1499305) (lf 1135023662652096540) (lf 1499305) (lf 1499305)) (node (lf 876647) (lf 990885382885965866) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 9002920912068589207564) (lf 3408145) (lf 3408145))) (node (node (lf 116558232961156) (lf 100059182235664) (lf 9003056050843736145988) (lf 116558232961156)) (node (lf 1035945575395639430) (lf 7895990184446622285868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757367775272) (lf 6124949611188743929864) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3211591) (lf 8117450179329202356244) (lf 3211591) (lf 3211591))) (node (node (lf 127005338443943) (lf 119853210615824) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412361) (lf 954865381221662778) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 936823494652854280) (lf 16846332147) (lf 16846332147)) (node (lf 3178869) (lf 909817289648865316) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1335435) (lf 6442737692) (lf 1062942977796046890) (lf 1335435)) (node (lf 26941189349415) (lf 963862685005709340) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825607806998102042) (lf 945832893937762316) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658288700) (lf 747674507178983436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 42334217674763) (lf 113262784528456) (lf 8560280139982768406578) (lf 42334217674763)) (node (lf 16778748074) (lf 774711501327269928) (lf 16778748074) (lf 16778748074)) (node (lf 1990851) (lf 990889780932476978) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 738671706776043540) (lf 3490077) (lf 3490077))) (node (node (lf 1946378259) (lf 954855485616750608) (lf 9002956974950468698186) (lf 1946378259)) (node (lf 99739700883462732043010058) (lf 927836086473424940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726091) (lf 6272559592575707807752) (lf 15906726091) (lf 15906726091)) (node (lf 3440975) (lf 7748569341049868779540) (lf 3440975) (lf 3440975))) (node (node (lf 26940786647049) (lf 138546786828312) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438020456222141603906) (lf 954876376337989704) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389566549) (lf 936823494652952584) (lf 8389566549) (lf 8389566549)) (node (lf 3408255) (lf 8117459195324550135844) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9463472261) (lf 963877533915988008) (lf 129749620326448) (lf 9463472261)) (node (lf 1369121227708629008) (lf 1135001672419213340) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 68725718605853) (lf 945837291984273428) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 801717702841729036) (lf 974943) (lf 974943))) (node (node (lf 11543879818) (lf 1117005970372755534) (lf 1044946171204288572) (lf 11543879818)) (node (lf 581699) (lf 837761894768394280) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1062957271447494724) (lf 16443580645) (lf 16443580645)) (node (lf 3424553) (lf 765693304540315668) (lf 3424553) (lf 3424553))) (node (node (lf 221207) (lf 95662612267024) (lf 9003056058540317540434) (lf 221207)) (node (lf 42336231399437) (lf 9298276000423524368428) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944442740780) (lf 6567779555349635563528) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3424599) (lf 7674593222366639472676) (lf 3424599) (lf 3424599))) (node (node (lf 1400875) (lf 927836086473162776) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 981902372551442508) (lf 1744981) (lf 1744981)) (node (lf 8121147507) (lf 8560181037701221892104) (lf 8121147507) (lf 8121147507)) (node (lf 10939334672) (lf 8707809048879858073636) (lf 10939334672) (lf 10939334672)))) (node (node (node (lf 13355786375) (lf 107213927055404) (lf 990902974870536240) (lf 13355786375)) (node (lf 4093943829) (lf 102259413696540) (lf 4093943829) (lf 4093943829)) (node (lf 138553297944788) (lf 765703202493775910) (lf 138553297944788) (lf 138553297944788)) (node (lf 3293443) (lf 1098955282677465100) (lf 3293443) (lf 3293443))) (node (node (lf 1812111379) (lf 92361661284368) (lf 8117459212916736180292) (lf 1812111379)) (node (lf 125357547602052) (lf 9150512894450206359592) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 990906273606893648) (lf 15638257863) (lf 15638257863)) (node (lf 3408183) (lf 7305712375291212873748) (lf 3408183) (lf 3408183))) (node (node (lf 88255274378863047984037892) (lf 119852807815184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535523139655) (lf 9298086850338686091310) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 7674593206973476683784) (lf 16040911023) (lf 16040911023)) (node (lf 3260771) (lf 945846087204601892) (lf 3260771) (lf 3260771))) (node (node (lf 1417261) (lf 102259682131992) (lf 1417261) (lf 1417261)) (node (lf 134705007206611) (lf 981902372954128470) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693419988264583272) (lf 9003001974662858768392) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 95668450738200) (lf 990883183661023270) (lf 95668450738200) (lf 95668450738200))))) (node (node (node (node (lf 155659) (lf 138551552344088) (lf 8707854085975643488294) (lf 155659)) (node (lf 59927477723149) (lf 1117012562409111576) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116164807) (lf 1098953083654496264) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 6567779557548658819084) (lf 16846315739) (lf 16846315739))) (node (node (lf 2885787659) (lf 107214598144054) (lf 1098976173398392882) (lf 2885787659)) (node (lf 16644489384) (lf 1135026961187029020) (lf 16644489384) (lf 16644489384)) (node (lf 1892581) (lf 107758515421232) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 9002947933666353479692) (lf 3326229) (lf 3326229))) (node (node (lf 14228299908) (lf 116553869918224) (lf 8117504250012521594950) (lf 14228299908)) (node (lf 57729796874311) (lf 819749695013699628) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016101) (lf 630578718649188360) (lf 16712016101) (lf 16712016101)) (node (lf 3342663) (lf 7453376399873705295892) (lf 3342663) (lf 3342663))) (node (node (lf 6715398561535624495238) (lf 1135043453861691408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388905489) (lf 102261024456762) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 1062924286098276360) (lf 16577880243) (lf 16577880243)) (node (lf 3408249) (lf 1044925280483246116) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 136352529055772) (lf 97860561813552) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 1134999473395925020) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855819) (lf 1098955282677751820) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 8117315066942334484492) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 42333143965709) (lf 13087014984) (lf 891820483057057852) (lf 42333143965709)) (node (lf 8389107771) (lf 783718699239850024) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 111057050353724) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 7674584206371291693076) (lf 3490079) (lf 3490079))) (node (node (lf 3959644179) (lf 783720896249823248) (lf 8707908148962381332554) (lf 3959644179)) (node (lf 129207314800843) (lf 1116987273641558060) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 7231790284410349322248) (lf 16846250187) (lf 16846250187)) (node (lf 3211601) (lf 8117513229723985657876) (lf 3211601) (lf 3211601))) (node (node (lf 10920940892388331929608) (lf 837761893560287256) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 102158438020456222074355730) (lf 117654187327560) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664576213) (lf 1062924286098374664) (lf 139104664576213) (lf 139104664576213)) (node (lf 13086425104) (lf 7748542328248197529636) (lf 13086425104) (lf 13086425104)))) (node (node (node (lf 10000375941) (lf 1116985077504344104) (lf 936856480001851440) (lf 10000375941)) (node (lf 133603213598867) (lf 927837185984806940) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057741) (lf 1098959680724262932) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023663) (lf 936825693676109836) (lf 2023663) (lf 2023663))) (node (node (lf 5301739535) (lf 1135023667417153620) (lf 1044949469739221052) (lf 5301739535)) (node (lf 1630403) (lf 92364077596712) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 945864779774967878) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 801722100888240148) (lf 3309867) (lf 3309867))) (node (node (lf 778263) (lf 1135002771930857488) (lf 778263) (lf 778263)) (node (lf 51132727140421) (lf 9297978763947629002798) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676909) (lf 7453223270889304653832) (lf 15906676909) (lf 15906676909)) (node (lf 3244381) (lf 9002758795676143108132) (lf 3244381) (lf 3244381))) (node (node (lf 102816082665643) (lf 94564442800152) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158341) (lf 136347495694412) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 9002920909869565952008) (lf 7986667575) (lf 7986667575)) (node (lf 117660831105040) (lf 9003001990056021557284) (lf 117660831105040) (lf 117660831105040)))) (node (node (node (lf 22541666230281) (lf 94568939520044) (lf 945870276460675120) (lf 22541666230281)) (node (lf 1387141673934684180) (lf 136347495497756) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 794719) (lf 909818390569893926) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 8117450174931155845132) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 102258473893904) (lf 8117477227315245695044) (lf 14161191059)) (node (lf 47834058006599) (lf 9298122875837170237480) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 990907373118521426) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 882786895388966932) (lf 3359035) (lf 3359035))) (node (node (lf 774711505958748292) (lf 113254932774928) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131405666967755) (lf 9298276001523035996206) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040927441) (lf 8707610875103090622472) (lf 16040927441) (lf 16040927441)) (node (lf 3211625) (lf 1098968476816900132) (lf 3211625) (lf 3211625))) (node (node (lf 59926672416811) (lf 116553870278680) (lf 59926672416811) (lf 59926672416811)) (node (lf 16443482325) (lf 1135026961187078234) (lf 16443482325) (lf 16443482325)) (node (lf 16712130805) (lf 6051198665889813790732) (lf 16712130805) (lf 16712130805)) (node (lf 107214866432024) (lf 801731997163995174) (lf 107214866432024) (lf 107214866432024))))) (node (node (node (node (lf 1204357) (lf 95668450738204) (lf 93462515286058) (lf 1204357)) (node (lf 130303739125901) (lf 1135043453861691416) (lf 130303739125901) (lf 130303739125901)) (node (lf 1753300) (lf 765688908842614796) (lf 1753300) (lf 1753300)) (node (lf 16846119099) (lf 7453223273088327909388) (lf 16846119099) (lf 16846119099))) (node (node (lf 5033517067) (lf 107214598307894) (lf 9002893911361545863218) (lf 5033517067)) (node (lf 94905178124558541550665770) (lf 6420241649148895789096) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876131) (lf 115455096930352) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 8707854071681992327180) (lf 3473689) (lf 3473689))) (node (node (lf 5838675991) (lf 138546786828304) (lf 8560280150977884684358) (lf 5838675991)) (node (lf 44535120437257) (lf 9297978762848117375020) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 7674476113383164837896) (lf 1925227) (lf 1925227)) (node (lf 3195211) (lf 8707754996888236507156) (lf 3195211) (lf 3195211))) (node (node (lf 8486322024707295297670) (lf 100059182235672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553310987325458780586000) (lf 1116994970223116346) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056519836713138) (lf 7748434226463977652232) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3187075) (lf 7453367401470543560740) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 878296496611885096) (lf 1044932977064558640) (lf 2483101701)) (node (lf 15973343398) (lf 94562832187420) (lf 15973343398) (lf 15973343398)) (node (lf 137453719216330) (lf 81370236190740) (lf 137453719216330) (lf 137453719216330)) (node (lf 139105000128748) (lf 765688905688498188) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 81000833945388945089052676) (lf 116553870311459) (lf 990899676335603772) (lf 81000833945388945089052676)) (node (lf 4094009373) (lf 9150368779262130241576) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 129749620613180) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 8707601874500905631764) (lf 3227941) (lf 3227941))) (node (node (lf 51129237020685) (lf 94563100622864) (lf 8707809073069113884752) (lf 51129237020685)) (node (lf 1053955576127045770) (lf 9298086849239174463532) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 7748299118475156291592) (lf 1941613) (lf 1941613)) (node (lf 3342673) (lf 8560280123490093989908) (lf 3342673) (lf 3342673))) (node (node (lf 11342766217) (lf 92365419511832) (lf 11342766217) (lf 11342766217)) (node (lf 133605361361107) (lf 1135043453861691464) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 7674728314962298044424) (lf 139104664461525) (lf 139104664461525)) (node (lf 107213658325008) (lf 9002920925262728740900) (lf 107213658325008) (lf 107213658325008)))) (node (node (node (lf 13221666949) (lf 783720904101576748) (lf 1062957271447273520) (lf 13221666949)) (node (lf 1089973376418857106) (lf 100060390408220) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995575837) (lf 891802892548751396) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034785) (lf 1098955282677366796) (lf 8658034785) (lf 8658034785))) (node (node (lf 26939175837705) (lf 119857706958938) (lf 1098993765584617532) (lf 26939175837705)) (node (lf 46734412161093) (lf 1116985074618269736) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1098987168514957382) (lf 15369543845) (lf 15369543845)) (node (lf 3178801) (lf 936830091722620948) (lf 3178801) (lf 3178801))) (node (node (lf 352291) (lf 100062001020944) (lf 352291) (lf 352291)) (node (lf 51132727140365) (lf 927837185985052718) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 8560027915313891016712) (lf 7449731119) (lf 7449731119)) (node (lf 3408225) (lf 8560054952304818077732) (lf 3408225) (lf 3408225))) (node (node (lf 129205167038635) (lf 927837185984806936) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995510293) (lf 963883576398102606) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 8707800026287440527368) (lf 16577880279) (lf 16577880279)) (node (lf 136352529055760) (lf 765703200144965670) (lf 136352529055760) (lf 136352529055760)))) (node (node (node (lf 79790579942186610048679940) (lf 1135014320024813612) (lf 1098992666072973360) (lf 79790579942186610048679940)) (node (lf 11437260579116744491030) (lf 119852807847964) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12987084341976450695248) (lf 1044926379995160614) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326217) (lf 8117459182130410602508) (lf 3326217) (lf 3326217))) (node (node (lf 1946361877) (lf 116553869885456) (lf 8117504248913009967172) (lf 1946361877)) (node (lf 98531217785703672605851654) (lf 1116985074618466344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1044956066809110620) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 945837291111677972) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 136347495530512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114363102478534) (lf 100062001201206) (lf 114363102478534) (lf 114363102478534)) (node (lf 15973843152) (lf 8117333079141820743688) (lf 15973843152) (lf 15973843152)) (node (lf 3178861) (lf 7453286336677250744356) (lf 3178861) (lf 3178861))) (node (node (lf 33538124898317) (lf 6443073560) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443416725) (lf 738665112055087112) (lf 16443416725) (lf 16443416725)) (node (lf 16712114409) (lf 7231790286609372577804) (lf 16712114409) (lf 16712114409)) (node (lf 13086851096) (lf 7453367402570055188518) (lf 13086851096) (lf 13086851096))))) (node (node (node (node (lf 1204359) (lf 10939367452) (lf 1062942977795948586) (lf 1204359)) (node (lf 1062944631225090188) (lf 837761893560287260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794139) (lf 882782499154460684) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 8560027917512914272268) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1155085) (lf 107214866579514) (lf 8707773027779420438578) (lf 1155085)) (node (lf 138001260109995) (lf 774711499985092648) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 134148203995184) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 9003074034455920082956) (lf 3375389) (lf 3375389))) (node (node (lf 1261021641035644936) (lf 837761893560287248) (lf 8560226109981379395658) (lf 1261021641035644936)) (node (lf 12101532530700077006856) (lf 927836086473392172) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8255266891) (lf 8707493781512778776584) (lf 8255266891) (lf 8255266891)) (node (lf 3342667) (lf 8117477200926966628372) (lf 3342667) (lf 3342667))) (node (node (lf 57727112241189) (lf 116553869918232) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712334) (lf 117653516157000) (lf 1712334) (lf 1712334)) (node (lf 68727597867093) (lf 9002812823478508863496) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506557) (lf 8560172045895129923620) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630618117) (lf 92369916067880) (lf 111055640952880) (lf 4630618117)) (node (lf 26941055115281) (lf 963864884028997660) (lf 26941055115281) (lf 26941055115281)) (node (lf 68725987057755) (lf 882786897200971796) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 8117333081340843999244) (lf 1056887) (lf 1056887))) (node (node (lf 81000834017453136398098436) (lf 136352529055820) (lf 1044943972181000252) (lf 81000834017453136398098436)) (node (lf 516155) (lf 7896026211044618059816) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 936856481008582724) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 7231871355800711905300) (lf 3162407) (lf 3162407))) (node (node (lf 10478164980977407000588) (lf 94564442800144) (lf 9003002014245277368400) (lf 10478164980977407000588)) (node (lf 59928820162635) (lf 9150566939844758159404) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429788191944845590572) (lf 9002677715489687502856) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277139) (lf 9003074038853966594068) (lf 3277139) (lf 3277139))) (node (node (lf 15637749925) (lf 819749693805658136) (lf 15637749925) (lf 15637749925)) (node (lf 8043744303020015894674) (lf 1135020364117164108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004498644) (lf 8707745983091911983112) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 100066497314832) (lf 8707800041680603316260) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 2617319431) (lf 878304193461829676) (lf 1044943972181000240) (lf 2617319431)) (node (lf 7852236851) (lf 981884780365135900) (lf 7852236851) (lf 7852236851)) (node (lf 105180088500219139439820828) (lf 990882084351082532) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3219847) (lf 936825693676208140) (lf 3219847) (lf 3219847))) (node (node (lf 10035389073414974177288) (lf 138549404860512) (lf 1062977062656868412) (lf 10035389073414974177288)) (node (lf 97926681115943859833552900) (lf 92365419806760) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1044946171204460618) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 1062930883168043028) (lf 3375413) (lf 3375413))) (node (node (lf 1400995) (lf 1116994970222805008) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 1135002771931103278) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958063) (lf 747672308155727880) (lf 1958063) (lf 1958063)) (node (lf 3539297) (lf 882795691481890852) (lf 3539297) (lf 3539297))) (node (node (lf 8633913991695816810658) (lf 1135002771930857496) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14295916741) (lf 9298276019115222040654) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 8707809033486695284744) (lf 16577650871) (lf 16577650871)) (node (lf 107213658325016) (lf 91263492030502) (lf 107213658325016) (lf 107213658325016)))) (node (node (node (lf 92368171745412) (lf 981891932828155950) (lf 1044956066809086000) (lf 92368171745412)) (node (lf 12282388647) (lf 113256140750876) (lf 12282388647) (lf 12282388647)) (node (lf 1585337444088922192) (lf 882798991828877354) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3260685) (lf 7674755338759085572108) (lf 3260685) (lf 3260685))) (node (node (lf 1946329093) (lf 138546786795536) (lf 8117513256112264724548) (lf 1946329093)) (node (lf 118211393151111) (lf 783720897994670124) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196222757368004680) (lf 1099005860212703327) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260741) (lf 1098959680723976212) (lf 3260741) (lf 3260741))) (node (node (lf 88859811120682653817520134) (lf 1135020364117164048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 963870382258569270) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 74770817613832) (lf 7852679251) (lf 7852679251)) (node (lf 3309933) (lf 8707664933691781955620) (lf 3309933) (lf 3309933))) (node (node (lf 26941055082509) (lf 113256140750872) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470204565) (lf 882780300131205128) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 7748299120674179547148) (lf 2056315) (lf 2056315)) (node (lf 117658683621400) (lf 8707745999584586399782) (lf 117658683621400) (lf 117658683621400)))))) (node (node (node (node (node (lf 548869) (lf 136352529055768) (lf 9002920926362240368678) (lf 548869)) (node (lf 33538124849165) (lf 1135023662652096536) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134471) (lf 990866691188293640) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 6125057699778824273932) (lf 16980599019) (lf 16980599019))) (node (node (lf 11275411588) (lf 1135002774548742190) (lf 1099008059235991600) (lf 11275411588)) (node (lf 2039991) (lf 117654187327516) (lf 2039991) (lf 2039991)) (node (lf 942183) (lf 1062942977796333610) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 8117504218126684389388) (lf 3440913) (lf 3440913))) (node (node (lf 14228299922) (lf 4832067600) (lf 9003074065242245660740) (lf 14228299922)) (node (lf 44535120453701) (lf 783720899605282860) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757233557544) (lf 6272523563778688778248) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3227975) (lf 8560172037099036901396) (lf 3227975) (lf 3227975))) (node (node (lf 127005875314855) (lf 1135026961187029008) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523123217) (lf 102261024423994) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 945830694041813000) (lf 16443662547) (lf 16443662547)) (node (lf 3277173) (lf 936838887815741476) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1597579) (lf 10939531292) (lf 8707746001783609655338) (lf 1597579)) (node (lf 26941189349391) (lf 981877083783626780) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510733439179) (lf 990868890211549196) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 747674507984289804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944059559941) (lf 116553870278691) (lf 8707854092572713254962) (lf 15944059559941)) (node (lf 137451504287914) (lf 9150359772062875484200) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990819) (lf 1098976173398679602) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 7231862348601457147924) (lf 3522845) (lf 3522845))) (node (node (lf 1946378251) (lf 92365419511824) (lf 8560280153176907939914) (lf 1946378251)) (node (lf 99740291179273090748661770) (lf 954857684640301100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 666607514862911496) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 8117504222524730900500) (lf 3457359) (lf 3457359))) (node (node (lf 57727649128485) (lf 774711497837576216) (lf 57727649128485) (lf 57727649128485)) (node (lf 102157552558725185994768402) (lf 113256140750920) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389332) (lf 945830694041911304) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3441023) (lf 8560181053094384680996) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000343173) (lf 981891932425502760) (lf 134148203708464) (lf 10000343173)) (node (lf 1466419) (lf 819750793317302300) (lf 1466419) (lf 1466419)) (node (lf 53332555767885) (lf 990873288258060308) (lf 53332555767885) (lf 53332555767885)) (node (lf 115457138689183988937637950) (lf 76969840869388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 94567463469188) (lf 1135020368882270286) (lf 1062960569982206012) (lf 94567463469188)) (node (lf 614467) (lf 8043618178033072422952) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1098986069003329604) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 7231889370199221420052) (lf 3162411) (lf 3162411))) (node (node (lf 221199) (lf 954858784151683088) (lf 9003074072938827055186) (lf 221199)) (node (lf 59929625469003) (lf 7822239238048180518958) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980484331) (lf 738665109706276872) (lf 16980484331) (lf 16980484331)) (node (lf 3539287) (lf 8117315080136474017828) (lf 3539287) (lf 3539287))) (node (node (lf 32438747504683) (lf 954857684640038936) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 117654187327564) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 9002902895471056437256) (lf 8121147495) (lf 8121147495)) (node (lf 13086818320) (lf 9002956954059747770404) (lf 13086818320) (lf 13086818320)))) (node (node (node (lf 13356032135) (lf 927836092177694764) (lf 1044946171204288560) (lf 13356032135)) (node (lf 7852236837) (lf 102259682131996) (lf 7852236837) (lf 7852236837)) (node (lf 14832845012) (lf 801731999512805414) (lf 14832845012) (lf 14832845012)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163))) (node (node (lf 5570207763) (lf 94560952975376) (lf 8560181070686570725444) (lf 5570207763)) (node (lf 1026937276495052932) (lf 954855486422417448) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 1044949469739343952) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 8117369114535909539860) (lf 3424567) (lf 3424567))) (node (node (lf 95119098552453) (lf 6443040784) (lf 95119098552453) (lf 95119098552453)) (node (lf 100949364644900102929465358) (lf 9150539919346505515054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 7748380183268449107976) (lf 16040714415) (lf 16040714415)) (node (lf 3309923) (lf 990882084149395492) (lf 3309923) (lf 3309923))) (node (node (lf 26941055131685) (lf 102261024309272) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330785941) (lf 1117010363385905238) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693423836756623464) (lf 8707908112678497615880) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 95662008287256) (lf 1044926379994775590) (lf 95662008287256) (lf 95662008287256))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369915805724) (lf 8707908129171172032550) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 1135026961187029016) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 135254360342726) (lf 666609717040283660) (lf 135254360342726) (lf 135254360342726)) (node (lf 16846315707) (lf 738667308729532428) (lf 16846315707) (lf 16846315707))) (node (node (lf 5033271307) (lf 927848737836482614) (lf 8117450195821876772914) (lf 5033271307)) (node (lf 1531963) (lf 136347495694364) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 108858027065392) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 8560235083095773691916) (lf 3375385) (lf 3375385))) (node (node (lf 1677910035) (lf 119852807454736) (lf 8560226107782356140102) (lf 1677910035)) (node (lf 44535120453641) (lf 819749695282135084) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241449) (lf 7231754255613330292744) (lf 15638241449) (lf 15638241449)) (node (lf 3424585) (lf 7674737328758622568468) (lf 3424585) (lf 3424585))) (node (node (lf 8486322024707362447522) (lf 92361661317144) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750395921) (lf 1116994970222952506) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315731) (lf 1098953083654111240) (lf 16846315731) (lf 16846315731)) (node (lf 3424633) (lf 1062939679261163556) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 138549404860444) (lf 882803388063301680) (lf 1089541)) (node (lf 11745444006) (lf 783720896249823260) (lf 11745444006) (lf 11745444006)) (node (lf 1126020867820241098) (lf 738671709124853780) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067180253) (lf 8560036924712169029644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 42334217707533) (lf 138549404860488) (lf 909834881834975292) (lf 42334217707533)) (node (lf 33539064438813) (lf 7600842277067709333544) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315726437) (lf 114355585286204) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 7748371182666264117268) (lf 3522847) (lf 3522847))) (node (node (lf 85232590957988797898440714) (lf 819749693805658128) (lf 9003056054142271029322) (lf 85232590957988797898440714)) (node (lf 120410416439435) (lf 1135001672419475500) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 7305577260705321746440) (lf 16846250155) (lf 16846250155)) (node (lf 3244369) (lf 8560235087493820203028) (lf 3244369) (lf 3244369))) (node (node (lf 11342766245) (lf 92363808899096) (lf 11342766245) (lf 11342766245)) (node (lf 120410953392339) (lf 119853210615880) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 1098953083654209544) (lf 139104933028069) (lf 139104933028069)) (node (lf 10938974224) (lf 8117477209723059650596) (lf 10938974224) (lf 10938974224)))) (node (node (node (lf 11074117765) (lf 1116985074618228776) (lf 945863679390810160) (lf 11074117765)) (node (lf 837769598262853778) (lf 95663954444316) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555702301) (lf 90166329212964) (lf 53332555702301) (lf 53332555702301)) (node (lf 16779231470) (lf 990868890009862156) (lf 16779231470) (lf 16779231470))) (node (node (lf 5301985295) (lf 117658683703382) (lf 1062963868517138492) (lf 5301985295)) (node (lf 1663171) (lf 927833887450136616) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 990900776048754758) (lf 15906676901) (lf 15906676901)) (node (lf 3326251) (lf 81367887380500) (lf 3326251) (lf 3326251))) (node (node (lf 10551960982613441822734) (lf 100060390408208) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 59928820162629) (lf 837765194645454894) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484269) (lf 7674584199774221926408) (lf 16980484269) (lf 16980484269)) (node (lf 3277149) (lf 765702099828031524) (lf 3277149) (lf 3277149))) (node (node (lf 96218878664843) (lf 1116987273641295896) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734814781461) (lf 138546787385420) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 7748569334452799012872) (lf 16712130803) (lf 16712130803)) (node (lf 119859854393360) (lf 8707908128071660404772) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 40133852274697) (lf 107213927219244) (lf 990906273405468720) (lf 40133852274697)) (node (lf 1387172460931465236) (lf 138546787188764) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 778331) (lf 936839988334166054) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 8560172032700990390284) (lf 3211529) (lf 3211529))) (node (node (lf 14161436819) (lf 4832034832) (lf 8560199085085080240196) (lf 14161436819)) (node (lf 43435608825863) (lf 981877084186689576) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577781927) (lf 1044950569250971730) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 891794094777925652) (lf 3391803) (lf 3391803))) (node (node (lf 1026915284316102818) (lf 116553870311440) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 131405666967751) (lf 100060658991158) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906709713) (lf 9002758780282980319240) (lf 15906709713) (lf 15906709713)) (node (lf 3228009) (lf 801730897652367396) (lf 3228009) (lf 3228009))) (node (node (lf 33538124898341) (lf 136347495497752) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832803989) (lf 1135043453861691488) (lf 14832803989) (lf 14832803989)) (node (lf 16712130793) (lf 666609713886167052) (lf 16712130793) (lf 16712130793)) (node (lf 10939334680) (lf 8560090982201348735014) (lf 10939334680) (lf 10939334680))))) (node (node (node (node (lf 1335429) (lf 107214061027356) (lf 882798990016774186) (lf 1335429)) (node (lf 130303739076749) (lf 774711497837576220) (lf 130303739076749) (lf 130303739076749)) (node (lf 16644751572) (lf 76972189679628) (lf 16644751572) (lf 16644751572)) (node (lf 9298289549712696230074) (lf 7674584201973245181964) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11476770955) (lf 1116999922186387510) (lf 8707755013380910923826) (lf 11476770955)) (node (lf 94905178124558541550665754) (lf 6715389554328785485864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 120952655151152) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 9003001976861882023948) (lf 3490073) (lf 3490073))) (node (node (lf 3691175955) (lf 774711497837576208) (lf 8707854103567829532742) (lf 3691175955)) (node (lf 57729259970569) (lf 837764095133827116) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 7748263089678137262088) (lf 7449976939) (lf 7449976939)) (node (lf 3244363) (lf 9002902902068126203924) (lf 3244363) (lf 3244363))) (node (node (lf 1384489) (lf 4832067608) (lf 1384489) (lf 1384489)) (node (lf 12396576851988690042896) (lf 1135009369001033786) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 8117369107938839773192) (lf 2007157) (lf 2007157)) (node (lf 3219847) (lf 7674728330355460833316) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 783718705078321192) (lf 1062947375842476080) (lf 4630585349)) (node (lf 26941189365801) (lf 94563100622876) (lf 26941189365801) (lf 26941189365801)) (node (lf 137453652033738) (lf 801722103908155412) (lf 137453652033738) (lf 137453652033738)) (node (lf 139105000128732) (lf 765688906493804556) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 81000834017446539126980612) (lf 119859854393420) (lf 1044942872669356092) (lf 81000834017446539126980612)) (node (lf 8389107757) (lf 9297942731852075089960) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 134148203995196) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 9002749779680795328532) (lf 3260709) (lf 3260709))) (node (node (lf 51131384569877) (lf 927836086473162768) (lf 9002956978249003581520) (lf 51131384569877)) (node (lf 1053962173196812426) (lf 954857685445673004) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68726792478797) (lf 8117233999950018412552) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162451) (lf 8707854076080038838292) (lf 3162451) (lf 3162451))) (node (node (lf 15637749927) (lf 1116985074618007576) (lf 15637749927) (lf 15637749927)) (node (lf 120410819158163) (lf 954876376337989708) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513108) (lf 7748515291257270468616) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 94568939094032) (lf 7748569349845961801764) (lf 94568939094032) (lf 94568939094032)))) (node (node (node (lf 13221798021) (lf 819749701120606252) (lf 1098986069003108400) (lf 13221798021)) (node (lf 8929061901273685835922) (lf 100060658843676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 909817291058266148) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 801717703512834060) (lf 3162371) (lf 3162371))) (node (node (lf 44531361882121) (lf 119859854442586) (lf 1044956066809086012) (lf 44531361882121)) (node (lf 97926681115943860034904130) (lf 1134999473396187176) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 936859779543466058) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211569) (lf 945837291111579668) (lf 3211569) (lf 3211569))) (node (node (lf 417827) (lf 1116992771199516688) (lf 417827) (lf 417827)) (node (lf 59928820162573) (lf 981880382318805038) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958123) (lf 8707601867903835865096) (lf 1958123) (lf 1958123)) (node (lf 3440993) (lf 8707628904894762926116) (lf 3440993) (lf 3440993))) (node (node (lf 129204227498123) (lf 954858784151683096) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327672045589) (lf 981897974907617358) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 9002947931467330224136) (lf 16577880247) (lf 16577880247)) (node (lf 138549404860432) (lf 8560054953404329705510) (lf 138549404860432) (lf 138549404860432)))) (node (node (node (lf 79791760605864921497911300) (lf 819750800632234030) (lf 990907372917112880) (lf 79791760605864921497911300)) (node (lf 11437512784544503578662) (lf 6443073564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457348688) (lf 1062940778773078054) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178765) (lf 8560181039900245147660) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 119852807421968) (lf 8560226106682844512324) (lf 46731190542357)) (node (lf 98531217821732469624815622) (lf 1134999473396383784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 1062970465587028060) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178821) (lf 990873288056471572) (lf 3178821) (lf 3178821))) (node (node (lf 1368103) (lf 138546787221520) (lf 1368103) (lf 1368103)) (node (lf 130855844045002) (lf 1116992771199696950) (lf 130855844045002) (lf 130855844045002)) (node (lf 15973810384) (lf 8560054936911655288840) (lf 15973810384) (lf 15973810384)) (node (lf 3195245) (lf 7674647265562168016932) (lf 3195245) (lf 3195245))) (node (node (lf 59927477723179) (lf 136347495530520) (lf 59927477723179) (lf 59927477723179)) (node (lf 134705007206597) (lf 747672311309844488) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114409) (lf 7305577262904345001996) (lf 16712114409) (lf 16712114409)) (node (lf 113262784528408) (lf 7674728331454972461094) (lf 113262784528408) (lf 113262784528408))))) (node (node (node (node (lf 1335431) (lf 13086851100) (lf 801734196187250730) (lf 1335431)) (node (lf 129753983303820) (lf 92363808899100) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133398278219) (lf 891789698409218060) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 8707601870102859120652) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944059559947) (lf 1135014320964337722) (lf 9002920932959310135346) (lf 15944059559947)) (node (lf 12550815914) (lf 7600833269868454576168) (lf 12550815914) (lf 12550815914)) (node (lf 1990891) (lf 882803389875388466) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 6125057704176870785044) (lf 3391773) (lf 3391773))) (node (node (lf 153933305790484) (lf 92363808899088) (lf 8707800062571324244042) (lf 153933305790484)) (node (lf 1663051) (lf 94564443029548) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 9002641686692668473352) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 8560199058696801173524) (lf 3391821) (lf 3391821))) (node (node (lf 26940786663433) (lf 119852807454744) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 6443073608) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 882780298319200264) (lf 8389599349) (lf 8389599349)) (node (lf 3539325) (lf 8707745998485074772004) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483200005) (lf 107213658587176) (lf 114354578489392) (lf 2483200005)) (node (lf 1369121227842879528) (lf 981879282806915100) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 53332555816989) (lf 891794096455729172) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 8560054939110678544396) (lf 1056863) (lf 1056863))) (node (node (lf 94567463469188) (lf 138551552344140) (lf 1098987168514752572) (lf 94567463469188)) (node (lf 516151) (lf 819747497601056808) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 945863680263340100) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 8560036929110215540756) (lf 3227943) (lf 3227943))) (node (node (lf 10478164998020038606868) (lf 1116987273641295888) (lf 9003074071839315427408) (lf 10478164998020038606868)) (node (lf 44535388921869) (lf 9298140892434703007788) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429720636300764741676) (lf 6125057697579801018376) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3293523) (lf 747687701318516772) (lf 3293523) (lf 3293523))) (node (node (lf 128104447385737) (lf 837764092583575576) (lf 128104447385737) (lf 128104447385737)) (node (lf 8929188018558074372242) (lf 963886874261880908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 9002893888271801679880) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 107214597963792) (lf 9002947946860493013028) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 4764803079) (lf 94568939323436) (lf 1062958370958917680) (lf 4764803079)) (node (lf 3422855189) (lf 100062001020956) (lf 3422855189) (lf 3422855189)) (node (lf 105181121531399715726983196) (lf 1044925280483532836) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3227907) (lf 990868890009960460) (lf 3227907) (lf 3227907))) (node (node (lf 10035389090457605750796) (lf 138551552344160) (lf 1099005860212703292) (lf 10035389090457605750796)) (node (lf 125908377182341) (lf 1116985074618302504) (lf 125908377182341) (lf 125908377182341)) (node (lf 6912794663) (lf 1062960569982378058) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 1098959680723877908) (lf 3391797) (lf 3391797))) (node (node (lf 1466531) (lf 5100863504) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 7822347324439237607470) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943823) (lf 747672308961034248) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 891802890870849572) (lf 3162467) (lf 3162467))) (node (node (lf 8633859947400709554314) (lf 100060658843672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16443416787) (lf 963886874932985940) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 9002956938666584981512) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 94568939094040) (lf 882796790993518630) (lf 94568939094040) (lf 94568939094040)))) (node (node (node (lf 9195012228) (lf 95668451147822) (lf 1062970465587003440) (lf 9195012228)) (node (lf 16577388723) (lf 1117005965339246620) (lf 16577388723) (lf 16577388723)) (node (lf 843877) (lf 909820589593149482) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 8117477196528920117260) (lf 3293453) (lf 3293453))) (node (node (lf 5704491029) (lf 92361661317136) (lf 8560280149878373056580) (lf 5704491029)) (node (lf 1035945575865442498) (lf 783720898263105580) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196222757368004648) (lf 1099008059235991647) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293509) (lf 7305793440084505690132) (lf 3293509) (lf 3293509))) (node (node (lf 88859811120685952352403462) (lf 116554675683344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523156041) (lf 981884780768084022) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 882780298319101960) (lf 7852679219) (lf 7852679219)) (node (lf 3342701) (lf 9002812838871671652388) (lf 3342701) (lf 3342701))) (node (node (lf 59926672416805) (lf 1117005965339246616) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002017000365523092) (lf 891787499385962504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615707) (lf 8117234002149041668108) (lf 8389615707) (lf 8389615707)) (node (lf 117660831105048) (lf 9002893904764476096550) (lf 117660831105048) (lf 117660831105048)))))))
set_option maxRecDepth 524288 in
private def p33755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64a0c7c15b031d06560ad819483c305740f0424f82be093a129c15f04a50ef616883bc831b056c0c64305859a0c1212bc15f04ad09460af825084ab057c12a41e382ba078a181c2cd06050bfe16682fe86030b341804335859e0cd219bc2cf066d0f0616883c0a4bf133c92f514f82ba453a92ec4a924b94a762699210a457056491551dd82be477294dc0510e350ff602a83fca53313142dc52978aba15da94ac11f25271d5c349c7910d254a460c6819309d608ca947c0ed02154a362ae8232a517010416d5289893216e2362c7910d891b9e3c886e6a50f15742b95285831a063c008848d02e54a0e1f7810685d3133417452818a8e152c25542db85860b6a93fc0190926032293ec49b0042064293dced9208204cc72743bf85a20efa93cc4c30a2549de32a844b24de1d7409f86a78dea1a9a150c60b054111f6236847c85cf012c173527589ce144a939c5590aae12aa938c7570f1f1e443c7526f88da112c23c526d9b56346c0998d38a4d749ac936813702723402936cd3702663462935cd2b1a1a04d46d45269895647d48f1526786860d7474243bf8b260efa932c54f0c690efe07783bea4c727dc05688faa4c30b3c29884aaa4bf013c10b80c8a4bb126c0108192a4b70124031807c8d9f1bcc36752599abe348c0998d04a4af03b41e052558032008403e525380c6064a928c4ef09d6193a927c203041a382a926c2d101da0efa925c60b0545492616883bea48f1dc4339c7510ce549160238082a4870b342728302a483182c152514f8a62026c0f04e418ca2167c312417582b2134c0ba41f783ee390471b81ed1cc539068a781e91c8107de71a8e4703ee394a8afc20122bd159625985028ac315942b084aaa47f055404681caa47b257c53480ab16353a0e4d188fb0156273a734ce691d0639b41a18e949d0739a474183411ce148ee18b84b305b53a0e1a38e699d0639fc1ac8e68a473014c0814e2f8356067c71752379ada36340d08de6a46b3f7c0d19052a4670d241a29100a46300f4916522f8b0a1624150522d89720b7237fc7510dfd48ae26a805702e548a626985b8a44f013c0b65225809e05d2911c3ed0b754886380868d8de61a3290fcdd91bca0f346dc521d86b20d6c68e516b89e245aa90dc4c309ce47d290cc2c3069e12e416c5217896e18742a15215a3ea193a909c095039148460ac805302e5483e90784bf0976441a907cf9f096e3e82906c1a5033e3d0a905cf5d03363f7a1e1c0ef078509e615f8278a41319bc37c520789920322902c03705b1480e13e916aa40313248ffc21123fb013c06451fb88da11ec09e91f98eaa47de3cd869ea3eb181c30284aa965310fc59441719ec63f840cd8d84819305640b840c5818a004c064419182b606428f9c099066945ae0ad916aa3e341cc1a19062a3df14b419a8331004a183425551ed81320cda8f5c60d076a10ca8f4cdb51baa0d7468a50f9a3d243e41ad8e8aa3d30d641af8e6aa1eb3a1c89d835d21e9479e30285a90c69479630991e38aae193a8f0c6150c9d0b9602a82e4a3bf16c431b51dd8b2603bc12951db89be018417b51d98336475e8ae91d580ee1acc337c7970cdd474e2ae8574a3a3182c32751cd86320d5c8e651cf8ef21ad28e6c0d7072d472e0d4915ca39300c41ab80d7016d471e32c86f6a38b069c0f3915ca387124c2468302a383146429f51bf8a3607e429f51bd8c3a15028ddd17b0ee946e637d87798f121de2389c7130f2a1bda8dbc7130f2a1ac20b2c03d02aa07c42608164a36b006c009807ea36712f402083d905b946c62b4864ea35f164430a8254a35b053c23c86a90f461d4a8d5c7130f2a19da2f5c5eb0c9d46a608a85c9234f04848d2c5e723471a5c3ad8792a3430fd4083519f8ab615d28cec55d0469466615f81130b9609ec2f386e30f461e2a086c4c902dd041e0868015020d021e04b80be810b021c00880848bdf17bc3274545859e46622a0c545090215028cdc519068e150a8ccc53101360cd28cbc6130541463e24285008d7b463c35e51958ace0dda8c2c56704691b0e2b3837a800f001c00191848cd719ac36151938d821c2e3a8870a8e071e5438946598cb21c0a8c8c703231f1e543b543fd85960ff2363c7950d8d463638287148e7b05640d781728cc7198c39e518b800e00043b6c4db05e9197632e876c8e0b1974382518985960fcc17151878596135417251858a320c9a8c1c54323031c4c3ca877487fb13441fe471b8596131c17243fd87fa0b9a333c6670e3545fe1f9917d85960b9a8b8d1711c22131c70e517b8f2a1af28bcc4c909aa43ba8bbc2cb05c91b2e3c486caa2eb05640ba517381da0f84085517189921354737516f8eb21a263c1868886c314e40578360a2db15d42618576a2d7019c0c945c181d6094a0e7c1cf046516ee2e084910b7545a68b38e35041640728b3c1ff03fa079c72051659c163dac0fc8f4ea2c73f4c7b682051c41458610581ff1ca9457e10281eb204945760a88164a2b7056c24c824b0329395e72b8e0f04c2399286acf5b04c240b245bc2d1059e0b2c85d90c921aa436c1a0841f116d45661c5838d06fe25e28abc1af0441455602882e8a2a701340855151a2a2454c01880351bd9454e8a88d21007634028a8c033007200fc681514f841a080c0fb8e34a29b07dc10182091e9d) (ReplayFast.packedGroup 6 0x2b41c79372a6eb03341c49373a5ee45bc06f5371823217340a786e904f106260c48234a5b34b64070536f808a02fa068c129057a4dbc09d80d101aa1a6c349811aa6df1a8434e86930cd2034c08d536d899616e29b5c05d02f94da60378120a6cf04fc0a2811aa6cb03d409f536382424d8634b86e8a6bf4cfc09f535d84c2363a9add35b151e11645e6535b88a2113453c5359808e01fa9abc3670e4f1c9c3ac46478232191a9aac0eb049d4d4e9519351a4361892323c471057a173412482790dd6191a9a7c0cd01962d8a916c65324594d3611a818303120a329a5c2d1059e10c29a4c5cd04f14d1e8ca914f254d4d1600e8102a687169407f8f38a5534aa409d4405880a1c929a0c6a702814cfe35286f08f3f04a4300879f02814b8e09192e301b94cf6349869aa60f12cc16c51ef80ba13748f7447b88a211ea362c36906ce136c9838328835b1b140d6533b839a4a9a99cc0b7024b1a0438040f381e6049299bc65d0df14cd604d81dea667486c951533180960b8a997c54f0ae94cb6954813ca3e347c4826532b89a605ba994c0f702794c9e2a791d2a64b156c2bb53238b5a49ca97ac1cd25e94c862648512a5e3071409482b325e14c7e0898120a63b11f49498122a6371a043bf53199c9e39241a08e4aa62f06cc93a53158baa193a989c321262315541b3530f8c1e0a8c986c58d0c9d4c2e0299174a613197435953078cce1aa2982c03d01754c0e032807ea6034c041ad834920954c06828834520c94bfe30982a4a5fb1a243ac8476a5f7477421b52f9842a031297bc4510ca611d297ad2c925e7192c15252f18c020a62977c43723ba0a8a976c52703b91c463888758880b1d1420252eb80de0382974c06f25cf11f49498120a5cb014417152e38d261a1a970c12925bf050496ed1f70eaa11da96dc6bb0e014b668b7847ca5af033c1b452d58c2a10da092c125027d4b4e2a684aaa5a310dc21a83af08d54b3e17685cd02321012966c49104a54b2e02680c0a593073411952c78d421a4c08f479f8c4e1a9e353879ea45b48b423a52c589ce0642961c4cd05c14b06267816ea57f13c418251cfa39e150a95ec61508694aee0248172a573131428952b78252050295ad05106a2393a959c0452563026406352af828247e423a52ad8c1210d2955c04924094aa68fb8690a54f159c119529189ca144a927c4c705c148ee34486a2a467198c37e44238bfe108a918c3451f2d48b6313921b8ed21d52909c1a31ed1483600a92488d571b3c355520b80a648162648172a3df199435451e38ab615c28ecc0cd01c1471632991ad88a24a8a87ccd2107a2356287ac55d04611ea6077859304a91e9e02680be8f4b11b48d647a382b64a423d0c03523b11e6e906920a88f3195423c4799a1f243d23cbc34b24651e561ae92308f2300dc91d46078c0e478a3c4c209249d1e1e0ad921a8f070b0c9164781858648123b6c51f24251d6e162876c8ea30b3c8f74729808a020237ac4b5238908ae160822a839705540e541c982aa0722195c2c706550bc616282f085ef0b1417b427b857e09ea0bec15302f905ee0a9817a82ff054c0bf4327858e0c9a13bc2bf04ed09d615f8274852b0af414a42d985860b6216bc2c305ad0b7616182dc87530b241d442f3858a0bca17ac2c505e90be616282f8874b0b241d243ad85920eb21d3c2c9074d0d9e23983668d3f1bd434f46eb8dea1baa34cc6f50d31053e3ad814e8d4b1d6c35246f38eb61ca2345c75b0d151a5e3ad8696801f1bcc00746db8de61b6a35dc6f30d751a0637986808ceb1bcc33a46658ea21992399c7510e6519fe3a8867e8e7f1d4439f47278f061c9a388c7830e211b863c886e08e8b1e443a2470f8f221c3a3b4c79b0f311c7e3cd871e8ddf1e6c37746df8f361b7a3b0c7a30ec119a63d186688e931e8c3a447438f461d0a390c7a30e411bb63d186ec8dc71e8c37147678f021e1a3a7c7810e9d04be3c4812e8e9b1e243a6472f8f121cba38bc7890e2d1b663c486d88cf71e2433d472d8f2e1cb236bc7970dad1ab63ca86ac8caf1e5432b47378f2a1cda323c7a90c8d1d963d286468ec71e9c32347618f42191a245c76509151d7e3b1848a8d5f1d8424546ad8ebe122a355c76909151aa63b3848a829f1ab40a7469f8d5e053a34dc6ab029d19a6354814e825f1a6c097400f8cd2003a332c665001d1986330800e8cbf197c007465b8cb6003a32bc657001d11ee236847b0eaa1e6c34f8129027e1e6430086250ea61e8c3768263052d4a9602a83f922f90a6e15e829a85270af41494297857a0a5a14cc2bd053110962378424884711bc211440388e2100a202c47108090da62398368864b0b1c1924329858e0ca2191c2c706450eae16483aaa54711b423c447588da11d223bc46d08ed0ba616582e885cf0b2c173525b8362496a929c15b24a545561659154a4c30574930525785a2495a901c4f1240548960ac9224a44f056491343c38b260f0a8f6c2cf23d946ce16191b2a35f057c8d7410d82b204328f9c2cf23e5476e16291da85cb0b2c17252a180a245da8bfc4c722fd462602a918882e705640b9416d82b205b20b7c15902dd076e0ae81da83bf05740ef41dd82ba077294fc2cf22a90b8e16582e285c30b2c1704333859e0cca198c2cf066117060af85c087770b441dd419382b6)) (q (ReplayFast.packedGroup 6 0xc0c182947906c6100475585190696427c5cd88b50e32199c3b386630d520e9427b841d083e169c758861908c914de2be82c909b60c444538b9b06963aac19b8335083a0d8ca4c87090e0a1d9c33186af074a14dc20085a70bc2104a966d0070352082c8ae86b10cb24b3479594911e460cd41b5836329323c5aa48c1a90416457435a877929294b360d4820b22ba1ad43bc92cd2922525628c834b0a7d52461338ef0a59b15f40d4820b22ba1ac439b8337083a42fc1d2509f811e146484f4f7d9a4234f47bac2671a55003e00a80130022003c7ba826b1eef09a46a34f75a9224b34135857d01ce3df41319007091e12347bb94950e721cec3828717292e0d2c7ba833506d60d8c7b9949989b60c4402f82f4a92f401c7bb848d17360c447b9830328f20d8c7ba808f0a320c9aa4ac3a90756100420e8305066e3dcca4a8f749efb098c7be52cd84d6526413492cd0346525aa4cc48d095a09ac2be80e7092209a412994990e821dcc1d48401060a3e0c26d83110a015266139866b26d6525e13e8f40a47f146c0fc923ea92b0d2c1888b9aa92709f40c9536b89ba4daaa48c26b291f09a4707400f801e5222a46c4db0622140aa44d4891c41522e18c8500a9130994732400f801e3f4ca43c26521c1003e0078d59200709946d7400fa00e039c248848f095a12340178015002600448018fbf001e0d2c7da8337066a51e420e83631f52136c188805f05ea1c2433183a7217f100420a400fa00e3efc07382c9173622d41888fa906060c141b5836308023ed40478519064e1c7438c800f0cc601741d48f4d0b0252147bf500786ae0c645cd500381ce00bc00a80130022054410581a922ba1ac435c87030e6e19cc12f8265217e002402e805f20060c0c182836308020ea41d38489083a0cdc803909f86960c9a801d099290a400a803d09f200e521613e8252a17f1cdc8bd8659005e005400980110592195c047948504a609cca438311217e0c1420083a9074e121c20e817d066e09f480354879736028403b54858026004484f8337066a10741b183a708020c1484c83110eb55206a3f948129073f4413290dea90309ac1348f8ca8ff3cec75982671df151f61ae82d8a8f717742075479891e12341b5830328ef006c19a5183811e14641a59183064d51d601d80351a1d51ce0e9829ea8e305ec120946f8db21afaa36c04d28ce042aa35c19922b951a62139256a8cf008c0615465898a161c2fa85bca8c703a42c083aaa8c318c4a2fc4cb0b7d51761a185190a85516e2928550a8b317e42de45bb8bf216eaa2bc3590f05515620f83aaa8a713949f55451a2f605eaa27c51b0a7d513600d80c2a7f301149fc544b802a008c060544985ba46e429f5447a4660ea2a22c3152859510e112823ea88301949ac543f84164572a1ec41f065150ee03b92470a0150e626d8500a86b50d43be543780c64d62a1ac67f281550ce2c39248a86313141f8917ca85f0fb420d542d806e0b6c9048076a857088410c852703c550a61ed8434a84f16f42f08564a82b00c4a0a5425892e1542a11c6e70d35508608a938d283f468c08f541d8a4a47caa0dc4cb0c6216daa0cc4270775505e02f8078a82b035403b541380220074084541184a2093c24c940f803a0652a06c09703c5502e04680b6a80f136c1889406a81314c404d81e2a80f4c2428054058a361ab2a01c51f064d500624b8334a7ff039c2be83a88cb71c1432d496192c245645d3838312cd4ff6278806703294fee29291eca7f301fc9fbc01b01810fe602a83f905c54fd635a87790a7d4fce2038304a7e3023c35c867f01754fbe1b5854485e3136c17853ed884e47b29f5c40727d3019418253e789a20b821fbc3f705c14f962c385b6a7c7131c9df517f80aa45fa9f0c7790a794f7e02b84d522f94f76257853ea7b7162412853d9899e085c91253d7811a02ea9eac67b0d694f4e26285bca7a318c42dd53cf8622136c9e6c05f05ed4f2e26882e6a793101c92653c7880e4f162728304a787160407483a8a78313441f882e6a77f012c8bb53bda2de4e829ddc0492773134c0b953b7857a18043b052dba5b645729dac15d02b608c29d9c5110ae54c362c8930c84ef172c12482768c4f180431341cf839e00b29d8c0ad02814ebe26892a0a75b16b42da8560a75708cc11a81d1030a12aa988c0cf26214ea63268572a6a310f42ff865325ee0ae49a85357819a4d5c23e53a78c2a10ca9a9c65326a5049e03783912639028e051812702814e960948601052d4e8e2ed8282a7430e4423e539f88a205029cec1150b92100a9cdd05d0616414a9ccca150f3e27a29cbc4c105b5486e90d86288f3f0acc3cf539588fa1bae9c986eb0eb94e4e08985cb04f52cfe9c98b3f087e29129c9c43d08a228fa9c8c43d13494e3e159922ca2c3458c8b090e103f6421a9c6c5c90bc54e2e0899380a713125c0f051299cd21e5c876835d22514e1e1d78418951b1134227843b15194e161028fca950b1134227844715094e0e009801b01054e0632a92e692f74e044c4838112f54e061c7838317b1184e307861322da12aa98fc06f263d2f764c6838917b94dfe2b38378a6fb3d6c72381f120294d2608c9348a6f7025c9bcc52703bd25861c0838f071625829bbc5890b794cfe11e80ab1c150a660948603087e0a6499f8140a6e7) (ReplayFast.packedGroup 6 0x1ff43ff84aaa9cf1d3439d54e5a9ca0d641a190c2a9cb42d41a390ae84df092413754e39e4e3ee4135913ca9c3157c25554df8c9618caa6ec12b0281536e184928aa9b30854061545581ce5152a6bc5f929ab16242dc473d89a61cf2a69c1bb010553462699458a99f5264385c70b0d715336075810aa99713448aa54c9879e526a0d8c1b12775531e26a92a0a98b45ec33654c3893e12442a854c182aa07a4112876ca97f025c0ef54bd896a069c280540582aa12bca025471844a51c23d0c05d0f4152ee0758102a97300ec25a81fd034e457299bd33705b552de16e8125017552d6381909ea9670c5c3c054b189ba01740d1817aa39712d48e554af896a4572a56c52703c151862c483fb28c152ae18482daa953049416c52d98712033496c5463858e518c074866085d301541745463883e518a0bac21302e94aee0dd92baa94f018426f82f48cc3198c33054a5a4e2179aa51d2952545528620f861b1795527e28c8347083e0c8aa12c48d2849527626692a0a9370d1416e5497899a52461f582e0a30f015c8c3548d8f1e179aa44c4d32449520e02192db05b952061ad82dc941f284c2cf8a10933f267ca408a0b08a2283aa40c43f088a284a0bac05302e948869108100a8ff08940bd5449899e484291cc0eb24710f0e16883c2a87b133c98553918ca618a298cc61505494c0628c92bf897251228e6d301263143e693892a29efb019c95f4f77a4e2178a4cfc99f272226827bad3370a0135360d58500801f012c02b80551efa003c7bb8d20801f3df4135800e9a4b01840bd400f9efa012c02b80550d9a004c02a804b001e34947ba8f7d097e15f478783c5005e00540088d4d22ba1ac439b83ab083a0cdc698841f21f135360cb91cd292635328e6c49904a609f46a6cd4d1a453dd602a804b01ce3dd47be4d25840e34aa007cf7d0096015c02a800f01ce349287cc3eb1a6d35360cc8d26801f3df4025805700aa003c692cf751a41003e7878f7d04d6015c025800f0a2a15f46a690f90e761c5c6929163811e0d24a1e50f9878a012c02b83ab083e34926a2c7651a531bbc14b428f83e235e2007c011002a00bc02a80570096003c1e2828e9a4b0fac6a9428f851e1b36366826104c63482366cd2904d63512147c5310a4a127c24b857d05920954129828f1a4a34846ab8d4101ce0554046923f0d9a09f439f86651a7e0ea40308401060a352a692c5310a5a14a429284970a2a054413584bf1a763494105923f04fa1b1c3658d230d621d7c8ae84dd032e34e42f785129efb012c02b8d5900aa400c69e4f118a324fd2787c00f05c1229e304842e8cb7176425542f78a4a0cd216fc497032101ee298833680eb4c248ae400f80a2012c02b8055005e004c00884d1099a0b7c263800f05ee0f4403a900321f101d60088013005e0bdc03a83d1291101d60088013005e0bdc1e583d1290601d47e98fcd22c6123c256807b1f6a0cd41b1865b0efb06ac7b6465b895a196ca3c8fa909b60c44a4c86590ed6140232dcfbf06ae167618c83a381ae257a03dc519069601ec340877f0a7d01ee04791c91f7e0e7423583630c32460a03ac011002600bc17b83d12906123c256848d035201d41d19131066a0d8c32d915d0d621ae432c86730cfe526488c836b227e0c6406b807b00ee00242ce43a387a20e8c32dc1fd210d0e8e04783d10796452c0d4815101ce00bc00882c922ba1ac435c86570ce619fc02f911906060c14205859d074601ec06a90868747017c88c8319227e0dbc1d1459d81ee01ac05940758022004c01782f707a2520c0d484ad0416457435886b90cb21c0c339867f07a20f2c247848d0b3a0cd41b194990cb603ec07f8075001202ca32dc0d50cb651e4830459d8af21674895908101aa0e8232dc0d501ae41d22cecf0f0b3a03541ce906b06c6427a2cec3a122160c0c182836f08160e8e23592cd08cd0e86047834b016d0bdea3f8f7d091e12b424688a705ee0e8c1d08eb71e4606a4105833522ba0d8c35886b90cb21ccca4c8f1706d6473479543a1891e12b4246865b1d560cdc19a841d291a0e841b1857d091a52042ce87751e221df2a46c1ab1d4152061b1876b0ee23c4632c87370cfe5264754830506d6100475683ad001a47222cec4ad0b3a3ab4a3c8ea9200e52322cec357063215042ce85068cb706a4105915d0d6a1acc3bc865d0cb63c42966c6090c9d3c46788853d090a42fe27f90078bc2106a788c61d1de13c3ea4c83630739196e19b865b066922d62f9864e8cb706a4105915d0d62107439b857d0cb642fc1d6465b8352082c8ae86b10cb20d8ca4c86b90cfe0f2400691c90cb63c44787842b06da228632786678836174c20a465b8352082c8ae86b90cfe4724182836b06e23c9c29bc42b0816193a1d1cf3d1d6a3c842be81a907460cdc19a86b10d7210741b186590e6e19cca4c8f15060a0dac2008f29075a0c6406b800b00ed0bde17b8666874706a429b42f7a9223adc1e48eb105ee1c0c3ba834b0a320e842a1861908d50e861028ea085ef0d2c28c808f0592427c194836307420e8c1818ea909b60c4402f82f71142196a27bd3f522b9003e0178013002252040078f7d09ee229e6f68e0504ce37ca27bc4f70ccf3cf475a82671df514de8ae82071df513de24784ad091a0b2480392cd1d6e3ab42be85371d52))) (q (q (ReplayFast.packedGroup 6 0x157457e4ab181ea19548fd951c955f03d44d4c0ad2b11250e0cb855d095a132c26784cd0a9615ac1458b0b1612167c7df90fb00864572342d1e9010a1574342823d02c608dc474894300e6251448180c501ea02c468194fd1a011a168f486850ab6248c48f892106fe56348f446858aba156c11c89a915562abc0378387143203343258553056a02ac07a80dd0d061a1439091f706ce050c09d831f087204ac21a8ab0a3d31574042855b018a563cac08a2f01ea564449b893512660dfca9495931a6653f46e984c70ad247a2ac9c55b073956462ae823b00da2bfc57e838d015a3454680856d29fa346c0d38d02ab1f0314042855b134e2a6c48b8a9f153a285ca948387015a0e7468a536781ea0ae497b84510eae1d5434991f726cd56362ae958d047a08dc47489451292563c481558b889e562aac6c55d2b1a239449088ff124e563e22782b501ea02c4ac5558d847226a45568a19156602bc22782b501ea562e96e8142ab130ae4aa44ad9871e2b62ac3c93d04762c1aac2c65108a2560e9999390ab03239c11d89baaaff2a9c49f823b161128be480823b145d55f64a0823b16153b9632a859f24353ace7598ee50622039290dc45125ee0ae490d551581ea5452abdc06d27153dee15a847d0eaa47dc07a951d263a051406a813a957b044c08a8abc9dd347e495146cd835606943664eb39dd21b367598f7b1fa1039636680e48c47167c32886910d2e1da43c986230c82178aabcc0f5023d3dee131826b1ef555de6aa82611b3110162028368a3f705148fd55759f3a06946dd4dd39ba606ac0d38d4ea56f044ca764fbb855e4ada6e9cfbb034a374a7b9c65527293ace7748eb29dcb3b947b952a9a552047aab9c31706223e4aab8c04305b955be02f924728714cf699e811ea70f4e1c20d556d89be0be2ab5c3430f0555a61f59114a3ab00d48e5831100be4752ab3c655234704848d185e2aacb1dac8bd8d24aac7457435a86d9047d558606d8932aabf0c5c4995451a8a21ac2aaec01d00fd01ae2e5811300d5555e0219556a7c34f8435a555ba05635e418b9026aab311f4a37d16f01b9349626f8d2482f751bc0bd5557a5b653ea366c1610d9a34f412f8d9caaab46dc1945553807e4572aa8c5e90f261a5c091554f81fe49daaa6c145027d552e0568a9caa93114497b9547a3f2050aaa2c65308f5550e8d280670ace3702000c00105b1550620084188d7b106c20c83db081d03e607c86bca8df51bc121553f87d60b8a7b9cfa91d52098c7b9553d809601faa9dc9af01ea287aa46cfbd040a385a9dbd48d1f663e7c1a08fcaa34b019c0c84d3f9a7e06846aa4f778b96469498f46bd9eae07ac70f412f89ba52c435e850081f308140f68e0881cb1b346ac40938b3e3ddc23e406b8b3e194406684730bc61e4c3c586970de6053c9db8761023e04841b380e5012617fc07a80f900d604bc32f55398b96044c32a847d0eae54de34986e70f1e54da323c6010c8d54dea76811f04c6178aa9ac66d00ed54ce328859f0bc554c632a847caa5f1bcc3c9552d86861e02a95c11325cd54a60378073122d549e1f592e4aa4b35641858fa8aa470f74a3d47118e2211f2a22c0db2889548632a9516aa3f03d4a8ed29508f9546e08f81450275491e92380769bab3a2c06a8dd4a46f06ac91b5519a5d22a6aa8bd4a508f9545607d8a3aaa270db42a255118cfe0e8205ec0bd08f9543e2e585e6a91b52347cd83471f2952361a183591f5d02f63ab85cb291902e605e80030171482601b9208aa1b0194921520980ee48243c05011a022067c6f453b5811e4ed2a85c2691d6954268839131068a3a72a83c36d23e5541608a92e6aa07019418155019eea0b62a7fd4ff0406080470f54ff9c1e08147c754fd80a605b2867d0cf0406080474550cf9cba081486754f98036077aa31c491091a09f4a49801d04ad4ed60ab9462839f4ed40e753ab8ac24eaa9b8c47126e1184e3258612a9930104a64548b895e522a980c343260135362578d4ca6af0e249ab534388ae4d0a974c39125d111ee156847aa9ef53e4a7b54dd887e5372a1fc03b287d526e01e949aa8ab0f2ca2a54db8966536aa40c03d2901517625c945ca627033c989528582b24a1223cc46d08f153ee26094faa9eb07e4a7a54ef837253ba8e5c03523954dae0d1936aa8eb010ca3a53a585664e929e4c3e127911e5616187948f230b0c3c8476d82aa1db2874c04921d14dee10a937aa9f7010c16c54f9847608e441954f78f6608dc3db54b3896652ca56ccad907122b72a7ac08d0a360722a79c427066d04260238108a9e3019492254ef898a17d493a44e189c2138c32754ed8b9609e28acc0970465443e23a872706d143a60df9206a1c701cc09050ab8c9a192c2ca92729b8b07040424dc189d20c0a4b6d15912da25cc1c38bb892db0e441c2896c9b6336c46e090ab062237126e0cdb11b8236d41868dba9b63438c6d850e783760212871d0ab21c637126d8cdc11b61438e855831921c537166e290f6a1570c54873509989ba05ea772cee504c2097c78b4ee59dca09ac84c4ee9a1d242ac1358ee8a1d3098412f8f3aa1cb43a4875861b21c9439e18b830b221d371618c830f21cd37066e28dd3061237026e2c313060e3712955c1bf255553ae9868254a9d3056c16684f123e91ffe21f92a28ffb) (ReplayFast.packedGroup 6 0x2c2632980f52a99271608a933c93773adc0cc8ec288071934125828284f3157413c957f127e0a144e78b1302262d042ad8b33071211b42ab855d269e290c3dc840316311ee615580d08807290c4e78b41269e2c4c089864b05460a948ee81df013610dc59e843f161509e62ae8403127a55f41428b110b9627342ad8b3108e6157458380cb0582290407a89cd0226192c8fd86e30cd209e409482471611100e20d87b90caa157407988e713761f7c3f089912b1e156c9398285138a0e2420183b127021d4c23a844f13854e062a9864d0e424b5c59ac2eb081d1ee62ae87b9145e24042ad828514722c0c51847b98caa106c07a9293166a1ee4142938125461d5c3aa869323ee048c08f8145022604f406a892ea70303cc9c047b9851a15642ab80f501e6192c9c0935f25460aac3ab87550d2647dc091811f028a04f406a89312b121ee29c0c64b0872113c31b85ad10ca218c9394b358aba4e044a082850ab62c5459a8b03871254e249cc9391605563eac089a6ab1b194494954a381f61124a51558b823e4d84a76554d88a24d7aa8fc04d0205538629594bea4e349c42f2529385724a4a9afd2a30eae1d5434991f72a9a047a949c4510b3e2a8655092a293970c0ca3d49c9a74a0acc094935e937b158ca704745887218da08ec44b01ee11dc949811c8843044ca8f440388da192c2a989c5137a239c4e482bf0232172c066847d26ae1d5c3a9831f0e8a1d84334840308420e7c21b89ca90cf219c43484aa90df21b443784aa8d9b1b34072558984960a8a94ac0f7252a49ba7d3cfa706163e722f4c3b1083517962f4863d0bc91ee63dc87b70955561eac98578ab0b561411e82371295561655a8239125155f6ac38aa4a85308ec49a4a2f945e285a49bc937070a24ca550c7570eaa1e3c3b485e30c82390249cc93904762a829c0d57d15514d3e07a8a43266754e45184a63952654e453152e397a254e45bc4a2381f6288a96ec11321c52d365b58b6d2a722d32954c11316150bb6067811905d9189e9998626a47750a421b4405863e10da176c2ed0b9a10128b7c3db086d459e0589588925b1064496841aa21f044c5aa4f49834e06646b54b558ca64b9a5a9cd53034e3782584c2a3162d292654f838515350c7627d831c925b0ebca3d46858356067c0d28f4881f3459c07c42958caa049a079c6850a1e03cc14a837d0af214d42a5828b0ab624b44bdc97b12e924b62ad87e7125a264c15a8a490ca2167c29c88f3070223e2524c97d0702262a4c9c9110702242a496c973121225dc15a859f2b091f9e49b8935070224f214ac7e70d0a0a2c0798295131223ec4ba80c5122602c415a80f52b1224b44c647e3a83e178a29cc0b101ea14e214ac7e70fc603cc2ad864b052a23cc47888f911c6254632a80b1056a113c23a87530eaa1c848fb876926224c4c0a192dd063e23dc07f88fd086a118c47a42958fce03cc3428285018a0a544b9891101620ad407a8629131624b62a5923a852b54e4482829512a11f9e342828b01e624fc473893d2a720a1449747e381e61574474892d0d0a15744a487e30516252a3f1c55d128a240c14ac0b101fb113c55840f381fa08e4079855d0ab60a545ac838316c10a561c4838f16a903ce07e82390d0a157414a80f30516276a079c0fd0472157414a86850a1e065c4ec80a38ab615744ea80cd13a602bc3f187e70aa619544c980c5089e028c8879559073a2c22051c0cd015e0ad4227910f08ea1d543ac91f70d12028c07980dc852b03f411c868522de0a542ae828b16d10a568b780fd149208e42ae806f16a6293c14a82b501ea051c0a592a8949303f411c855d018a29245a9c0af0156292a524c55d16a629242a582b501ea48ee3258df30c7218d41fd810696a7292407a8b5116a618a615a86510b3e14e629c845902861a9c314516f81fa08e4342850f0ab6157491d806f073a15e42a5828b25c62d6c9a78b6d015e113406e865322de4a8a971c06f0aba4e0291dc0fd04721a14971958d0472156c2ae82b501ea562c055828b16b64d3c22780dd2476050aac5c0f50aba0354145958b16b556362ae8a48ab1303d4ac45381aa621d6434482391ef64e04525814b015e0372971c0fd0d0a08e42ae95391ef60a1452352dd8caa0adc29c859f089a18a27bdc6551ef50a5605580f525c508fe0568a3481fb08fc342855b01fa036c06c828b052a2c94287837d0af2152c26684cf0996156c25680c525b92c961c3838d16490a5614a8b2b07062cca96ed2dd0b3e2c8a96ec1971a3e388473981b52aae38cc19c82251d0a1514721429587120e3c59240fd8ab60a5407e823f01961a1428789cd25ba0a2c4e752dd932227142a9865527421d4c3908369138603141ce80ad2ab22c261888e88852b03f411f8295161109d637182749613290403780cb01ea048c34a868901ba02b4595429581fa1a14287855b073a15e4584854b148a4b7403793670516290a07ed58d138103ce02f814301e603f432b866d282d09d63768275044a0a52ac6c685146a2c2458f52ddaa720a1451851fb8d1e047a584c0f516120a2c59691e9815a113c585814525ba04f2585d29508ed2c2607a86552a724c7406a8ab1089e0a14587494381ea0ae4aa480d526cd08fe3428197047e1b5c3598b090ab6157458083870a1e250c1ce85789613)) (q (ReplayFast.packedGroup 6 0x47a45e840fb8ab603ec430958d041e54e4142890490c3156c4be9539050a256207dc913131a218415c80f501f52d2e2a98367063e255a5a4c06f02452d1e1f7841a966719448d64b058dda4bc24a4c0f50226092409487b9256e190c69486e484df262c4ad891104de2522581c0cd01962d82580c2b90bfd22ee45989810ab6028c1ce8dc10832254445d4afd8a6a1e7a57dc2651e551e2e3c59532929703d44a54ad988b225ca07eca6301fa4b8a4bec97d070225da55bc38111e12ace4d1864b0ca60ae423d92f713d21d4c3aa872123ee4c44a6e8285063e4bbc5064aad871e0e245dd4aa1a8de11d213cc65504f12a7ea25951e94a303bc1e04a4d92c225b44af4a4980c255b2523c04500fd275632a83912a2d272607a951a9327192c31a426f8b3e09ba49bc21b012e24da4c0c017004a03024bdc2ad14c922ce00893f690c326244c6845112250dfe1bf8861114a0e2c45949578c9610da4a9c30928712546287854d0af1252e12489c8849b297c5c1824d16fd251e1a0835b1d01189e228862684df03d4300826e8e2350bc31c431b8e220c6a4a2c3451e1121ee325863510f616f249cc58904a524de32582a31219248e26d8d4c921f00d48eb490d8a56078a485c4e905fd240e32585ad0c6917a6326840f0bd20b444de48bb8c9a103c2f482d124e5220e07a89c890fb05740ac821c90f7192c231863890c30e141c088a286ff22ec461837f1159217e22c844517911ef625c92088f77192c2e6478d8a520cd23a2c58924511b7e56c892307022482368c927070a248a353c0f302dd1a6e29581de8c5309249a445cda4a2065229cc52923e509c63258638849b03d42ff4237870211da07dc65326bd028e05180fb023a08e447188f901f60474051823911f623c42ad88f30c960e044a840a38aba03ec4ed80a313b108a632586350263162492540a391d2047411e855b13aa0e24325864d014603148d8856d219d03ee09880fb023a08a411c898d122625d44c4855b12f6459a114c55d026203ec4a5855d16d215745b6855b16c60e245ad8aaf14a104c62ae80fb02622da44a5855b16c60e2408e958514a203d415a80ab01e6220c44292730c960a145a58113027a2d9c2d68635018a15ac72e413181f6047411c855d2b0a244c07a855b13120a144ab811312f604c209ec44b161504c6585844f12e9047e07a86510b3e2cca07dc55b0aae03ec08e824d0472157408f897908e6033c08e8239046e249c48882b501ea0b04325828512aa04c442f895b038e09247629355203d04c64aa8113054a492c0ef809b048e477421b92b7130a1ba4095814e823f093407d81310ab6047411c80f3023e241448586292a71047e32a82390c9604f407a82b526be047c21c87bd0f7e254c9918636826315642ab811d047208dc079864b0261083e4c989088263195414288ff0f661ed409e80f5056a12ac492935f0b5a1d1208fc6550b9a1d5c95184390da2044c2e5846d058203d4138811f0b2e1a3ca6f86e30a6a4e4c95b82250452098434d8131041d03ee12680fb0a7117fe2ff844502561a9a138c0f50bc61f8c3c9878d028a1a9436f813b03fa09c229cc11d0472262c08e859f056e1944488853912e518a61c2890681f718a412685570ab203ea3b1c59f0caa2a8207dc11d01e619542368239046e0b042a987af122a23fc3d884ab01f60a1448689050b9617343ab8763254617fc21c91eb121d18a6314824c8f4b10fc09587a48c53047411c80f3027a195415a80f525264d7c4c087d70fb210e421f927323d6261a126c6290aba03cc3dd887f1102155c2ad855909562d8423988611692044c4a48a4f01ea047415a864b01561ee45a7924b054a09340ef80970026040c6f948618aba1eec49c811c8f7715743dd855b149a218452395390702292a430c55d10c21eee2ae8903023a03cc09e855b0caa192c15a80f526be10e4227843f10fa251c4a2927310f624dc3dd4947968e251c5818b5e9433113c957487d85a20b3c217887c928b47ac5ab4903850a240a49bc3891ef5240e08e8655056a03d49af844f128a08f455646298aba24dc3148a4f1206156c50c4a2f8226172c2cf953901b6559a50cca4716062932314c9370c5204724a6c4511dd24e7a314c94d12922dac05580f50c522d624a6ca192b1a253250cc55b2b1a2d941c48b4c926f24dc430c11d050a218249bc11d126e24e64a4823d050a2aca49bc11d050a19549498ab7047a2532430c903047a286209ec6550279217e29581dc8dc314ac99a413d88961b8407b926f252a08043aa814523ee04f23a1d41f0bcd17a62f4840e83ef457c0fb46e1a52a051407b92768b9b044c2e5953684f354c42e494a481f7194c22492a30eaa1da43ab86e1056e03ec2d2939103fe09c208ec279051604720bcc86110be12aa08ec55d2afa1574ac7855b04f2154c9a78afb0226047449c893708222c1452485cd21c61a3c371874304f64b3c0bc8b00823b157457d81130ab6047449bca9f15f90476a948937023a28ba9a7c28704f13d166b281a51e8924de1c88936953f24cc11d8a9a94932a9454a8a9f14920bb28fdc6310aa12bee57d8a97047624ba59ec3b90b2909d61c4847c84df044c137824904ea1b7257fd42915fd2c1649d8aa304762c12353c13f0d4e3902599c1130b961f8a58cc6532945) (q (ReplayFast.packedGroup 6 0xdea581c6070c9e18248f64ac78b4616945da490b85fe242c55bc4ed0c9d2ace1859056955b3df411a856712152a2e85990d3062e369a541c3d5209d29fe032808094c7414418b8d8894c341e482983cf1db5297e8289077079e3b6252ec05505c5296e296833094b3192c2b94a53949e15ca528c64b0ae9293e286850923e928be285850f23e928662888576942706944f34a0f80be12bc0d584db062250ea504c51903fe4f72500c13502723b3a4ffce5103e2406a378d0531ca20d1483340f981f21bc2354c5350d51279e25d943e93c713c48d249e18a52541a4eec4eb2a85276e2be80e7288d0dbe1b78dc093b346e416b49c98e5a1dda19dc34d0676412a378d1650de245a40f88e52934b012ca9f49a18a520cc24cdc0651b81265626693be92fb13a41b8950292070b7447cc45b11ef1d3437d48f39c2e0ce470a48e9879a0f6475740c9899e0322471c35506b6413233cc72d0cf1202e0958129158d1f2e40587cb0352066c805476589d6063a355c51f0d561db2342c6850ec91bc68b281f322d104f607b813c83f31bc40fc820b1a8122ee1e982dc90fb34441848d1a90f70254a01486183de341a414cf81068a3e12412c3d3078e377a405cd691aa606746f048099c163a8409a8f668f973f240d18f468d0b1a147a48d3e8f9312f47e847a587d618da2bfc57d0afe36523cbc04d07ce4a3a3b2c7971b161d946a147978f2e484c79f47978352066c7f34765835206746ae47638ec636ac6a3819d1abd1d8e3b18f8d03463d023b1c19b03523fc2332c665209a1d8c6bf46658cca1d8c1838d808ccb19946c24763861e0c548244761a0e607cc80c4727a8f61062392c7251b0a41c418b904c8e4b1c9418983191afd1c966c5831520a51c8e3918d8b1b020c246bf4723a7360c4418b90488e3f17e420d46f38de636ac6cf83131b491bce3798319062e42c2379d0b7062a4332378cd0703e6340a147cd1d051e355a374c22d0d351b7610591ce8d8b164c52846a98972483a332c30b20b1191e82a905f061636322ffd48d03fe3a2c0fe948c8a3b3d8c1058e4c88f7147423d45a1867a0d3c825459ba02e07cc7ae43818b360e04829830720b9166e8269059061241c228ed14d203a07bc7b5447ba02a41140f98f5a818f005c01280c6880b1304aab43b3881e10621c0c30d062641221b4c30b1ced0bbe177834d067642ba177d0c3067242d214bc41b0766106213ac71f0ea909be1da846a84db132ca6a424d86fa15e2049c5cb0caa024a11bc52906da0cc2114d4ed028a0a5a0a7ce6922521e5c1af835b21e1045e3e583810f9103f69898727046d01ae03580a31176153c10f80fd0c9618e443e855b0ab2155c2a28117121a053c0138467120612aa08bc2850a9e08a408b924b0056094a107c0ad1431045e2a7887d0ab2155c32580fd24ca045c255414f814622ec2a7864b01fa499443d8587086d045e3258589054503f60b4854d044103ee124814f0de24e92067c15d02b20862035c55b1176028c32580cf00d6284447c89a113fa284c50789d916060ae423982c101fa0a8c07d837d01b22544a6a8e6481fb284c4d0855313ce03f414289e081fb180432885cb04921d9437793a481f70b0423982b90ca2192c2a9828513c2172c07d8a0901fa477415189e7025218041248d4481fb154c326840f05d6178ca9792d681f72784325855301f60a8c32389e681f727843258553048e47749a493710dd204ac3798a0b080a0d9a035c0cf0ab603ec03580fd14fa0e0c53b40fd80d603ec06c80cf01fa22ec2ad8b03022e03d42cf82b91be64684732406b9176033c07d855b160603f408b820f149e0b04035828514bd01ae2ad8a7d104a20a42a9806a841f0a1406780fb01fa22ec2ad8b03022e194410780f50b3e508415c811f049a2df41368b4b0e4a1c8c34991f713920354091426d875e106a107c11f050a2dea08bc55b151e2f6408b83831799045e15c82850ab62f6423980f50146192c5c081130f722e54151824723ba045c34786dd023609b406a81611cba15ac11041178aa61934371872126920da459a8be681fb156c5f78a9117b611cc14280f50c962e0c08987b9172e0a8c123958a81f7033c2ad864b1312262c488865101ea167c15c85ff284226144c1828512aa09bc98c854525a1033e07d80cf01fa045c2ad958d1336194c13a87570f1e54cc2e582851329045e2ad8aad1346276c4ff9263156503f6067855b134a28544ee8a0110c20b0406588091016065c2a980fd050a278a07ec65504ea1d4c39083690eae1e3c9ab846d0b96543c3b085e309b614742cd85a10d5a1aa43b5943905de0c44aac80a7015a027c33286c5022e1e92067c55b11c623a447d88fd11e6167c32a80cf156e192c2a992f708f64d443a988ed11ee1c841b382a3063e0a1497d40fb8ab603ec107865501fa1d8c1c78389252629c23b1c6550ab6154cac68a2f12fa03349ab831f050a154ca9887530e420da417586550eae1e3c2cf938d14b6192c326840f23ba0a8c52982ad0ec610e421e843514b925f61428a5881fb03ec2ad886101fa0a145314861871e0e245de40fd841e195407d80f5263a035414280fc841f03ec2ad820f155a156c4a18a7f0ca6192c2a99357063e29e41908a8b10c2044c1428a6090c32c6491d8a82841f156c5ee8a9301ea) (ReplayFast.packedGroup 6 0xf348c5515fa2be33ec2678c5ea34b33442648c54a2d30d4419c9168a3170b6c9199164a2d3123c8b384c3185233d466e93ed19dd459e67b8c2b19be4fb4678516588de11c42be83a4a2bf130c2648c60a29b11cc236839516be0b5a29bc4ad091a11bc2388537229a0c5418983071812334403293e9080e33bc1e6857d074a198c37e8a4700fe30a4017835105b9453629b8cc3061a0c64894ccb917fa019403f8047009230f4878c26b18a543a60228d80a1a730f4867c26919513e9e0268fa6a19b15f42378471075a039c9658c3ca187187465450b388de11c42be83c92166539c1d250b388de11b430d83c908b514de29b84c920ef314c1338ca8a0cf098464f5015808e15f42378471202a1ac439b83a5075a0f140718104a02b011c73b89e69f4f09ac61e453789860c5418385371f4e1324248848d08de11b480a8bf517fe010c6268c052792101c5f9830507b246cc00e86fd24921d3c1ed901d180d3136237847118994056264846f08e2405462a804320be3334626c3cd0afa31343c1505f84d630fc82ec3e1209303b4084501d8c36116a80ac4c9091a4fa40328407202a316c80e83d926b2311280ec043091a4fa420380650f061c0435d8a47184a279c1358197248a311280ac065095a11bc23883cd0afa0e9433186fd05ba00bc03f4fa78992130c256848d08de11c46698c6118164fa4021840719e20f342be82dd189b48cc1d2453786a20d3c6158cd318160e660229302825b04b47d38cc6825b04b41cc831506260c1c1a8834d069e0ce46068cfd19aa30b467c8cff19c21394a86837127d214dc9fd412d873204b4626846f08e23e9c663804106a20d341a78339185a33e467f8ce10a4a4fb467980e7079e0e9c33186fd05b613047f3d3d918c53e9e1cc8fa7099a33fc1ab8353185a549c67c4fa787320b8495083eb185a0d5467c4f7b81320dda7b8c47308de146419142f188e611c41784f4996d20b62774c08f06490e661cc8ee388da2e7a745d2331b290e660968c4d0732331c020831506260c1c6068cfd19aa139403293e9080e33cc1e78d950cc61bf416e84c118c606fc0248082873304b46268e8b181a0c641878cfd19aa131c2729177002201441828c2d080e035c67983991b2a0f14927439988e611b439c872d07313a2e0968c4d00962db467f9177091a12b426384d519fa318c186803f19aa01949f4840719e63b8c3318e8b03fe3272771cd95078a0b8a745c6b722ba39de0cb80809cd304d422e4d9588de11c407383a69aab1c0c3a5412d825a331c52e812d07e6331a3d0c05f05e519c6239846d0e721cb41c942e987e60ba2096c47308e219c463184c11b2a303409687a119aa017c17986590dee1e041a88339185a3384653c04d1b011e863388c631b2a303409687a11aaa369a3d0c67118c6365460687a118f2019c166815b06a20ce46168ce1009a026401680eb196e09646534da788e611b47344d958ce2318c239846d193a3654616835101b2369c734d4fb16be0e526d3c047060e4c0c66a4d959b4e33f46ca830719aa0704a784d958ce2318c4e480471b29369e023867118c60c4c4e48d95867233846c0c09901812dae1cd872f0d692726239846d16d519c6239846f08e211b40ac80531b2a30b46c08da7139233f42598671181a0e4c395872d0cb21c0c39b86f905b2000c002918b064a335467082cd00ca026401680ed01d633cc6538581075919c64e48cfd0ce206ac64e49c99b4e36546168d8100a6272490390e9032e19c460649c988e611b40f28211042e322467f851b097214fc4e483929b4f0c5418983071cd230326cacda7181a365418983071cd333f466a81bf29e136566d38c0d007a0d44029847308da327406c83951b2a1cb40df86f9260e33f26cac03d06a211cc2368d949b4f00f41a8805308e611b4096867101ae065c6cac3950e6a1cb434086f9243233fc06481e50426502c644467180a600dc096847308da355433880770012017463c8d95185a0d441ca87350e5a1a0437c80b72966079467e81b3240d365601b8d55025a19c403b805d18f211cc2368d81072a1cb437c9219296633fc67e81b324bd3606029834f0672360467f467180a611cc23686710cea1cbc380839524320d4419c8cff185a360667082172561355606d8c9c8f433274260812d0336017406d94450f420f140f281fd28da30b2096c319062a33f48bf8cc681231b1c04881cb025a195a6a2c21326f10ca628c83289a7f1304a354d29806201da5ccc05709aa45d2526c61d096e14f2355c1550d5525865268961173e0e245cc4d118a924b4a03dc09b00f52eee0338d108d470054a3346a1977609ac1308ee2823701bc07a80ad02861a8435186930d12046c0a580dc847f02bc11f4bdd97ba55cc7d34d1189e20c0a5eecd551a920c246a54bbd9646167c5904bbb9d4e098c7b84b97892e123c2894251a61a09425cac1930502193a466ca1f00da265a465c8cb119a168c47048cb8b4a167c4654b839e6e3c241a08f20970301b40724b7d8b1e162c3274b7b87a60f347e04b6d899a45da5b5d4fb16d32d7c1c94b67a486019c8ce4b65837a04325b1c9eb12be01b45664b618bf64a425afc72f0df52d5e2c285830c9d2d3e0da8084969b06dc93a4b4b8ba2173c2554b35874246ac84f4a538c96153c529432f865e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5a148c4b116063364148886705b61bdc1ed8659077e0bc42038cc8852331fc650919705220f6c5c24b03a316219e021804118ae4c2c62046e1995a1b84433930d04ba3282433c55d26f632449678c7e8dc311cc370855d0ab615649bd8867192207a463f46e189ea15da276c4b1059e14949fd91f30aa2156c9588017005e013c026918b1606196c37093ed16fa317425584ed17391b86238846d19da311423183d917bd16366108c270a4a15443178c1b255e4a4c2c6864f0aba1b8460b8c15259f07a408e458d8b1a097460c52af8ab2193c27685d906f24a8e239847108da2f52949c2cf095605640af8c1104b2306293bc12d08e611b41c984b108e611bc395872d0cb21c0c37c82f105b21e048d982d7005e000c01e83d3079a0c9493b92b122bf30948af8c1f17e212649f552779842336c66c87978f2e31021cdc47308da03641cd473588e611bc04a851f065519e6662912924ee19e49ec8c1c8cb715442ad86090c9e175432d467988da1cd461e867925262e7c94ac0b114d54a4e2368b1e8cf300e4239846d03ca084c6468c7d195203640468133073619e40594735811211cc23680532616079464680d907361cd436d8173032e091293bd077025944a6044812d06260c3418c923b2251419e20383bf20cd498e03292578092534a91dd17725424efc1708bf1001e475a90cc5191ee2484e8c0853a9aab3dc46aa8e76a3d30f7466651d787ba30128b4d16704d60fcc623516786a642ca82fc1a908e611b41c9872d0e661ddc3b885070a02167c242853aa03b11cc236833d1ee23e9e1c9872d0e292dae2038cd896d311cc23680db16d6472a29bc47308da0d5c10583930e5a1ccc3bb87710a7e150424284d78b3e13f2044c089098e13341264089825a022429b8fa7198a0d5c19e8c1d1976135c66184c916d2314a26bc12d011214dc7d38cc506ae307419e8cbb013213d426b804f01813e9e2679076990b52e46464b6981323e9c0604537825a14dc77149c9841a32a20b4c1e5018902260968537095a02240b489c9203a0104642834d07a60b5c37b8b690e6e4592642c491095a33dc623834f190a1cac39686590df20bc416b8ccf079a4f24676501d939214dc256918b16d20b6490c834d19ed2da637b86f90cb21cb41788c8519ee33c4669834d16d13216239846d23d1272629b8491091e12b41be84cf13920d441a6833918ba336c613804323e6462c6768b9d279209ac6234b9d8086333c9bf82f126f61c3464286bb0dea325a4e4c4cf0a6e12b45bd86f70cb20bc44e44b7ba9f60b5c1e98c5c9393133c29b8b7b139231525bdc4ad0a6e133c5b489c916f6316c8b2923305ad2da62038471173905a60968537095a11cc236816906a200f47a4416996d202240968537095a417c0b483cd2316459401b86630dfa0b5c1a78339203a133c60590e919bd40765fa90e918ad05a6096853701122da482f8491091e12b4239846f02d2133c62d93ed18ae0ce41ed901d18aa0bc48a6c7070cb21c5c37b832500060b6280ec4712792101c61783d9177d05a6096853701122da482f843909ea123c26b8169069e0ce48b3416988e611b48a682f1203a05a28a6c47308da3ba6383872f072505a6239846d0726124424784ad08e611bc395872d0e061be4a5982d900060c948eb816919b24f246644169891e4fb47748ccd180a05a4a78505f892212b4239846d1822133c615834f07261cac39686590df20bc48d982d7079a457a5b4c12d0a6e124424784ad0086462c5b489c90672099c1359169196332b49f68cb09dd34fb49598c049b4f099c60d4b69895a14dc021918b09220d4416c8da70dee03643818165192209ac64a91ad18690596239846f1dd102260968537092202240b284c30992453437b905f0e062da46058bf5069e3dc40218c4d1802301421391a504d62fca5b4c6f90e5a12b4239846d006e462c5b491e9869e0e4a8b4cc2522d2303a8ebcc4127da31128b4d1ad1841457e6128c0f2792307a8a6c4ad229a00dc3c0918b243245a28a6cc0b17ea010c90c505f8dfa1d3c82f8c0b180e0d3c1e98e76a0bf1bdc32c8491095a11cc23880372316417c1e983d919da311c9e487a1199d417e37e874f095a417c1a78e77229a036c64b505f895a00dc8c58b69a2be45a46d380db1935059629b84ad1812059467a834d07a6453406d8c9882cb12b429b8037231633bc2488165234a31241ec83db17510596239846d084e337419c8b690f0102260968537095a022429a816509ae012482f83c507b20f34624928f19dd417e1a7847308da2da416b4ba988de2ea20b2c089069e1244256847308e2475c02d806520be0b5c37b86fd0cb21c0c39b874f05e63dc48b28e77199a332466791ad02c946961f39256a0bf475c032805b09920224239847107a60f641e691e90dee196417991a520be33328f4c34f29f6486462e8c2f18b600f43cb8c10a3af4d640b251ad87ce51a20b2c089069e1324239846d02ca30bc80ecb69236539de237846d20390596044834f13910226256915f0086462c8b494fb0dee1c0438186bb0cb246b42618cf123ae02241358c4a81131254249847308de011c076802d01120c9466f8099013630ac6438e7702c9475e239847100b601941798cd2a35b457c1358c49095a010c8c5905d19dd45a61a69168a317) (ReplayFast.packedGroup 6 0x33149ec907680af30748bf9177181e015c3cb430785ae0224096830722fe45dc62380570cf10c1e16b82e7025a330425e834f06a233dc613852523e632c49ec8c5d0086462c1838315199e301c17e8a4699634fec16b82e719da102421691b0978b4a8461447438c8a053431f874296d333441838cc28f0b01cc3c249c9880e30fa4b6c05522f9219e25e918a85cf11c423682e7178d0b5e16b847108da2f1c16b847108da0b9e5d6838d13050b5e237846d05ce0b5a3c2c645029a18fc8d347338ab60de2396c315181113f61358c5a85cf0b9c04484fd0e5a10ac167846d0e660fbc4b6878510ce0d3c1a88c4b181e46c44c087308f0b1cb409682e70e660f143c291650cc61bf425e842b008246cc8c58351060e0c544e48c1f27f22ffa4e4c40b0a5125b60968733078a1e148b286630dfa0fbc148872d097a312402091b323160d4418a8c2921d230223c2c2e70e5a10ac21384fd0522022467782cf0a5211b42058731199a0c1c455473385ce04b4044829109fa1cb421584270f0a0f641e68c4519de1ccc67882cf08da0d3c433c8b90e6214a2399c2cf08da219c612835111721cca433c04d08d6153c958478581120b3c27e846d11921cb40968bc106a20d3c173842708720c7c3c28cf1184a219c32d47858e5a04b423591650e6e1e142be84bd0c32401c2d3496188da2eaa173c089052213f4396842b059e0cd48f982e7004a0d3c1a88c2b18521cce39891b08e5b1cb41e2842b09fa0a4404482e119861ddc39982e68eef156c4504733859e11cc23691f311823074398835723623312398c4e30baa12aa396c12d08561cb41f583ef21a51cb6239846d17a6106c2e985298ab6193a27ec5250a520df42ba42e788e611b45dc42d797922ebc1c6898485230a4477182d705ce0cf41ab8cbb09fa3072395c52d0a52193a29bc96d12c113f604c80c5018243a40f2804f17fa314c18c8b6919190e4e20383db084e53cc24f83ba85cf0b5c17384fd025a0a44771846f08e214dc60e872d19760e4c39587370e6232fc2be9165075a0f141e880e322a630f2398c40717890e4e771847308da0e4c18c839917f91cb677184b12186486229bc2d709fa04b41488ee3096211cc2368731072614dc396873318a61ddc3b8926317fa2e7424289c90a7d2e766a68c8c8e630b5c17384fd025a0a44771831917fa0194398925718a51cc6771831917fa01941358c3d07de40548338cbe85af0b5c173c29101122e7480e8b9d052204b4239846d0e620b9c1e283dd19da459439c872d07260c648b48c0721ce3172173cb9d0e620a4409684b101120b9c8be8c0700ae0c648944731852204b4258808908e611b4658831920be0e4c398874f1cee0f141eb917d00aa015c6174cb1811204b465883c507ae0b9c8be805517e532c609684b10522186c90c90b309fa0bac0448e770e9e1dec2a081e517322ea48eb8c0117ea4a7c135820b22bd2ea60259302973b13f409682911dc611c42368cc106a642cc65f8599880e2f1a27ec2911dc611cc23684fd0b322e746608cb906a63ba41784b9d8522166427e812d09620224239846d173a0b9c5d483930e561cb432c87771962333c5ff861b20be150462a81e517312ea61a98357175245f25cec59909fa0a44044812d08e611b41e283dd173a1cac1c9901d86a60d5c8bb8ba980a2309a2ccc4fd025a0a447718089061a0c6465c8ccf17fe0d4c85991e905cd13f61488ee3011213f4186831919722ffc1f582e689fb04b41488ee30962022427e8cb907d649dc9ef853718a913f6148901d025a3b8c258808908e611b416284db05e21c2438386590e0a198c397876b072613f41ab859917520fac93b4ba9997e32ec60e80992199166625883db24ee32ec60e842727da1b145d48515193e16640ab86aea4ef4a948aa93df16bd45360288d80a253417c62e4ee386260d3c7714bc588de11c42138bc49f4f1c4c39a4f4988e611bc8a64cb1861a0bc22c6c165026a1c641cac74f08b90a468948291072a1632650c9bd06f12e7632c873705e245946664b858a4614942174b7b8a4a12aa1cac395078a4b0a5afcc0f0f2f09ac6084395811204b41ca917700aa015c96183eb0dc3311c33cc26b18b90e560449177025a01441ca91651dc60d5461283dd25850e5602b805500a20224096847308da1ce4396923b0cf20e5460746798e721cb4239846d04d630441cac35501ae0e522c6c291011204b48bb82e500ae0e6e625826b18c10b5e0449490852344a433c829109ea0932148c12d052216341cd82d706a20d3437080990f2e219e10b886718ba2c0e1338cb290cf085c29293ed1962099c62d47978962462c01780c08dc316341cd85250962309c3708c25079a462c8b2802f006e1ce45f8870505e24c0c60f46e1884e53cc00983db17520f649478c0e85af04b42c6839b0a4a12c4239846d0dc200dc021803d00821e5c10b83930e561cb432c86f905e20b5c1e6915e8f2f12c4239846d18220e4c39686f905ae2dec1e693ed18b51b8609684b108e611b47a4458d896211cc23683391e920ce4239846f08da000c7d3832489db00f40b2871305b10e6e25884ed18420d4401e839b16be0b621cdc39b192113b610b8c5704ce32b2148c12d01120df493b8351069a0ce42c684ed19b61b842938cad09622c0c66c829107b2)) (q (ReplayFast.packedGroup 6 0x15d429a939884eb28444e7823d136e268c18f8a1525ee47e413a431f872227ba13aca15139e268c15d84511d060a142ae94dd1f76050c50689e923c203fc502831f04ea177c2859425250d09d6228855d16fa09d218fc451075e09d696a831f13ee0e3c97b827506c123d69868256876f0edc21847fb80262db234fc2bf02261a7a2f8c99d11ea3b8c4d985f1138e02ac11e80c50ff30ad472345f19dc626cc5019007140a267447a87f90ff627cc056838f089e275c2f889fb140e11ac32992f70eb20ae482090d7041e1a240d5814701b927ee529854f23ce49942d78a008be3401c5028a03133a27cc2278ee3136623d43fc87fb0be21434284856d010a27b490a8071140e11ac15c8da893af401c5028a0311ea0e3c083899d015a3b8c4d989d70bee37144f680711bae36941348d3293af3b8c4d98a0311ea26742bb85790aba156c2a789d713f6281c11d93749dc7401c1458a049a1703146844cb3873a15da107c38f041d32c61318f6c994312cc18b942c97bf0ab411447f588520eea3f9c7f50fe600b25edc35506a639c25eccbd924623eaa5ecc33f06a23e525eac525066d2f0e25184950aa122ae1a788aa94fb0584350909504be3c2a539c31306a229ca092c12501711f2625987c894e752a405c4a0f898e4a42500d2730ae527f606a80b691ab00e409980ba919f12ec9fa89e69193544435c48c18046004c08148b989ba1402455c2d30f320d441a68e948aab17d495c42ed8aaa0bb23c5c51b0a851d0e5008def026e391a396ca73178611445e0467981aa283a338d3390f01196e32995828c8b039c1e886438afa0eaa2d9d45122b908a612485cb0c021e2c37186ed045116ae22893528a5316cc2d584aa861b342c68f82611a050b5e93985768113139417f4057861a0b5c238846d08e602245ea80570b2e19140a6863f174e14a4203867107da10444fe8bd90c861cb403491a28c8711cc237846d17ae230c46084e5052210ca2b8c5f5083514a62b883f100ad0c36236808908e62e9c02b85970c8a053431f89fd061a2f64294841a861b11b40448473174e29f416b847117aa015c20885f517a60c3407b93c122fa015461f830f17e515c69f38056886b23dc22e4307a682189216bc057098a1344246808908e611b45d3830d2a061cb2044c0570cb6022421a867900ae11b41be830705ae0fb44648571137a0ddc1968743095515c602b837d09962f6a16bc2d1059e0b3416b4307811219e402b846f08da04b61f68be0811310d402b846f08da0df418388d5011204b417d837116ae0b9c8cf412d88de19e4236830717c2015c2cb8645029a18fc09685ab17d62ebc505852987e222e48d1412d860e11bc236812d11aa235c1be8ca0825b015c237846d09a213141868bae811315c402b80890b0614a2044c307011211b423788d511ae26f4096408988de11b40448bc88ae30df43258376860f10d41be83070862101c1ba4307865a10d402b846d06fa1d0c321864b0b0a0c1c167805706fa15c4255464380ae10d4467837d0e860cb4167867908da32c45ef84ab09a2190c4558bc097bf19e42368bde9963015c21a88cf06fa1d0c33c846d05ce2f7e32188c8919f161c2194643886a0ebc21944358cf2015c237847108da0df45f288d1119e2f7c3218cb117d216b430485b5137a10d419684ab156e0de2658c46d08e22a1c32182b908e211b46598459178d190e33c846d08e22f7c2378be508c62fa454382b900ae19e4236847117be11bc5f28463150e2f1c5f484390b2e190c0a4863f0c4a1e7435293b113051e1627d878497b713148f14bc58c2a0a8a5bdccf1079e33125b4c5ed0c9d15c626584c50ae122e618a830f19711cb645c872d198522e6189831917f922ae4558cc1069e33da455c34d06a633123e8c4c50b6d1d0e2b182fb06f10c365b48313061a32e233cc3c50ce3106c2fc80568cb7156c5ab43b9878a106a173c2cf09962dea044c057099613440448cdf06723312044c33d069e32ea02bc37d00ae11cc237846d01122f5c1bb846d011211bc239855b17ad04b61be83768113022402b837d06ee156c044c12d08da11cc17380890b4a2f6a044c0570c1210dc239846d011218242388bd508120ee4239846d11862304939864e85cf015c239847108da0b9c32d867117aa2f4c5ed83af08c6229a32dc05708e611bc236837d0cb62f5a173c2e7025a11cc236867117a610442cf8bd88ce30df402b865b8ab60dda183c8ab0fa20e3445c42e788e211b41be805708e62f541bb847108da11cc2ad8bd485af255c1b942918c1a1844255405785ce0b5c148812d08de11b402b8cf5060e330c1a683d317922f0420883af0cf10c1e02b829101122f1416b829100ae33d4044812d08da0d541838cef07ba2f048be83d700aa3122183c47308da0b5c148805719ea0d545dc846f17920cb445c82e7059e02240969167079233ec5e091650cb60fcc3a0867103ca27d491d8c490d0201bc09a80b880af02242368057060e48ec5cf89f500de25ca183c2e708da015c16b8291025a0c1c3a1847308da2ee42378bc911720b9c167808906fa101c1dc8ca08e871d0c5e083cd07a633b23a1c46d082219e61ff89f5179a03c43a14307825a0b5c02b8cc108da11bc5e48ca90c3e2f3c304863680af02240968307069a0d4c1aa80572536) (q (ReplayFast.packedGroup 6 0xa1c92a885302e616e45c040fb81ba02f497a81170ace00ac252827304ae03ec463889f08e61ee207dc113087203ec15c80f5258e050c056889c81f710e44a540dd822e159c06e80cd0fed037605e92f5022e10e406e87eb050a49543f68129101a0acc30084a50056124c00c8255020605cc14388070b7219442cf80e5060e03546eb8f6c81bb159c07d92f501ba04a43f640fb88da11cc46140dda5ea0afc40687ed056603ec25284930942126c16682d102321ff420785d30452201a05ec1170ace129424984a1093602f4434887508e6033406e828510b221bc1c492f70eba050434f87e082830b3c168812b025221ac96a885c81bb045c05e843901ba02b443240dd906a159c43480cd10ea129424984a1093621bc1c48653154201b43f040bd804e006405f81170ace02f493f80dd02c6212206ed27f004e006405f843901ba058c42140dd8156124c25082cb059e0e2406e823d1c9639249ba88bf0aa20d0c72940dd859e0b4442982bb25ee1d548fb814129ba20ec96a8846817b045c05584390ace037405e88c70fee229415d8653072201bc4a6814715410376461880304f20334456838700de03743438693024102f605e82bb019a02ac21c82cf05a20e2432992f715421d548fb814129ba17f4037880125aa1fb22fec2cf05a2226c96a88a8817b0a1424984a11132237c1c485510aba4a1c9d984f511c2195405e45af8b5e12940158027094217f414291568bfb1574465919d0c9e0a0492e45af8926009c00c854f233a4a1c0db81730b5d09e616682d10226045444a947b11a1045e3e984390042126c16682d10f62180c97a87c30bfa045c3e7928709ea46740db819328f60a1c3e682790fa91f3e29a854f271e1f6208bc567022d180e01384a1116e1ec4010849b059e0b4496a87cf233a180ca4986eba49611a2301c28505161efc37587d48bfb0b3c16885fd0c0610dc3e744758caa11d2373c81f22361b9c16682d10e4d1b9e3df86e722361f5445387b10f9e1bae3e986550f5a46740bb86eb0ffd1b9e3df911b0faa1f4c3ec87b10f5a2ccc8ce875702ee1b9c9c9511b850e0a2c92e919ca0670d0c88d481f804e0064060881e972b211c21f884890c32064a3d8822908334344308d02906340cc84082611ecd207e40f88311082008424d854f172a492ca49919c972b009c25088b69197009c250860b116d229e16782d1114d210624984a10aa2157497a84a50042128424d934b233a185c5ca481f85960b3c0a78831103e21044658831092600640b98220919749fc432816382c64cfa418c567119620c414284a50056124c01384a10aa2455e129924b116f07849464831906222da465c55d073a15d245bc2850056129497a825709260b2c00c82d105164d2c081919d0b7206bc1ff88cb1d4622da418c54f22ae46723dcc249106200ac00c880d0206044c07a87b91d9926ce12489b2a4d33a5c6f280d52101159e2b382cd059e0dea91dc2cd059e156c1bd52318ab60dca916cef11dee107c77a4a01891a12642848a00a3f345ac8c250e188ae29da7bfcefb1f1e09ac8704ea39d46099c4e34ea39efe3adc12e8ea29eff096c1348f7ea3d3193c21691d6a3cf18bc32751e386d60bda8ebcb7d078147562ba857709ca49e28d3ca1f2a8a2b0a18dc4fb06352b26228922c91072bdc5648a290492116444151a38852185a8c5c42d07fd29f62ad899a8d431a8453e51698a42148c3275129898244a28b3c5610956149c11945af818208822d4c5a90b5e12aa894c04325b60b6a869d1850a8943362ee828c839307b40e45099844a38ea84ac351007a0b620e4c2250a36426400481c8a11b06ec9dd5067840646f24ecc9d90a813ba62938ee8816f023c05b505f87062b8a81cc04105b1407601e84b309ba540280ac0a30aed401e2ae806a9f77088404b821a94e712cc06c8a729e1f19342bb4eeb8a9e086a774c23503b93b8e78782e28f131e240fd94fe8f131e247b582071ca53b8608e8572926724cc770891700e6239a770c07100de269a499ca9b126601b44e04e838bba0a0a6ebd03904be3b7a53eca7d1f4127be21386c4847f08fc499499d87ca27ba36bc36b07391b260d08205133a1b2436b944285bf0cdc52982de8cf300c433c4d338a5a10ac19b4b0586d62eea52dc50d1695294e03d92a7066528562f78b96942310ac52d4a0d883a01ea503d47906d645dc008801328020c0a502c36b0605280e263949093f71964a4c49f386c652624f7c58713d3109c1e049d784c2099c1358ee0938f271c12f82652119271e77e82591dd506060c082349367044ca1192b68f3f11643cf81410a6a1a74582821a828304a4159814085fb156c17e8378934706a48ea499d844a53d2402c08f02720d2405d476987a6520214cc225296109d613a89a30532273c2ae8807100a23ec741823d136e0ad411a8185036e06bc9439281018a18965ab831fa61a395a14cc625063e4bd44f482750a9e4a1c2ae8807100a28444d1828d055608d411984e70502071432792690c1213245068221013a0a62312c31f04ea153c943836189321244289431f84ea153c943855d036e08d213ac8fb142a2844329827525ea27a4300831f0ea61d5437691f70ed2268c22882b302524e9409f82630c490c7e13a92f5142215744d18a150ca6114497b837d01b2) (ReplayFast.packedGroup 6 0x2c220bcc4991395033e329921a817f0e3c557407d897214ea012ce3503de382a00fc0cf02be057400f82a1004a02fc42d81c702f2092442b828500fa20ca0e3c15f02ba007c1508686817f057c0ae801f05421a1c34e4025804a02fc0f481e7038d02fe2548025044e057c0ae801f0542216c409886d025211b40af815d003e0a8442d84a9058253dc142828b10ae0ac43ef402582be057400f82a109520b04012801703f2033c3db80bf0fbe216c409886d019604a423682af29ee0a141458857056326cc43842af9026057471a80ad10c507e60fc81e502be057400f82a10952009400b80bf0f820ac411c8e3483f307940af815d003e0a840128017017e07e43d7868702ba38dc057881c83f30abc2f141c7895205640ad815d1eb63d441128f4082f312a40af815b02ba407c81682251fd9031e02b8cae80530d1c6dc401f803e031c1458495094e16e40af802902b2005c06781031d46129434f859f10e1031e067882f10e60ad434f401f819e129c24a84a3093a007c0e380c7106601c40bc40c7803e071c063883d00da1fba063c0c7003e071c03882bb0d3d071e3d986030f89007e35280c70ca6005c00f8081095253dc0af8159004a05740fc81c7017e210414f82b1903602ac3e041f98952129c24a84a3093a1edc0bc80cb07224ef407041c78952057415881c71ae5031e00b801f010221cc16580c7178607e215dc8330576203a352c8dd0d4a0ae441346a58d3e033c436407d803e05640ad80171eb63f7403e819b1af91a7e0f2869d804a005c05f85e28d0f1a1c42d82b510351a1e15482ab102512a6254815b02ba08ba334c34706be39f20fcc15902ba07e2301c07100e61eaa2f1c15902ba178c2f485fd9c1e07ac7a845e983ce07f471b45e382b205749be45afa1b63e2c13090888aff3dac27bc26b1db912a62bf88550952221c0ac815d1dd512a640a87e50b5e21dc254887909ee252a2bfc5af10ee15fc254887902be05640ae82491ede407c0f3902c8b5f056c1438285106e15fc00f8159092a127400b807d0a261d8a2bfc4a910f20aac40a456784c63dba27bc45110fd12a60af815d053d12960af8159138e3e42250c28b0109126e27381b924a5124e2038f7c870b0a8c14f852f297d0dfe0f6947086eb15ac5ab433b898212cc7b4430780820c1a190d0751daa09ac7b14307a4420b6a168c5fb0aed0b3e167833b20ca0ce482842cfa0c641bc1a0904c859b15fc6ce85811bbd0b2e42887d700e222ba15fc74324f5033e4c080ce851f10dc218860908d503762ee86bc804f009c6cf8311216d009e18583091b55008625e82da8033009c14580190042020406e82bf0936064c165802681bb0a3c15f88390f6a20fc166837d070e037442142cd907e1f7408993690d261d5c4248b5508ee214c21c88a7172a2042165c493003217ec0b98684857f0a1c013428f857e1f7414787f0857f0afc3e3806d107d0afe039806f0f690a3e03887ac83f307e4147413f8c164992095d0ff1cde0d2487740fdaa12499c879834b1ce502f6a7290c721720d0486c402b8556083a013c41b004e236c01388bd004e1f5491d88c5071202f44428385094a236409f80fc804f106401382bf0739009e1c282cd08320b3c168837528f604ac252837f059613d432a802b0042009c00c807f2a621d5c3a9878f0e420c1c19088010fee1fcc98984a086430b3ca8788930f7e223c446806f06423722183d50f11150b2e1668419059e0b441ba838506fe51ec0958655094a0084165801900fe54c46d887570ea61fc43e388a911162294451878f0e42172cabd93952a1e4e2c98985e3096204ba15fc4a909260b3416785e906f504aeaa0838511a2200c16682d128f6225408984a511ae1f4c095868f263e22b2095c46f10560c1c3e9812b057e19a2252c463114d0e1625288e1101a106416682d128f6226445888df070a54e2252c4a5100e200cac687da894b129424985b90ace20b42d7865100560b2c00c82d1020613dc1ff9533087243e22d7c82b0acf129424985b905722c242d782230bfa49f446d80190056040c07a849302e60a3413986510b3e3b7ca1089bb0acd17f615c8b09050a236c08f88948b5f16bc05e8881017a563440b45af817a22121c2c37d070a037446342bf819a032c15f4567859a0b44422947b107113de16682d10b92172c43044a1817a1fa223cc60b0c6d0c1e16080bd11010afe461856711010af6238846f075909e6260948284af46bc217423d806a12ec27b42298a320d0c29f4163897254b20a0c4c122b904fe21c844d0876238445388d8822f078c10f40dd859a0b3c91840bd8dce02f408b80dc8233275c4e3411784e6045c2b38119104220ac40883890fb654e4145882c8233008424d81970326467206ec0bd01ba1b9a07dc281032503763ed80dd105a0a1c40c40dd822e10e416682d1103251ec14288231022045403681210d261d5c23c882a817b1b9c08b84390ace12940158019059a0b442d780bd25ea037407d8255020604640a0888f111211cc06682ad01ea0af40948601027e1a7435286690f3a04547208891112e050e2e9840e828312942b38493059a0b44a3d8285050e49542dc814100da210c41d884508e6033415e812901ea27120a0c493003205cc0158103094a09540724119894a124c00c8899050a)))) (q (q (ReplayFast.packedGroup 6 0x21fe18b8d0c90f313342a8487783fa07ec56b8ad3143e26bc07a954890d74a5c0404849909243422e0d0cb068243021c2c1a7034a36aa0edc7b90f39028e24884cb1cca395c13585c11be5025e946808183ca020405194ff10d65384a5f809703b6021c8f28385002a21c613f87a88147028c00f81e5098615a4435852703ba4c3c25584e323a21542435c08103ca03140f3486980a2021a3fdcb570955028e04080a329fe07943fd81e9040621e47ab47fb8102028ca7f81e51f1e07b443c8f508bfb123424c82d68bd33e141b28f82847312cca8041e78bfa07a41008e08814705a43fd808103ca21ac2f481e706fa21a40f482011c12340c9bc85270356006c01181dd014608e2434c08110d6383c6a381ab01aa08e44b3828b050a070c4b4894f11de05dc7b941e78bd2020443587fb03ca21a40f482011a0606ac11c81e7038521a6040886b03ca351c0d5887704711fee04081e50ff64deca4e887110d221d40f48f55062e350243acf8d062e351a434d1b526dd1fee04081e510d617a43fd81e9040238246819379062e004c5b68e108ff702040f28e0f1a8e07ac18b8f511f021fec9bc45e981020794434808103ca383c0f585e91ea121c67c081e91ea521be7c383191a8d21ae7c682011c3921a60f482011c1217a68da937881470a140e180a310e90e1e02e84dd035600dc259887083cf38249bc8527003607744358576810302040fe81ff03ce07ec0f28387204a398ca7094bf012e125c247852f03b617bc2898285010e0e1400a87a8870f02040f280c503fa07ec0f285e90fb221bc71381990ade15a44348e5d06ee0e1c11c48698ad2149c4348ee8810305a40404879a9c215ca439c26b1cc902060fd81fd010207fc73181e50bd24de40098b6d1cb2149c0ee80231cc2069c439856b261e08e4145828501464db43d48e568473247c11c8aaa90e70c5c439408182d207f40ff81fb03ca17a47318e6126f2069c009801b010221de145901490e746d468640819cba020468680db0632247a051c28b050a028c4394875a84a0652439c7a9249521c609785010472491a437c4e7003e4de429384c300360774255915b0c1e0a8a436d251095521ae00f864b01e61eacac487ba90d3007c28584c3261e12aa42ec61b0c42411a3aec85d0eb9216e42d8e1f095e387242dc4b509763a623f3c7690c6517fe42d87e68a3b17fc28e907290cb386c9c28f6690c70a4421748618c9a15d242dcb2510b62c7242ec26b1bad216e1c48b1e90b312ec25f8f3c90af1c0c39b8329001a0e9a42ad3a7281102de01d80b690a71464aaa485184d63b52424c26b1de51ea698682528ebf138428943c38f524af41e14643896e1464163841f0afa1d7c24587170cc6190a368c26504ce3b7a1c3c6d1070e0e445714847862a06943e948459c92413419f904a8b430e044cd87248acf47c42d090690672415218dc65500e20c6a08cc1190ace3a92421c32d06f507660ec92f30465006626680188b0b05842c281a5034e37a2420c4c12ae120fe25883d92955164e0778593290920f61089488907715f43f64839897a4a2a41bc9dd0466278a309c3fb22a5126e273849b0c2612ac2eb864e8b57180415985aa8b0b3db484281a91b1d0cce19a83330a5a10ca2c1c5b70b0616142b6864e8fff2a343ff483587e64f7a419c485064d20be0df925e8d5b137c356482d8422489a415c57d2809209e2fd8b4c903f068440f482387d63b8a410c20b06ba101240fc3171eea1e4240ec4b32991206e01181e090330fb42df481780224d1240ac5f526ed204e1f78108902301b405c480f833e5112321c329001a190a406c4b300820b72403c977087a25c2401cae1087a2b6a400c1152a391ffe3fe8a7b087a29d23fec43f08a22f2a3fbc0112899173e2e885cf0c9a1edc9d947f585c60b8400891c28fe710ac8c547f192a21eac16b85750a161eda3f7c65325d11f3626487cc8fdb039c1e783a88fd70f7492747e9898a17dca6a47e586be41523f0ce0b1c8a098472a47df84be3c9a3eecd4326ba35ea3edcedf1d9a098475047d9813614c40ef45678ace3e423ebc09729b11f5629284cd09ca45dc0088013060a0cdc398829123611f4e0ff834f08091f3e0fe80d5006a232450947cd837a48421d5c0e70755141e30486348a0b181c255447f8a0e11fc28244e989d22ada3e4c4df00c2089417c91931a491f1e32a80730635006600c91668b5300642d447c5803228023e1c01914b514a600c852885230064148473180321cc216bc01905ad1f0600c8a2e8f7f006452747b980322d2a3dbc0191a211ed600c89bc8f67006485547b180324eb20e7c019039d1ebe00c93aa8ac300642b046138032184a3d6c01925011eae00c92728f0f00643c3479d803248523b4c01923e900b600c802c8957006425547638c3615023aeccb11eb11d0e32585768cd30d4c33446e786fa22aa276c34509d90ec60218d3e82f30ec40bc414180860502352c58f0fe906062ae81808d3f12f43b4469d89821f22343c3f127cd015e02b8c428c4f015c649460380ae32f22f1c057180514ee02b8ce6894f015c67244a580ae31ba251c0571945125602b8c808597015c62c42c180ae308a15dc05719d10ac602b8cd6855f015c67142a180ae33aa113c057199507e6155894883df194c31341c78572) (ReplayFast.packedGroup 6 0x20a2153c615054d16fe26583750b7d221e5ab936c910b0dd49b6488181ea2c0243fcb7d24911a9e5c386a716e121f65b789eb2a722e8243bd40f04a520fe1ee93de86d3080432741e7936203d4510416f907e21f418b836882db05b40b7801103cd12a611184a90c9e08d410084ef032521d68c2839c90df157411184a90f72193a435d251032520fe7338e6f0622343a414c60f09551e965d987a51769207698a85d9095511fe99b847e8f4b27c4a9c8b728ee3424c12f8f088e63199c1ff840908311a9e5ef8bb08d37241c4b5958d12d117a62ae82230952152c0ed45d796fa0ffa1d9ce7b1ce60c2c68f438785222cf218fc04f010d0a3e1ef94d084732514790422d9bea380c1a18df8840b13a4181420384063c1c69c830b1e25080e1018317061234ba101cd2d06223bfa100c5db0bae12aa0ffcb570b7907f602287d683ef3ba411841eb8a4e12aa079c0d901b60c3200cc1e5003203cc0f581fd03fe132490391fd002607dc34d81df0a5e28520ffc1eb0032079407986a70ae507f600c81e501e6043494381eb803203cc0f292c083d306ac11c40f3803206f400c81bb03d607a407981e500322e640fe82050bd107f610182011ce2347418b8e9883d700640dd8019035e07a407981e500322e6411641e9803206f4147801903ca133c8ba80131a8a01240798b9903d207ac0fe83b3062e0e1c0d781fe83d30a3c00c81e5099e45d40098d45009203cc5cc81e90402341c71c8e3f062e06bc18f472f80ba4ed2336ce6110fe3962147c01903db06bc8ce40f383ca0064912848f01e652fc26493d9173206bc0dd87310ee219b414781ed070e1cba398c1e90406556c39840f383ca006491280f3009e456406146058f8218e20f5ce5903d640821d9ce6103d6408a0f6c72f0cda0ecc18b81ec8937154430284aa840b0ecc1028e61062e39621d9d0dd062e42e214bc29707650e5e05880af120d009e013849b215907b60f6902285df45a48f38550845b0bbc2f4822d072e081486e838721711dc681181ed21b91cc60f482031fb240ac6bc8387204d1cbe6d681ed1ae519b681081ed217117a66d682051a190e5e73083871cb10c7e0f482011c4638fc68383871c7107ee0fd8e5c85df080c1008d1d1d3238c41c38e70851f3f540f68ff2845b389c1028ff283ff3f540f58e2683fb35cc0f58d0c83f7036406a8da483cf12340c940fb89de03ea0abc46908d60a448b740a3851e119a04bc2ef014642c200cc1e5018a0062040d1d123c2119200cc09700320804a7f81570986079c29380810aba08d400f84e709562d5c9868e2104ba38320abc0190402025ca7f81e70a4e079470e81571a0607ec18b8e11099a2db443c868705c2004c1f58479295907ee040809729fe079c00c820110d6149c0f281fb1c2215ac5b68879002652b411a8527099a007c30582e103021e920fdc0970032080470e81571a0607ec1c38e0683f7025c00c82011c3a12cc00f808129fe079c43581571a0606ac29381e5045a170471081fd1c2607eca1c41fda7de3df470a8401092638642be83cd0f221bdc37c87370cba1fb41d2847f1bda107c2f08b471c3507ee3b881fb0dfe2df43c883cd1c3107ee01b876b0ee2196437f93cf0f2220fc20083c5079a37b49268e1882af0204033cb4f2339006600c919d0101006604b81e729fe020400f81e5045a055c00c831f1a8e15bc04b94ff0102007c7c38315061e3e047c187d5232a2d9a00cc157012e53fc7c680191f060c4418481fb1a8d006604b8f8d03fa055c0f38081045a53fc293801f03ca019c2788f7d080207fc43a8f81099a21e400c82438ed24c520ffc09729fe07ec04b94ff03ce149c00f81ff095615ec9f78f851c1e4d649f58ea51f12207491987ec83ff025c0f394ff27de383c26584cd1f223e04414935927d63a947c488e913b646ca0fec157012e3e1c437831300c654f47c04157812e53fc0fe856f012e07fc6a394ff03ce149c0fe84c3003e139c255808103ca055c5dd8f7d268e1cc430791b082af025c7c3808126fe025c7c1805f058a383c01880d529fe079c29384c3003e139c2558081045a4c345be8f6f1f1215140ab80e91f0a17a4047833f072e1cbc32f41ff83fa025ca7f81e7003e020411681e5063d07f604b81e7010208b470794ff0a4e007c0f28f8d169e351c0d580d5006207f47c084cd252e21e42e08f91096255bc7c184f129d23df498a801883fb351c06a8f8d0356088c16981fd1f0e07fc7c193ef1052257a0ffc4b305a600c402f8077241219b4414865913e615120fec4b301aa06ac84a87010db6090a0fdc9951f01025e0ff81fb012e07940fe80c51cc5189626591fa8b83132c0c08550893742f418b8da0812f0794062809681470bbc2e0409781024674040855d012e149c0fe81fb003e028c26184e70c4a12aa18fc4c30a4e15bc0dc849b27060782051c1fb03fa3984040855d012e149c00f80a3252e060443b8185063e1eb243bc54b010215740fe81fb003e021468688770622396c7be84f129d24c543d6487783f607f400f8081012e149c1be854b034e05dc2ae8acd15a6287c4d7844f1cbe479c3dc828115aa3dcc55c486d81d61ea20c0c54b06ea18ac43640a383f607f473080970102149c0f2886b06fa21e472c88770302028c2a84877834e07f40fd808510ee)) (q (ReplayFast.packedGroup 6 0x29044808389147102c60588a2101562482405d047208a186c820413b901604ea48ece51062e34223c1c35d1c5101f603e878283df249c47f892b03de2472718c225025d38a601e92be9c4f146c95f4e23871a0e2c4934e13a3720b625c0c3ef08d523a600f940911d2498203ed1b900f91b7e36f8b808b6b16b42da84aa83af075c06041d583aa12aa299cac514422b84aa28adc83af02640eb85329c1b013c9024e0980220c12703c37701111b7e36f905f124d375e9f0915c9b5b4984987914e9b4334240078d869b3b14bc30b4d9b862e20826bcc305155a53e22ffc3790bfd35ce27084aa816302c405788fe9a832b3469fc91f071e2b4a697c0d7123d2f6e97f84aa8bbf193c27485de95f736346a1820b1a110fde26883f69093099c57d479990923e1a373c7990dce2f6c88083571cd934967cd910304c2423a08ccea3023125461a889509a23344473681371be9344609c81331e09324e2469288935b324c7504239936a263c4d69545137108b6116823906960d747804d078032069c8944ceb8e560cc2674ced1078e3b5a4f4d4f3093e27a2673c72b066d33961328ce48fcb339c72487e520a1339e673835906b6394a673d07f06ba393a672c25f2059338ea538f3e8ea31e343a84cd781ea048a1dec4270779332e2fc9222997b3b54658cf6304ca40fa2bfc57f210d32be12f903099473d841358ed2992709a47b64c59896a01d2458d0f718b244723edc8b11eb51d763ae87da867b328c19e8c931ca50cf61ab833d1c95328e7269063069641ca649c33f20d1310e0218c429903113c5374c6f86d65004a814c59868a3a22375cbc50dd51d463a8864e96e747e49bf4ac396e638ac1a290048b572b5c5618ad30b56287a477c03d11dd310e01d803f1be9308e032836e980701ec5e2940897b31ed41bc45618ac208d25e5cf5d04d6415a5e1c27d261a2ae25dbc4b5034e29ca2f6c5ed176e3e6c1a48e10976f0d041a28e1a8bdb38547ca835b1f5d14a62f691690a5117f624e85fc901f01744074bb58032510a4dec525137917a62a385e886370e4418d47fd889e1ff2467c03d119d2ec600c8ee0908700649ee47af803e1eba122c0190489090600c8240863f084418f455f8abe210a5d0c043272d0ec600c83b0972b109c1f1848f066e008c24883c09713152c2a3801f095519c6135900282ab00dc338409182aa0242539c0192ac5233e00c8a728d57082c46742c7858e1aaa097c1a3025d2e1e1ef93e4823b006408e4b818dbe2b725b9cff71fea0cfc7144aff80322bfa55cc54d003e1edc3d584f2914f112455c8a80908b229c4229063068a39325b8cf5d20aa082c7244b6f80323a8476e820b1bdd2d2e5e08bb7071225ba48cc22512312cf67688f5d04be40ba599d0571eba09ac7684b2595be167c5704b1d82524d9258cc26704ba3de2584c35920dd224e44985129603006c0c84179883205e420d48a9915227da571cab91522114c54043a187424c6c8e0437f80ba13741bf4ab988aa11645f14a5594aa29b2283c63b08cf141c23346a78d4e2eca55bcaf7057228a22cac2910b291c463e08710955f16d43d54a8da7fa070a3dfc01f0f7e17dc9324a6588721ffc1db844894ab29945378bdf14a92a1653c8bd12a8a2e3a53acbb514da55145c44449950a112252dc29d043111263968449089629ea527c1a51f911eb63e0864e8487152c12187ac945f50940c748b782b622da40ec81d0c9d271600f84f50ade1f044e285e48e231c4431a475d81e21d720f7c2b303dd289e4e08b21161a54e458f4a1593822c34a958b1e84072f741018265004d28061a18f1093e31efc2f749db9daa09ac83a4895912a35a40cc8d5293af106420d83e128f511962148464939719542d1927124dd271e5ab93d2938b165c31a49bd899a15448bb860900262f524ddd435237d232e74189e328f51ece1ee87b28fe7193c8f48b7d0fe6232a4d9c8ad031d26be80b83171ae1266e0ed927893030a7497649718876113c51348f3889a23ca4b5c7f327f525a67078f8706aa3e2a470cbd911c238424a8c3391d01253e50f89af15ae071c569494d935e2b5c55c8ad315a2044c58c494995de110c514494596ae16da479c459145123be0208dec91d3175441445d98bb213ca470cbd911e5237e76a8263206123767ae905704c240ba46dc79b1afd236600c8e491eba07c480b45a9803e16a431a48d7891a12642db48d18ab61e323b0c0190ec111ee00c847a8b3700642cd48cb8a5a185a464c52f03b9231e2689176918b006c0c648c3a08635f418b903a917f410c6be81a31fb922f65d0859f1745166e2cd9054916f061c45648b19d9e09ac82348af9a860c547ae41f59a863d7c1858f5c804b00644578025040e07d47a7402580320092457c01926f922b62a3854b0ed20da23c4c0190f123d6c723820b208922aea9c8a548b3700642cd48a993f227945ef89de914f21141a883391c9522960208ea09147142c2b4856f0986007c25585370a4a0dda44fc4c30aa1227647f806f143d226e494806f15a91a6e34d89669133433420c489784020a0a2ebcb570bad1036206864e912b06940cf8f4684df09bc2344893a4ea4e8a448c87d173d223e6cd90970616424a354c4bd09821aa47e9488d898a2d5c2dc488b81320dea444cf15061634ea414c64f23ca) (q (ReplayFast.packedGroup 6 0x352a221cb3b08862caa217d3a7229e0784308842e9b8f55dc6f44d939b2609846e350939f92452413090a4a05f2cfc81750899f963cdc12f90a6a0d309fc8e8506190520e5a82fd1e104fe2f127f6c04f02e536f60d1908491b70d3482a479b91b61e6c6a481991ac136ce7f695749a1f343c0d581a11ad100a66de80291b6540f61ac83431e390cee19d8f5d096a414a4ffc9ff1ed13d6e5968b2b138654e45874ecd84b23b32672cecf19ca3d6a813d03d138524be497893f204e239a81ecb2d161e3dcc59550279ee624f2802d4250a5138963268282943b132ca6185b88603148c180916885530ad41548a1c928b132c4a24aff95fe2a726cbc1a31fc522c668481a31c490cfe19f88b09527354c6f282611b2d293e9ad8a9317a124565278de092231144227897691e72444484844d12291bd635d86f4903f12cc40f459591e616545164dab9b56067c7f847ff8ffa1ffc53b8a9108822a224aad1f312a9367e7a08b53130f06940d580d51c39201e40389851b3e25ca403c987100d367e220898a97df13642804a93a6b62a4c2278bee951b367c1a28a8c89e7193c27982909fef02b4aa44595889e2bda137c46904de1652770cff7204e40124c3c44d0876261a72fce5f1b5105ee112817a9cbf035472f49519a563be40d48ea4867f254419f4e739dee3e2c12f908896e339cc776485f80322dc21bfc19f06fd06062a381808c870d1c32141c9834207223fec7fd10bd394e2fa8e528ac3007c2b04e898ac63b82578c5231d111f1624e87c483d705740f5499b8ad2266a4d9c15b136517060ad85c08303056c0c046438792190a2c1c4c50b05207e26e881e83d300dc0f4443f95e210fc57a502f96862cec2228a40a05740ac4e84e399c7239b2811c019204540b61558a98a0572d1458a95391685409e06d80d91a31110e2218a40a04b206c32750239eda411c1038e54a043434c3ec49fb84ba3d62476c9fb0ded114e229872c904b209490f440d87ce103242fc85f11d9407e188910ca02f3bdc7c5826b21b5402e13f91689a3f340c680826b1a3d3ae60d18eb89e2345ac3618f10a00b362406b8e4e839f04e472841838306073a801d4850932524a393c3e10e4d3f6640b93589daf0054aae469d9dae1a747d084b11f393c66776826b21753b9682991291ed139ae6c88ed520da0f3c8264da39ece09e48284d91a09a09e47b14d4fa7f60862559d0611566363a48ec91d1c91183e11793fc84a70a7c152860f04a5298e531907c9a1f37840cf900a97db03547354bdb87ca4f92569cdbf04c236424c4c0db01b2343a476cbcf08862fb2475c8eb11da26220fdc1fb17b52afe0cf81991a9d2a3606a8da294eb2a34781498d802248124aed03f20ea099c7b14959a1a650223bec68504fa1b322c2c5851fa21df46ac492b81aa2482492c92b11fe4d0c492491395ae469c56949058f4a2954353958d14e9220e4418abe8d9b1b343ae48ed92262634aa2895c91d723ac4769539120a56344ac4a6d857235f2455c8ab14d93b661ec904c9c7b3f8483881a31b0935be0d081ab1add35d67ec8ed897232be457a845114552bb60d581a71aa52b5656b8ad515a63b9450f42ad855a2bb2546cdfb068a3c62533cb9114cd256e1428a8c92ab151410c48fd9aea035471e48fb9c363a4c6838e6c91db262c4aa8bdf12b523ae47588fb11da2f7c47e4ff7a0de3a1c06a8dd09feb28ac05689289fe7169456b440d96fa10327f6c1ab034e35227eccd3701aa37fa7eace4720760d1481e4fa9a54e01ec3614a8394be0f2c5414f91806e01046904f8d9eba414c0d48d7e9eeb09f4a084f6f84b633947ac4f5781aa3882117d2a7177608ba7aace0b225239227a8cf63080a4132471c8e3256a41ba471c8e31c920d347264f4d88d23d026e9cdd31ec641c40d48d849e833d9c83e81a91b112e2e98c9473066d29be917936c92f72e2c4bd8a6e97170ae41558b8a855b0ae41564f1394420ae45704f1193c61d941bd42ad855a2872533ca7b055a299a5c8c2b905562e42775c7b51dc125264b889489dc30bec2ec4e898c5e163c8d1440da34a10a42068e88867f43bc19f8e6e9a2349ac22b8d11062e3cd40998e929daf1a7425f84b522093a6600e94929d132df492644579b5242d418b90d688a7114c22b845515c1114e5168453144120964128db7079236fa73ec34906b642ba4f6c9ed15a201b44b146c5a6321b1414f48a7a1fe3a4c1a291268e5b229c39645af963216ba739cdf3068a3bc2738cf4d294e3ea258ccb191f9a09648544e678c92193440e48499f163a9409a8e0e8f331e644248fbf04d23ab2730c34506ba44b2547c989015a2a3a709ce130a7d23d690e8dbd06be343a40dc52f053a206c47a4437852210da72ec4090c9d396e4908e2307222b7272cc93d015a290272bc449172f43845e74b3581aa2cd20b3c01302ce2e5c19b45df815a4b820ead30f03aa177a729c3f527a52d9e8c28b669c9752fc23d4df7861637da6cfcd9f01aa3962686c041006e34aa0fdc1fb01b2036c6864bdb9c8e40fc06b8d7c8bbf4c3c5ed439781d653aa11fc23f24790c0620585de85ff0bfc180849728ed08fe1cb823e9c830f4c30d807c8f83007c30246338f8218ca71fc40923d138e606a8db89c6f1eac2ba41e9862e07a271ad5870ae5367614e8d9c9c53) (ReplayFast.packedGroup 6 0xc4ca5e49b380a250c24d6c95b1323088c5db498d80323164a5e496f8976006450083b0928f13741d886b30cba13040cc83170a0121ae4f18a9b042a08ba120c2410446256a3feca130d6a1b6412247e380be0c2c69447db83721e9e03187288f0f12d40d4940723951b4633f91c88d9717ec93c467b836626349624611802607b60f68d448bff06f490245fd884e01ea2e4c4c9037a2d82277c225155512a618b84af003207a42428e1281770234365867b0ef248fc05d82b30f1511e640e84e8831335bc80840fb8fb61b444d640f3810a039408e80f3051a17bc291889e81e70394960868501e6047498684790f5213bc00e87a281e70394960868522d604742bb801901e603ec25489331b8e062430844a98a4e4a320c4c37d003221e44538309142903ee072828d023a007c5ab900528bd03ce07292c1145e1a12072d2c1023a00641438085110e03ec072868504fa0a044f1916910f2229c4998dc70c22069c1848bbd1ab1039604292c101e603ec08e8287110e0392079c4c30ade006400f811d261a09f48058171095613942ff40e5803215bc04292c101ca03c440b88c1258a1e9c0b88e8301e624ec4a0893f11ce04542e486510b3e1f8a072c0850032039207dc11d050e221c04292c10032062425485fd0d0a03ec13e8933019a1e1ca5688c10d991e1e8f086eb0ffa2d4a2fec11d050e130c2efcb4d046912a608e8189254e08c407d9169113e047465941e1823a006406684a903c2492c305930d04fa21ac00e94848953047425485271dd2492c30582350c9e077c13f80230f5112a62ef92410951177e00c8917019a04741188a9d015a031454a8aa5071e426471544a9803212a406641e1803204740f082331366139c2fe84a98bbe2a920f0c54b0a8e047400c92ed03c2006c55284a90bbe1e1c3a145df86fa2a6448b8a9d0552113c2ef46018c020acc56447d1898a17d41f684230fa123b683e8d8911da416a084c3f50211240625c831313b123de047945d26364c12415c9930ae520969389530884718b4211463594a218d23b4c2f900be01846b047538a823b723a4c96f07222f02387c06f12411bb625d8dd68d070b84171848d1c1119065c1903d1e0a0d1c780462b9ad20c5c7fc462991ee0b722f2c03b27e242ba2e3c40504f20f4c41283c70616444a2e2c5f926ed16c69eb931b0f1511f622c844f168511e6248848d1d325212223c01916351096262862b0a8e15a4211cb571ae50d9e02481bf14fd0c76164882a81cb24cc072431b86c24a620b8c94702e10a6e2fd9274851305dc8c240cd819a2642131c64f0ed206148ce40cd948203345228653120243341318a430512285c036952b050e28c2144c263148624040668a4514820a2485e8a3084c743344808a41019a29141318a3d022a0a6c0368b5484c74334520890104c60a6e3418a1684c729040668a450ca611f43a9874900da55ec5aa8a31028a28d42f080cd148a290418d82eb28f60e7c9c38a3f167e108a066ca41019a1c8450b8a35218201cc48083671486429c32a831b09f628dca90953125ce4c741758a3d0b8619042e385c50eae1d4c3ac814b028a51ec96691d10e1e1e3c37687490d1203841cf8a3f14660c742f2823b084a098c25e82c705350d9e2238367082228f21b3ca4121821c8450b84470b620a1c5188a3506ce1a3c34986e30eae11dc21c84790c5228ca51bc721142e290432a90cd2a0a01b448047218516290c3418a40888f29042238a170516290c341d0c7146d111e8668a4114761a0c5218a35050e28c496e86930eae11dc2238a368d0724040368a410caa545498e4553822a4da21b3c11521c503364c88a410ab638a44808a39019a04742a98a3500de4b648ec86550d061a2452187210eb20d9c23b828b146e03141ce8349010a3452714c55b1c51433652090c1a18228da863d0c1050a4ccc4c850c1871e240285ec1130fde28d285cc6550ca62d12621c3e1020d072e28d81ca91df310c477503386b240ca502c4e5140942c61e38840a15f00ec8ae46c3955a1b0a2c1c5f50b0507b610981ed258128565918b1f0ca62852744ce89083142b698f9361256d176620385d8a1573a2412148c59f52231419b50a99d120a426eccdd9001e3462277c1eb09de4092853c991148228c4521806f27152e165c287fea127382c68481a91ca1074e0e98bc517a936ae91b90929abf36ac0d581a11abd421682b8d8f062e42126d7cdaf21760c5c86f45cd8c9e0a042e648739be621cc707411f948227345a0811f16213c6678c8f8090ef123424888768a5b14b421691ec9f1b207420c4f45889e110a1e1c3ff080e0f0a42ec61f10ba421a6ced07f0c3a42024cbd30d1b3a193a455c997115629aa55fc7b923cd251e55f8f448dbb12ec36e89e689d313a4182443f887e28aa453cdb31f1904ae453894702553ae676d8eb91a4d4296842825d2069425e28d8542a12b441c6f5830b223140b675f9009079e3fea7eec70306451aa6354920e85530aa48168a169bcf399c2074d6d9bce06846b64ca19afa3f7402e903b1afa32848215093a106379c0cf900e9fa309a478f4543896e150c8dc91b29a4b424c6928317152539861ac82789bd339841a590ee91db23b43c84aed89aa4efa48acaed1229364e6a58fcf096e3f426a5c4b5096212bc7e946119b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c5ca9e88aa8cff3b2c3ec8f22800f371479d90e71d6e12d476f80191066001c4c68e051e1652e435a87790cfe265447d8f3c8cff37144ca8578800f3b7c00c867f21ce3adc6e28f3b10662634785949d1e7a15e4503839d1e460d8c50487750efe1c0c35d8007295d26364c6867f010a439c75b8dc51e763b7c00c94b904f21acc32e81b5078a19fc6e28f3b21ce3adc25a8ec309ba42fa33fcdc51e76439c33f8eb6906728f44198f0a947b26540258f3d27f238141af8a11aa7e3ce2419c2d311563c5c0328a7d106626365238e049067007c1a8835d1e7a20cc79548aba1ce3adc7858dc51e763b7c435c043096a00640d394af2612254a42bc4b3035652648c8895290670d6c1a28f391e4651e4292824386d6284423c417d9dbe3cec00c8787239605f478b86b90dfe090c2668a07293a3c8c702834929223ce2121c4f10ad63cec00f8f0b0f220f145828f7d1e46090c1a0846b1e710bb61be82ed1e7a21ac702883310ae34f2419c4b9069e079441980371c26146c76582111d6e211c76f486b85da3cf41a7883306fa215c1d18d3c90af37142bc42ed9066215c702835105da257a42bc1e51066085c75b8edf0982010c42b8d3d01b628040d2891f00be457417e8f170d6a1b64120485780863b7c4198dc51e76069c4c684db09ba3c5c76181b510d520ce18a83131a7a371479d4805896a0d5c8c786aa8cff069c76f42ed81b23b7a0becec30346017426e8035096a22ac1be8833295e16cc358917b0e0605f4402867f1c0a22e47858051140e0b8ca4e8f23078a3cf451e953f07ba3ce47998347293e107c1768856947b068c26e8035295e1acc32e8d4d1dbd19fe7618833100a00d40d194af0d6a1de445584b50cfe3cf447d8d9b1e1523ee50394951e4520163c38f168cff00d476181a3106652bc35c867f115622e478584cd16da52440098f391dbe03544d18f171dfa478c4028f229173068c01a94af0d66197425a8317117122ae01a8f2b06323b0c0d184dd131a3b7a448c36b283920ce00c8ede8bb3149421394f3046e008c8eb43658ade0d9222cc5d908b2113453545d999022eca2c9c54f0ad60df41458285147a221c448869b11561e94056845911f6176420d8593106517664ca9187293a49a46ba826b1c35164e00f854f0516221c2eb83ff0f6e17642c981af023123ee1748a9f020e205c7278e6d1d260f149ac88fb1a3206bc40f8e2c947b153c14585490a9a0e742ad801f147711a420c87b3903a1ecc45148b7818a391a0f5d425298615440f585250c1e0dea451d0a910391ece148842b09e20dea2d0c2fd051615dc2ad900707d616822e0c8a3230e152c9df82fd0386153c3d9856b116e151c2e09177002a0b944d0c7a902311ece8c393bf038645dc008801f0aee0b5c94b85ad0f7609f43d948a383b6118c31783030a96151c2a782fd003e0a2c14288a30ad63e32451c577202a156c4d088290a6e211444844438932007c10093a323a209520edc2fd032e153c18181db088615dc1ce8833003e42aa419c28b08311fc63dc8418888715ac2ad811d0b42238c29b904d1c9a41c480e8fe083b70c0c2a782fd036a076c2b5855b023a1c94471828b050a14dc44841db8606152c2a3801f0fe2076c22147f18a9e151c17e85770b8206bc92881850c12182c9768f75004a153c3f848298aee156c2d047f186e616ba181c54f01890bf628882fd168e15a43f88b57037a0c0a3f8c01f0986142c17e8b89095614940ab45d59a2a36d41a28dc88a474c34350438784d63952181d30d02310bf617e85690ade06f418183870a6e3dec1bb809b04310e1e00f85690a161444181856f0fe24cbc261836516ae4c3400f84190baa0e1c3ff43038986142c18144438486106217ec50b09860bf4181ca390606127c29194c286e703342218f4516510c0e28585110ade2e2445183650ffe4e1c41942fd947215bc00f87f10ad20bf4a4e92cb0bad0bf60de856f003e1fc42a48569265e144428588290bae47ac3ff833706e60d94703853705fa0c0a414c549098615a400f9177002220a4324847923d60dce2a4856f0ad24cbc3ff833706ca0dcc29b4829898615242b78569265e007c41491eb0ffe0cdc1b28537232a50aa181c56f0ad2007c26184ab07c210646f3830323d60cdc1bb4523803e16d42914a398a22106a51ac07b1a9d20ce28584c3003e12ac5c48b8486cb007c419842506ca28d40de850b0ad2130c8d08a37227a3ee413090a0946f007c51b4833898615a400f8833227a0d942858a35037a3ee413090a1146f03ac4389060946b06f4a7148338bea22321b2d13d06ca3c9c13490ca86cb51247dc826721950bd6381865900be0d9441982f490bb44046f1830b222d200632988009017202c42e8d9c94670a2c20d44a9806e12a2518c37b073928be1f7944b22a500b604c802c820b0fbc082486580322194727820b20fd288e01e94b6942f13142c387aa9007097c722444180a24ac221dc43b15ee110456e443b8876200a50ac0f514451b0e18c8d2e8bb717442ed828c8c4b1edc2b945218c620fb431294c3284a1484a0d84cb09362da2131c5470a96007c2b582631cce4a9c8c286c3030a36b231bc96317360e3c5d54523893618dc2a8449b8a46126a3e1c4c3003e46c427087c30a2520e61ec8838940300640d2890e93b3) (ReplayFast.packedGroup 6 0x67ca3f43bd87b60e821c9c3db077a008c1c9498d841a14640479217263623524c4c989026e04cc74a49899cc604d486c495380de23fa3dec19f0f79241e48f8383159d23ee45f8ca0919b233448340c984260322277d18712a6371469d85c91e2a0c2c2fd84c9037a49d476081bd1dba067c48f80d51c0623ec76490f509dd254e2e485fb1b8a06f4784925f1a5a132493a856f1d7a254c7818ed11312067c48f495392a6263418791871a5926368c38efe92a7461c7814921837a4c8248cc03113f923ee0de920091eb0fac77b46ad858a1ab2464d1871dd905160a2875523ee4ca243dc8f510ba36e41ae8d1882bf16240af84c50bea14142dc417b80be05ea38fc87b06ae0d7c38f88fb11922464503913922662e541704919a22a22ac88848fb86ae0d7c38f8ee311932324503956891930fac89c487b90f6461c70e48ab972a0f8c8be8013002a27a243dc9190d0e232238fc71f06860d2c3098e6f115621ec47d8919a312380247dc3f7119309ac74d461390f61c7c1a188c9020a013447d41058e3e0d0c46488ab10f60414882861311f73c1c13290b68c27512c30941058e3e0d0c464887b020a09ac7834105820a22aa464d527115721ec38f834b06860d1c87f8e9325ca46241f88f3504d6452243dc71f06860d1c43d90ff230e3f2243dc71f06960d0c43d8f9d1cde22ac54f8f0691571c7c1a190b704d2096c88288c9212121ee38f834b0686549c8b894908e3f1c7c740835f224e14d46f483f90e3e3a041af91270a6a37a478f91871f620fac9f3887a8e3f22ac877835911f644bc89383ed0e3d23ee45590ef06b2449c8628a2f1fa1119e477846708d523be1f68ccb0c5a2282464c3ed09a61712082d44b020922ae45591891e3d22ae45591871f6122ae9d7887b84d644ba176c4bb05d908a625c822890e312cc4a94859869e40ca3e0c2fd0f811936326887090a70b4c477483384fe2f0a0ebc1d70189208671f887e903712e470941d5803e07523fec6dd23a91fe68cb8b8a8fef0d64720464b8c96206a3f8c147041d1f3e287850b03a91b762bb82fd0ae91b2e02a83e9251d1b0e2ad85368c2302c4066954b122d032630880c88cff102c55646799cce1fc20fbc52702ba130c2a782fd0ad2266c3e184e70c1607dc46445e58bca2c6c00c8a69018a08fc3fc466785fa15da2f2c54f17462e7c4f581c714d116ce266945a8ac73bb41898ef8888b29945cb43778ac60dda1e0c03911aa04cc006810087434fb4213849f28960f0217ac36b2a050bb61a5808f13ce214c28c834b0416179422286dc82f7023c01880d705ea54d20aac3191009001e0038d3d00c63cf476f801902f6381401880d502aa3cec2bc84af0cf23c5c1208f0b140e3c8c1a583a084830d742544155800e34f476f817b1c0a0354018801900c63cf41208f0b05da3b2c0aa8eb7034a20843e7884706163c8c79593ef1e2d05560318f3d1dbe00640bd8e05000e34f406a82411e160d7425c85b30cce482400481548ccf0c2c2e48f168b6706f42648edf000e34f40cf829b1d850bb61ae84b9137509060038d3d1dbe05ec70280d500c63cf48c38eb7034a1ff20bdc2ed02f63adc2d984c900c63cf41208f230a323b7c00c80071a7a3c2c0de8037097208a41a191ff0eea384c76586c70e060c2c77e887b1e2e53041b18bbb1d8516ce1208f231dbe018c79e80071a7a3cec1768f0b068612a2176c17b298e3ada120c17b1d6e05f60278d8082f705ec78582411e464a6c76f801900c6001c0be8d3c848305ec7858051000e34f476f81a50032018c42c803522ba1ad43bc8f3d23820d1c508417d9e7615e43c38a071e2d05ee0038d3d1dbe069400c806310b200d48ae86b50ef2058479e884704523cac791817b062e0c2c79d8f17140a4fbc10d87f682f73b7c00c806310b23cf40038d3d034a00d48ae86b50ef208a47918099108e3cac20283591e7234cc4f091290c9e0f1433340639dbe018c0cb80071a7a067c0d58ec31e76139c365406380c6381406280631c0a05ec92f8eb71dbe00640038d3d293a3c2c17681411e561ae42b7817d0dfe52cc79d417b9dbe00640318e05000e34f417e8f3b02f6085c75b949d1e160bb418b85b3080905ee17e8f3b1dbe00640038d3d02f63adc1208f2b06325582120cf3b1dbe00640038d3d23961ae437f80631c0a05f4a59949d1e1505ee03193d91c09018e03180071a7a3b7c06a82411d86017433f82fd03863cec10984dd02f63b2a33fc241000e34f476f80d500c6247c36182131d6e19fc79d85690ade17ec79591d5061e3c5a361cec31dbe3b2c87a89188483001c69e8edf01aa018c120891f0d86084c8c388371e160c2c78b46c38482018c2a68eb70cfe0a6c79d467f800e34f476f80d5124213d436185b382fa3caa120c0071a7a3b7c03181e505fa3cec0d78eb70f0e472c78b86b50db203541204063800e34f40318f3b0b663adc76f801901aa2e64aaf8f0a8b67001c69e80631e7605840188edf003203543c38917135a3c5a031c2fd0ade3b7c795801901b2245a003c00700ca3c5c455899511f620cc8738eb71b8a3cec00380631d8606740328f1709b6016c25a8f3d131a381401d86ab041616cc28d8519044619fa4c6c8fb0fee001a47dd0e7000e019478b88ab132a23ec4598e0491f702741104007800e)) (q (ReplayFast.packedGroup 6 0x4efc26880070096025475280691df654fc77b863b0c36030c6f9835f0416088459740c3812a3a940a880691df6024477693bf09a2001c0618eef09b6012ca9f8ef726620f7477a8643229a3bc2061c09117523bb204ac8c90123034c77c80691df6024477980951d4a3b3c18981a70fa5025604a8d2b24b6030a048c0951a56030c92d8ea51d9e034c77c80c3012a34ac0348efb0032069c43581411dde1ad427882f50ef20242061cebb00d23bec76780d31df213740618eef01b63a941d8896f0d621acc77886c722f619740e489d91d8a4fbc77941618d8e45ec0e440db9d9e02546958ebb01a63be406192631ddd030e0348efb034200641848061037e21c4112876b0ede3b1432c87790eb608a41b180c281a702546e28d2a818715147784095812a3a94061830b062e3bbc2e48ef88187025475280691df612e476780c31df209042548df306860c7c7788ec51c623aec45981af1fda123424789bb0321030e04a8ea500d23bec061835d01a637ca061c0951d4a132476780691df6036c6f980d501863aec0d9829a81b7025475280d3809e17fa061c05d0f7902de00c8ece812b01a477d8ecf108e3bcc00c81a502821ad43bc86b10cb202541148ef11d9e047400c80690dae0e7477783630616017c1798a9b08024ecc20c409582c201a477d81e51d9e3eec10d8847034a3bcc0a086b90dfe0254777830b29f644a40b18359078a3bc477b85451a661dda04ac1410d6a1de40348efb27de02461148ef081030f4c003406980d202dc7794069810201a47678019126a024469580d5018a37ca048c37d010201a47678019010a0a2c1428f5a810302dc7798095018602dc779809101a6265477683091dde1534611801f00ca152423c86491d9e02140cb839d00d200640da81bb27f246147528219236a078c13c83c50101034e69580d31df2030c0488317292e3bb2069c371016f02dc06980c380d2179205bd497012302dc77c83711d9e0244a4e8df3016e3be49f18d2b099a01a400c801f06fa14dc1b180c31de20ddc04789190cee1c0c19383250a2a48b4255858b0b1e46c2061d49d27c63b3c6f98d2b01aa01a400f87d512be0c3c77740b781222654061949d1be601a476780191a56035406d83191de6281c8c38ef11d4a02dc9ea94b881b73b3ca4e8df31a560354034895e818752746f98ecf00323bbc4ca8d2b01aa268c8c38ea4812301a40488ef301a61792048ceed00d215bc77c80c301223bba061c0c3073a0d8c2b78ef90a9e3bb477b80691d9e0dac77880db1a560c5ca5981e9173e2e8c37b8485087a3f7206dc0c3073a0dac2b5854d0a92153c7768ef700d2007c0428065032e11e406d829105f6076c1e283c7088a21fc77a41db80d23b3c00c827924ae3a9206dc54f0ffe3bda061ceed1dee01a476780190186034c779856f1df22cac18b8d2b010a076c59784510199034e77683150ac634ac17e8084818701a42238ece81230c242f240699d9e02442a7811d0a8e152c0348d2b132a3bb40618ef705de007c33c40c386b60d046f992b31de102460348d2b132a3bb40618ef706b60d040488df2818701a469580d31d4a012406d8217236a030a06dc0d31d4a036c77c84cf00d234ac4ca8eed1d9e007c6f98b7106a2149477985510ad6084c92d8ec51d76068411281bf1dde019412141bfaaca21c206dc0691a5626540df882f06ce15a49c18b710ade0de417b40d380d234ac4ca8eed01a6036c6f9835106e315bc77940db80d234ac4ca8eed1d9e006402287db0fae3aec76283b1044a1ac4363876d0121034e77c80691a5626547768ecf10d63bbc0698df316e20d4436b8ef281a701a49fc8d2a812343a4778406980d2133417088f500d252748c38ea51be63b3c00c835506923bcc778856f140e3be43c38eee80d33b3c0348197033e06ac0d28ebb1df23a94960854d104d01a603493d91dda3b3c6f98b7106a23bcc2b786d7073a3be4777836310ad01a60348eed1d9e006475281410d7219cc0628df316e203541a887e31de61b5c77740699dda27a451e8ea509823b3c0348ef3062a0ce406d8ef11402247ca0e805f1dde0dc43334069842a3b1476780191d4a050435c86730d62196436384c102a201a4686860f1dde0c2c02f9417121e034c0488ef1283a0d8ca4c80958ade3be2048c2c3003230e461d80950a3e195c048810f2679183e10a8ec51d9e00644488ef10eda089475d860f050a20da51ececf00323bb475281410d7219cc6f9821916e203541a887e30a8a3bcc1b58eee93d33bb47678213042e3b146f98b7101aa0d4477986d71dde0c2c4f48ebb123e06cc2c94a118a9e20aa3bdd269068e0d7c742476795c23c4c5108add1362079c329954c8b4f296431c40ff8be203fc4c744f992da12449e440a387da105436b83ed080e028a18ec77b0ece1dd4258857d063a13e42d34a09880e50ca039c19700e527f62a792c093d73c5409a8e789313401c2b948cd826a378a323c3ed0b8913be2fd81bd099249d42e484ef037a383491592ab119a0c2c3238e79200203540cf88fe89df262427749e981aa067c4cd94c50fc513be3e684ee931306f470689890bf617240de841901ba0a32039cb6300e201cc478488d8ada22324c6c34b13190e4e20383928167035405949bba54e47ca4d6c0c70dae32b24cdc05f09be) (q (ReplayFast.packedGroup 6 0x29dc07a82b900d62f34328859f110250845e48bc703422f148f0804b0bba21b20d0cbcd171a2f7c1428b74831325cc56e823b16b105fe4e9823b11e1049600c8afe820b25d456f823b16b5036e29a824c81a7153c9d480c38a9e1eb42b940b98f120afc06640b786d60bfa04ac15b24a20da43278193031e1ee49a6408b832e021404580b90342036c06180b7012a00f400c8685032e357c0698dab0f2a0d743c193010dee1bec71384891ac61cdc3bc8d5b237a15040c48621253a4ee46878d23002a26746b380e1941a0eaa069c685011602e40d080db0966030c05b8095013a00640ac8197099e5124960821302e649642a48d5b0026233c0468d65144615ac1a2835b1ac6343c8f18bd51a6613cc1b487b9051902e606180b7012a036c0458685032e357c05c8d6d289234e4134825b031236642678173002a27f449c828704d902e66af8d6b013a00640cb879506ba1bdc380917b0d02034c0c4929d277234e4936801511aa02e4004823b0f06096c2428d9902fe09cc49c40d38f2a1bec3bc835d20cd030e05b80db012a022c34280e1031206ac0cf80d501863afc0698013013a0b4c00c81971abe04cc082900f0f2a0d7409241058bf24cac4fe821326da29bc1ba8b5714ce234419f40e1811606ac0cf868501863afc1348d5e81a7067c0d58019032e05cc267900f0f2a0d74380868d0d02034c6af40c3832e014c94e81891abe0974a5d8fee816f036c0458685032e02dc0d5819f01863afc029929d03120f348b9900881870b4c07883d9205a02ec0c440b781b6022c34280b7018634e41ec83cf031202ec6ed40c3832e014c94e8189079a45cc6ed40b781b6022c3428197034202dc6918053253a06241e691731acd02de1ec83cf031202ec6b3409581b6022c3428197016e025407081a1018634141ec804f27720622070c09501b602dc0458685032e346c02793b903122a7c1ec8d38812b025406dc08b0d0a065c06d81ab033e48ac7fd40db81161a140cb80db034248ac6b040db8d0a065c9158dba816f022c04a8d5f016e030c68d8a9f1a71030e04581a11a0a2a7c69140b7812a022c00c8685032e02dc0618d1b24be013c6d593b9031220b430e90971aed030e04a808b00321a140cb84b30342203468286fb24be1de44168dab289e356a05bc095011600643428197016e0684682925f009e20b47f68dab2772356c247834306b2062428d8a4d1ac6343c30e831d013253cc6b340b7812a022c34281971a36013c9dc82690311025604580190d0a065c71781ab033e497c0278ff1201e05cc9dc882d091e12440c48fd70c3a097428d8fef153e036c75f408b8d0a065c045922b246a030c05b8e5127b220b40278fed244e420c45f901b2772123c24881e50a360254852861d153e3ae406dc543020a47b498c944b04a902de061808b032e1a149159235013a22fc05b9083099e4b044fe821302e6004c03983510de238f48f18bd50e464c644bd40b7917e022c0cb8685245648d405b820d0f2a0d7438086fb0d1a1a043bc80d31d724a748de809481a70f0409988108187022c0cb8685245648d405b81a30f221bec3bc80d31d7253f4a24929d03ca3fa404a80db11620d7406140db81a62a7c75c40d381b6034c04a40db8116065c342922b246a02dc3c887010d020c5c25981a309a64cac7f681e51162036c7f180e7117e04cc183806d04b602e47ed835b0c8e3f9206dc6850177161c14740b7878a022c34280db1d720f641e78095017602da06dc6850116065c029929d012a0f348b980b79b2e41e2045c685032e48ac6bf80b71b1e4a7475c808b078a0f3c6c380bb8b0e5342045cd8b0d0a065c05b8d8f2772013c458932b03ca004c94e8eb9245635fc259808b1b1a27f410988bf1ae204cc0468a2306a20d141ad8d851b0636242b58d3316d2221a045cd8b0d0a065c6ae80b71b1e4ee402788b1253a3ae445f8197245635fc3ca87010d021bdc8bd86fb06ba4cac0f293b9005e005425984dd026602ec46a80b90012022c12d8d7b0b1224e4139817f0f06145c11586d30d16038448085f90c3248a205bc597016e3ae4069c269117d02de0cb86851b1648ac6bf809529fa014ca2480b71b1a2a7c458835d0f2a1bec3bc81e5018746f445f40b79afe0f348b98d86812b363c6de8fea8123216488f83412275012e0258ef901223bb494d804b1df202447768df3012a4f8c6954095812a3a940348efb016e284c76740b781223bb40258ef9098e02dca488ef6816f01a477d80951d4a082c1af86b50ef201a477d80911dda1d8c34380068097025475280691df613d4025895101b63bdc05b8ef301a637cc17680c31de1034e05b8ef301b63bdc04a8ea5009634ac01a84f512a201a477d84bb01223bb406994af0d621ad432c877925424ebc24780070c36466c7788a0723e627cc77740d3812a3a940488eed00d2034c77d40b7812a3a940258d2b036a02dc8e541b5812a13d4025895100d23bec6958ea501b63bdc1a986b30cba522c24280b70479036e04a84f5009625446958ea500d23bec0da8ef301b637cc0aac1552612279a0dac09509ea012c4a88ea500d23bec0618ef10a32036c6f9834b0d55036e04895271dd9034e0f281f310d23b12061c04b1a56025475280911dda01a477d8a071dde1e1c0f2820b088237ca025c0911dda) (ReplayFast.packedGroup 6 0x5f492d8c0c80930124239847105e6476c178805b18f233f40d98082852b05f4606824118c611cc2388a9f000e0a5437b865905e6476c178805b18f233f40d98728852b010425c82d905b60d0c1ac83c5079e338467c83a119e505f61208c6308e611c402f82f30e0e1c5c14a8c2d053609dc0be8ce085370a54616847308e2017c17986590ed6331c94d8cfd09b6353464e429588e611c402f82f30cb21bdc1208c63006209d4149d187198d09d625c947c8483090464e424d88e611c402f830b05e509061508241198e09d4358870304ee338412684bb04620a3e36b8cd484ef0d0c7b84275849a00d425d8c9d003206948ae4241849a00d425d8275185a4a6c67e81a904ee1ac4120915c84ef0a8494d8cfd08e611bc23886590e061cdca4c8cd5140e338497285191ee20cac1e28347001a33e41d383e319e509d613a8cfd249e45fc1e2800704ee1ac439b8d9505030f746794277849a284c64e427584160934150847323961ac432c87032932427c66a8a0719c109361268c0c84c7331c1ae8242833b46d4637406189b611cc238819d00c2457438582f8849b3f64126425584ca32da126ccb704ca001a121c0631939090600c8c9c84630064021847308e2069402f830b22ba1c2c179422b88e611c40cc87c8820b118c08241ffaa4a3e820fcc3590ec5052e03787570eb21a4c344812102964baa0f9d0070db907b60a7806283d3193c3048cea83b70aac58e41d1803e10920e4cf3f1eca382c7b08f590e5e350a0dfc9eb222d06d625d91cf22b9068e71081351f99068669d88cd1a39062e07a932d19ad06265d2896307062e6a0c1c60909c102061ea808082ff4114723835d207501d603a84fe82d7392c3c441278bee0c6a049c2d124e9018e031817702d6049c072811d012600642bb828b06fa409a031c0e5023a08d4031416b8032039449a8127161e024c27a851116362cb42e589d51655049e1428092819f004c01180ce820b3ea41ce40e580c6024c97a8285051603944fa89df13ca09d44548999055604a4aa785f10a9e092400f810502ee06bc13b821b0dca0714377829281cb018c97a809305160a1407281270c32024c031801f0aba0684069412781260a140938b7716f2563452b4127824e2e3c5e88a79149e252a093c09300c654e41be81258aba1b72082c2350f62264a072cb7512e629dc5e681f917190366131839c819f060c11a40938126018c00c80cf153a2b7497a8ac5144219544d881e7055656349af8ae10872153c06c85a6819f0214031855d0126178400f80cf250e022c146828104fa062c32788ad01ca221c97a86250a9a299c306826f00e61ffc6d440cf80c6157404985e1019e2d942ff816b25ea0a3400a94eb1125033e0498019019e24d44e18b2b0caa033407a81271635033e04985e100c604142a6856f019e2d345b3937e820b018c8e9887501261784146827d04422a7c2f08b4d098a0462067c55d0a6e0e7494b91d322da49d41188213010a05c2049c1050032033c597809315c1033e067810500c600640bf82870312024c0924189938624cc595910f161d024e067807300c6024c286850902fe0214082801f25ea299c6d2839d254e46140e8828722d621bc1488fa882ff0df429b828716e50416067809300c6007c2ae89f0819f024c0318019165a033c53c855d0a9e4b245c7827501b30aac07a804b153e482c11040cf97a20064596806312ea4bd45e68a4f171e29e43298a8506fa036457e91d28127018c00c8093019e2cb45e8855d0aee4a1c97a837d0a6a2f345c7860114f1033e0498063019e04142ae857706fa049603192f50a65041603980cf00c64a1c2ae857701164bd41ce808514ce0a1c78892a7070a026c0f68d46819f006449a811d153a2cbc2bb89c306fa01b4066801913864d9c5954093803e006404985730a9e151c2a58935153a2cb43dc82ef259a021406283732582367a049c55d00c7018c09280930a9e033c08287bf0f8a15cc52c85570b51033e0318125012606242a781a302fe195406785730af220ac138837d0b2e03d421c8825263a2ac40d5892a819f018c09280930312153c0d1801f09ea033c4c985590ab6155c2cb85b5104a272c5a5409380c6024c4bb8b5d04762b82067c4f50346018c092854f265e06241be88250b2e18ec21c80ce8347018c0d18908819f018c0bf95310eae1a4c66b8ab100e624aa031c0930032033c0da8935023a2cbc36e828b0e422cb407a80630ae62c6c5a486970f262712031cb2d0b82152c59381070b4607fc03141b58516007c03581b50a9e1c4406941b5836a024c5e741b580d61b740678093003e06844c480d30b2625dc53d8bd101ea0a520d0c2fd09ea1b741be801f03421c445e841a1803e1954a9887570d261e3c2f385c3018625dc53d8ba300de335a067c093003e006447889f913860a2c2a7806b13ee15cc4fa82850dba030c27a837d0b86275443e4093803e00640d081b50126270c4cc828b00d627dc36e859f06fa033caa2853513ca1f3c2b94093836a0a2c0df81a1036a01ac53c86dd06fa024c1428a56837f06840da81bf038f03d422882b91286471406c9546837f2424ac6828b12e906d60d0817f036a071c48441b58c321d9c0d181a102fe03d4329823b024e2d420bfc17f1361068e525823b144106860c4828b13ea)))) (q (q (ReplayFast.packedGroup 6 0x2cdc208859f1681029608e801908e211b42a8801f014a182440e8b38814b11bc2368b3a8043012404180a500420a4c15084cd04824efc2928a0716da4b0c1ee82c501aa005c238846d1bce260a162c00f18090a86174918716bd0a4e010804901060ba48c38b5f004201248c382e905260a56620826b18ad0a4e0108049014a4b0c5b68063099a4efc1a48293001e30141f18c068527018c1a484cd05d2461c96183c505260f74a488cec8527023c0f2847308de45943a0873b0d761c5c1958481052630bc0d290ae852709a41358c50851f023c0b291ab1231090626682e5230e015c0cec26b059505461c982ae81530d140b28713293500860a880a503ca020c024854d00c6152412082430ad615bc0108c1d184e30a41a08c2101522fc495d8c1110d6067460f40a988e6215c40f8c1f160a304a010c06308e611b40108cc3198212c41a48cbb01520a3c5fe80d5062232e41b58978851f12c495d8c530076069ca5786b10e6e459465f8b4f038a31ac0308cb88153330c14780d501522ff495d8c53034e52bc35886b30cb2197417885011972136417a428f88da259a010c01f00c612f41ad8345007a33d466d82551a0e219c0108c5d19da1be495d8b7d0cba301c25581ab17dd09561848317199e067460342438582129c1ad860284831524052806302a2020c02482410582180c1a2803d0562090c2158427055e459443387410d76095429d828185fa1f0a12ac309062e52e411385e324c60b2a121c3310ab60de416887fc848315242a7854d0106090460e84690ade15ac0418c29003e0124238846d073a1ecc5d68be9062e167c5f884a117cd090605281510a9a15242b5856f0482018c2a780ad08da2a04024847108da2a44543859f08222a3a120c01f08e611c4236824113061ecc4bc424188de11b44c241518a9e05441e2846a82a3020c02480a502a2307430183c519820f5c1e48c3d197e03b40318349048232ea0a8c3d302a2309c03183d3079a33b40a180ed094e0f141a28cdb048315ac41041c5880e02da0a8c3cd078a07940a882c1184a17640318c2105aa071460a87350e3a1c5436787050eda08946098493183e0bc411dc56f18510716237847108da0574293823a82a30f341e28151038a018c16a83450482320c2ec8c7e8483007c109824119b228d4a89842b11410906293846f08e211b411dd593175e2eb42a684291039071624a82af00c60d142fe82b082a307141e68219038a0544157846f00c60b541a282b10a4a53cc21391b512ca03542f14151899e007c1e2847108da018c16a834502a214942ec86d71bce2eb20a8c01f08e211b466c86c52b262eb45788549103902960418049014a084c60b862718f6461c6468151078a0f4c1ec83cd192e30d464a839d0bb2564c206837a82a300f425e862702a2324436b8c8f0ade32640c5c309004205f68e382f082a33e9ca4d40a5814a01220a4c46f08da0d0422d414387a60f6462340838092020c0628217014b313c1338c8a81430c241784083818a4be4041839d293a018c2b7856b013a18fc238846d042e15342a4854f01424c640528b9317d21e7c54340a5803e207473388a3052213c4445944b2596103c3f9837a81430274237814908da2ebc4c28a0b0ffe2a24037818a8107189c97c80490106085c1658267018d020e00c847308da0474598893d254e2c1c11d8667154901260248cff014230b497c80a1185a012467f8c891fce0a840248cff014230b464e8019293a331c0418c0d09820694118814119aa1ac444887030e6a3382050c24304aa3384150828f0142318c8c38cc7009233fc0418c0d054211cc2b78cfd10ae3272050c04919fe09546708083181a0a840a8824119124fbc66a817d198e0a0405080a51346050a0bec25519c20a841208c8927de33540418c0d098205f2120c08d03e2054412a8ce1010630341408cc7098209040418c0d009233fc1508b0523c60dac63c801b248622e467e428184aa33840418c0d0062012467f82a105d24b0c5038007078a3354162805f05023654073866084ab012467f8295198e0ba48c3800704aa318a041c2ef0542012467f856f19fa020c6708995198e0a4c631804303fa322439a8c9d0dea1c72177cc2d009233fc0418ce1132a331c14ac3450485020e04186d705410a4e04182a105261b5c6704083809233fc0418c63099e4aea149c04919fe32744ca8cc700c60d149ec8c2c8107012467f82a10106050e2b78cfc810733540248cff132a331c18482f10e0e196438b86f71742050c67080830e6a30b40fe8c888287012467f8995198e050c67c8fd90101050e0248cff05420f14238846d0bb22eb40a1841a848333540bec2311939020e26084ec80930124150808319c20dac0be847308da2e9a041c24118c60a4c64e8019010505f6024824118c617240be426380322cd2041c34301063dc20beccfd0482318c0be8c0d062e0a4a0bec0490482498c6314083a30208a2024c24118c63354024808319fa0c241888cc715da3032041ccd50092090463184c9010630b49508cc706164aec606408399aa01241208c6301063034185829281074f8c13140498482318c0be8c0d0092196437b808327c6331c14a8c2d007a09d2041c17d181a090463180490cb21dac0418c7909be33f414dc4af01161402041c24118c6) (ReplayFast.packedGroup 6 0x4594177827519da09ac1fc8c44829b51ec8c3846f08da2f245f08baf16fe0d7c2088beb14161e141ca814d0e1a1c2435d866313ce459462d439587d6333a0a6c14d0c7e11c4198919927264f3c9b141b3851e042c024831b096e11bc238846d19760e541d08cbf059215f48b287410e72198c3678705073a0dac65c833118d60ec403d88d317ca31f4a3d851b29ea122c11184d909b6063c0d98cc287630a3c65d804906360e8465f839d06d6042c8b2873b0e9a0bbc660839508da157c1d8846317822a04056897e876311c423683b107822f1c54380ad13050f0665c8cbf22ca1ce4382815908e251ec2088de70992330c9e78bfd03760a321d8c46d21862f8a1d0c10b06360e84660839386be11b41c98bc087430a3c65d810b073711bc236842707b62f821cad07700910a3e085804906360d2c1478292872711bc238846d178e0ebc5e4437787b62f02147c34b08e6427c38c874f1cee198c8b2846d06ee33b4147883f18b90dde1f58bc0851f09ac3658c46836b0d74626410b878a012418d84b7004211cc0da837702160a3c1c9839d06da119a1c9ccbb23060e1600c8c8c851f0ddc0858049063612dc239803d06ba31341ec838500720a3c6209183003230d21c2c35d0707018c64a433188e611c4524428f86ee042c1e28415080e417418d835d0072012425b847322e6014c147801923063004664823118ad0a3e2398c910662313a085c1b502160c6c660835d051d0dde2d2804886e70d2c1ae8cba836b01242d283c527be042c024831b231206d4370839f096e4f7c8c484732922493c455953f134a124400a9249080e0ddc105826b06e50dde236827518be31545fa834b06222e7a0dac049078a4f7c8c481b507a213f21b8d3cf199906d67718c4482170f1402483d307920f5c0858cbf23123112085c31b06be012430d84b708e6042c0da93df231230fc6178a0706e10dce8c18c40836b11c423685991971042e1b98c3d01da06d46298053021506d61af861b0076082c646904917fa284c385847308e2017c0d282f9090a06d21b9c47327be46249279331185e312418e8bf286e33104198c20b23050c76a6782408637008418d8cc5009246248c3839a8637012425e80210636334c18e8cf1080e0c8c66f80a9078a1052191c40706d64a8a18ec0210636334c02484bd079a02a436b8cde8637008418d8cfb063a0c2c6e28c0a863b008401e8049097a11cc237847108da13b44338cdf19e20c7467b869f06b60f4c37b86fd0cb21d3c12682f308ba302c02d813526b2312a18ec46f08da0c4a18dc03d009212f4010846f08da0c240c584ed10ce0f4c66f8cf119ee0c4e2138bae85df0d7c73b426384c6323213acc5718ba22ac62d42418416472a041c17d04e900e6237846d084e2f22010c2ef0042090401c8083183a11b464680191cb10bbe12080390527018c646415199860c445fe414986220bba01cc151009212f40a4834501520f4c01c828f80c6325a01cc049097a05440a480a9079a13b41a2803908e211b41478057188a2f1c2b7840718920c2461f428f82a205241a28049097a02a41e68293055e189c00c828f20ba178a183c0630c4d0a4e02484bd02a2052405483cd09da0d14031856f0ad6326464a840d0612323a0a4c083058215bc04180490042054401c8c0f02920f4c61383cd184a03b42368c2910262fc418b8281163d05262368149184e0fbc59b82818032305a0a4c47308de11c4236834102921bdc37e86590e061cdc3a783250646459422d8009090a309430c82f90502307a0a4c341097a11cc23782dd00060c9460d87190c3e1d3c0a44151807209040a880830092308465d8c4105263324158803d0ade337417a83172882300217ac47108da219c5b58bac852705441588021010630841208cbb08da15bc66e8309173e4a5458f4281a9864f2201cc24102a20084041804905260bd401c828119760f640c58cc9135a04cc066801919210a0602482410106054417a828105250bfe0528c8c850312c414090ce85eb09a460d4293852608ec17f82f50ade3372150c2a10df90bfe1ec82ee85eb0bbc25e80a885df15bc66142a1826a0e52149c2c10562180c25e828187b202a2120c4cd02a2020c17482411882303c14083492922311a140c06318690906024808302a24b0c1e2918708de11b4a4b879704d6315c62e83490b1905460108083009211c4236852504820b040a88603099a16cc4ca89bd2586461c8bb85e30b820b2c00980170f860bdc29d855b0352207457541518a4a0a0429d82930c320b14253862f003e031c0a883cd05420abc2138b7d0ab60cc20a8c03d0a4a062c11381510dfa099c3c882cb0bc6133c4be806508f10a4e01e85250526129c2a894c3099e0b2c150818b044e189c0a886b729710a861ec83cd00ae46b415741518cc645940a84293858a187c06342818a4a227c2928619058a129c31782808483008404180490ade090414984cf099a51e415042c588de11b434f835b07a623e2150cc171932313c6468c8f00760c240c58867078a0f4c64a85d9192d0a4e292856f0aa2305c64c829317f60a8464682e9230e30d41358c4e854315bc64c8317047d0a4e00f856b0a4a11c42368995236a32345ea8c6f0c12323c40e8309175909060108525014a0064024847108da152c59c8b430b4a)) (q (ReplayFast.packedGroup 6 0xf540a6418b8d0e00820bec039184e00840be83cb07aa309460e8587080e4834463417d83162fc401c8c27004205f40cec687183905f618b817c831700e4613802108e24f2c60e83d50316203437b87371b2a30942038bbe8317008416093cb183a11cc236834118420dac5e9417d858211cc5cd8ba506820dac6104039804200e41fb8c1c807300e41608021079e30942c3817d185213142c185f50c5a104c270801f081214120bec2c10042161c0518c1f06120bc43838717009230ac13b8c21133a109ca0c80230287102467340498b0e18c4a0d84650ad62da201cc2c1007230740208049183e050c615856f18520536184817d29b5050e0d98c2105820084237846d073a2f84215942f06da2da2024c2c1008b028c010403987ee008601c80210286303c0248797230e0112010c045029a0114a938143004201240c58c4b188e0bbc8a68c40831708dc02291872a4e00840248c6118ba0bbc8a68c568287462402240a988e611c43d04045807201240ce80450152307466083d7153e30f2054c045033a00e402483d302862a7c6134045833a062c0228037052a2a7c0ce818b008a00dc02481b505ea0b1439b831b22ca02a40108049063a0a3c67881c519be0d040318c9a863b02a40108cf719da06cc0e28cda85eb06740c58045006e012425e86f70f220b6c185826b05ea0c6c18e85c919e90c76022818b006e0084024828f09de33ea18dc0210092333c1478cd285eb00840248c5d051e31820dac0210092311c1478c4a831700e460e8049004233140ce8cc105de32ec04c8ca7018206d461e4045833a00e40108049008a30746628cc117fa062c17790e919750bbe1a38d54831701145fe819d198201241eb83c9187a417465f4045833a012402283d3079a050c603905d19d9011617a819d008a301c0c58a9f188d062e010819d19ee02a402480410366336c04c8c6f199e062c67a826b25563172022c2f5004201241778041051e302c010804900820a3c0228dc519f50116022804900820a3c010818b2606334a177c2f500422a7c62582ef18690bd6024819d007200846158c2717e20d641e990b31cee0a543a5804100861964608925b18260cc48af428f897a0a3a177c35900c50b16185824d238e20e214ac049097a00e40108c2b184e0a3e1ac86291ced0a066038359181509d63828330846f09ac02441b5809e43c20cec1b5033a28bc61e90cf009106d60ce8a2f033a02a411b93f9036a026436b8d3304ea2fcc1858c3e84eb02a44f0804908de0f641cd827506120c2c6048c050bde1914135873917ea1c142648331262e2fda13ac0a90dae01241348caa836b06749fc804904ea06d46208269195906d60da847108da0d0c13b81b3189a2f1c38a83d90e0a2fcc622824d139109d69fc82370042312c66f8c0b06160c5c6698cfb0042012423788b3278e33c4322873b0e2e09ac39a8c61063e321a11bd3f901520084024847108da06d44338275046e1b5c5cf8bad05ea101c1a18cf084eb01240da886704ea0a041de8c4485030f6441c839b05021bda13ac049036a219c25e802104ea0f6441c89610dee0f6c140c659049a301213acbf31896310412683431e9108de0108049187e333466983d9073606cc66441b5806e01045f9419d807230740ce8c0f00720084615804100920f640d98c21015211bc36b8c1f0736309432288670e7209ac185870518222fc4198925b182506ce13b87132ad5067601c819d182200e46d38048833b00e40ce8c250072306c02483cd22ca198c37e803904ba30643e680eb18521e444098bf0833b00e40d9819d184106ce0548427235a08dc5be419d807200846158519068609dc381877500720084615804918360a0490b414d878a4b92054c0a9009206cc941805682170d0c87482b08153012401082bb00720b0425380a90216180c1ac8e770e9e1bf48d98a9f00ad042e02480390582042c02b92a109aa0672085c3f31dc61b2c15740a980920f241e983d7055e180c3658056807300e40248021057602a4157810b094e186c16286030366015c1f4814d059613544b641b384d2031a0a6c14d04d6015a0a6c61b058a180c05482af07d2053427c8226829b02a4157861b058a180c1f4847322fe412429d831d0bc5042e01c804900420aec05482af07b612dc23980c7041a18748c182b113de097425140a98152180c0858823094d042e1af90b2815300f40da403980920c6c0a6803d06ba31341c1810b029a012418d84b706ba02a423681b304ea00e462083e7178109d601e84b706ba0b7437e874f05de1bdc32c80a919b62c0c13a41b380920c6c085814d007a12dc1ae82dd04d61bf43a782ef0dee19640d98275864600e46678c5d049a0cc4603925b18e506ce01e84b706ba0b7437e874f05de02a4236837719b505360a681b30092461c3658275185e099c025427580920a3c0d99187029a0e7c14a826b04e90a560858393063505360d9828f02160c6c024814d19b2459439d874d05de336c1fc9187052905360d9828f02160c6c0248a07072a05341b891870742459439d874d05de0fac1f986e0874333341988c7102b60e8467784c709ce0a441f58432874311cc23884db279e0be4602805b2a790dc6238924f26623b8c677837118090536237847108da2f94503814c872b461c38486630e9e) (q (ReplayFast.packedGroup 6 0x311c126865909b61dac1858021199618c46258d4d186904b601c804d145e5334652410980720424517802119ea32942628814821300842b88c48801b003402dd3f90071003601c8bf3145e301a002c0050dee196439b8d9501650016010847308de11c402d8d95074e0e9400680050016038c2448483090e15ec16d82f906120c2c3838717065604245f98e531811042601c810921d23102084c1090041016e39c870500b602ce0508331004202cc09685f529de30c41fa841a825b3124a1b8c74816709340308bf280b71ce43828331049a00840a6805b18122fdc052c4c50bea2d3202dc14d0e721c14198802100b6023625294ef0a75016e020814d0e721c14198805b00cb2d3c63a405b866200e43ed856f18ee06cc8748c6c80770f3c6ca4039807611bc2368065175e0294237846d00ca2f84237846d00ca2ebc01d803917920d6c046805b08de11b4239806517ae0dac01d802107da333c184830b19ea3714603408d88de11b40328bc901660232032c12d00ca016c0b284292b2611b42388e5d178d05960be806512ae05920bec46d025a11cc5dc806500b60db40b2c8ef004104b60968065007600e4010846d015a259c16a83ed12fd04b62368a77007611b4032802114d60b541f68a8080cb016c01d803908da05940968a7700ca29aa0b2c05b007200ec236897312ce01961ad808d00ca09542b78cf4825b00e4056806302ca00e4056812c82cb04d464b412d80c6018461a40c7861233ea059c03b004211bc2368bc9175e0b54096406180c2041a052c2d51791023601d8039068a0d6c66d40838e560cd2032c03b00720d741ad8cf680c30fd4010405b807200ec02d82bb06ba0c1a02dc05b00c2008402b83fb02fa4f42030c03b05a6090c183405b807200ec01e846f08da016c15d835d00c2129c1ea82a128ad018602d82bb00ca14ec041822700c20abc01c803b06ba11c42368598810700e401d803d0612020a032c02100c20abc1f280390076016c15d835d0972161c01e84c50bea4f9430c862d09c2007c06384ab026608342d888f7092a14c4158405b80ca14ec01084cb00c20abc02d81d1170d019603082af00760b4c01c846f08da12cc0328243094e0f5409a84352901019601d84b3004200e41f2808d056213b41848317044e178c03284070d4a13a2046c52529e6008c4ce4061807200ec01083cf1b2a198c37e87950576132c0308307068a0ac4292801f00ee14ec3c894db0bc6089c8da897d00ca34cc23c40778c620fb42b485f51289018601d83cf1b2a1cec3a682d3007211bc23682431cd2129a02dc5f5004100ee010868700b6330c01d8cc10c0600e4149835f00ed016e01d8cc1007200840308165198a132c0e2867d0d6e1c6402d8cbb0a4a32146298c8d014a084c6548c7d0272023411b8019006202ca11bd2bb17f90716660866300420fd41ef8c3d037232fa0b2c53502c9018601c803b198201843018c8d0042132c01d8cc10072018c1a48cbb0a4a02942a785be83730f2c6ca4165807200ec0308cc08077180c01d8cc500420dd431884cb103100ee01c81c518a600ec0b2808517f905d626285eb0ebd05962368c8d034a0354493403b80720714629820b0076059429a8603004211b40cb89e70d6219640dc8bfd02ea330c262850b0ada32345ab80d524c2087449e41b98c06008436b8cb9066231ac0dc8a5907da1ddc1ce41c58c0600e401d81650a6a00840e28bfd24b631ac11b8cc3191a1b2463e95130ae508de0de93ba838b008400f860302ea330c0de856d16ae1f4424b855482eb180c18886d7197105962398cbb06e6059484f851902e9059665d837302c905d638a870318a61c143ba81c502ea2ff20e2d25b18d60cc465c83671986210c64641758062098a0b2c473213e1c0c3ba84bb0416470201dc46d031600ec61e803914d604cc654405b8692059201dc02100b600e40ba8045007505d60ba803883630d7c031417580420ff4660846d195204e45354061998a0d7c149403b804200ec1fe8cb88077008401d805b87fa180a01dc1c50076016c38686bb00c201de2b78cc480b711cc238833101520bcc6358bfd00b606e49224061838a01846e28bfc80c30714010803100be02a43868675191a0354509807718a6065c94e403b838a330c26d82f10cb21dac0308cc500762e745fe4061838a330c178870d0d7619d401084cb02ea32ec292806117fa017c17f802103ca472c629929d032e5054646417580421c1c38b81650e6a0d2463e8cc102ea51846298ca904b2327a030c0210996330c2928375003e3234a5c80a518a6153c94e81b12452173c55c403b99860bc432c876b09b612bc11b8c530076082c030943718d508de661802103620a6a0e2c3fd0041067617880a9181103a62c080e9057905f62fc80208073008401c91a1181d00e601c83c5004205f437b8737033905f601c83c5004205f4331819d9b2a0f7c612417d80720f140be8c1d00820674613945718561adc0e28c1702fa307426082c10032554c0d3823a838b00e41e2802107be30946ca873b0e9a0674613846f08da304460d813708be186412d8c190bf21d120cec03907da00820bec03907e2008201cc2c1004200e4613817d1852160c30c81d1185606740dac46f08da0f5402084b906b2240a0bec039184e05f460f818b183a) (ReplayFast.packedGroup 6 0x2e0108039009e42349dc873d032e20f40058c0917f602845fb8bf90daa2ed2005c00b016600e49ec8021107a013c9dc873d017600cc63a807918e100ce0198021014a33ec67783cf146636541f6866319ea1bf4a2b40a580f232540638c8280f30f3c74587908017002c01c93d9004220f4027873d09a602a403c80a5191a31f4662822506fe12bc037812e814b008401c804f118d01e601c92a118d5002e05980390042013c39e84d308de11c400583c500f202a405d94d10b8a15ec05280e7075a1d0433580e318ce096c63440e38072008441e804f2772065c02e84dd03163234a3f8c7c814b00e49508cbe80f3002c0598021079e029403c80bb19dd029601c804f00421cf405d8c7080f30c5c25983cf05a60b0c1e2803300724f64010883d009e4ee40cb84d302a6017426e80790cea19bc3b980a50af6161c3578b7b0a36320a059c039004220f4027873d00c202cc6248c31186a30cc063c4b3062e38c2005c039009e008439e800b00c202cc6248c31103e30d2059c02109a600e403092a11879002e01084d30072013c8ba81e527b220f49dc873d001602a40c58039004220f4027873d18d6323463e80bb053232fc360873f1b2902a601c92a11985002e01981970002002c18b8cd10a7633ec0d986d719b9002e019800b0e021e4416d84b919f5002e019868d0d9e19d403c8009001601740808c6518d231dc15581ca814300e4010804f0e7a20f49ec8bf717f62fe40b08c0a811b0e148e54065804211bc23887910dee45ec39b83a701d2038c61b893904e609f4059404980364b2a006c4b3006e0b6c37b8737007211bc2388d07192a0e9c071951e800b00d40cd915c800300840068001000a0f7c0508049098a17d42b785830c320234185806500b6031c1408c01097209dc054871504ea2fda054c02129de4864600408d8142062c65d800d009215bc6628021000a0f7c2c185f5098a019466083470525019601083df0b0e0e743168413003e0532024c001031600e408591b500ca02340fe936f042e01246468c7d18a608ac5a78c6a80930084006800507be0004032808d009202841848cdd193233d41a08062811b062c04640658142062c0328cbb025a1c1c38b80a91ee1019601c800102160284184861319ba3dc438a870506620192050c00500020284084810b82160c241858c088217062c0a8410980420f7ca3240c7800200340c580c7198a05245fe40c780020034184830b181215bc60540a1a1d200e2046c0c719890016000800d0316001401c8021197e0c241858cef180a15bca778cf118e20cc4383871704ee43a466c4001801a062c0028039011a32fc0848cd9000233c497c856f190633bc39a918d0141042601c808d000a042462d818b197e3254260823121d23012084c005011a32540c58cbf00720084027810919b2042c1088c8321d23014126870d0cd6266c39e8c7082174ac401c410982b200140468c95031632fc01c8021000233c410b80630a420d04676400188e611c425c834304ee3d2438182f30dee0002054c039068e1cd46608c7d145e0c7c6548c3d04ca314a046c18b011a003402d8bfd01521c3433587070e2e042c66281090cb21dac01083df0b0e11c42368c8d1246330c2628583028632ec1a38735198231f41ce862d02ba2eb40a6c7b51cb9050e01c852d00420f7c006818b011a016c5fe80a90e0e1c5c01c89e10cb21dac386866b0216331464689231986161c5b493d28217062c01085870072323497c8c7d13361cd46358cbb02b64fec173842d24a104260c58293011b023401083df0b0e5162052c039004216f47f685e1032e140a046c021095a1314269808d014a0cc405080650339029632c86f729f61e0481c8bf520ba30ba046c02109a6132c0528c610212023466f410980720d0467b8a2f196a099462540a58042134c01c834306b2023466d8c57145e32b41328c40811b008424783df001a00e44f091ed085a2da420d400d8316001401c80210c060abc006848f0996131426982bb0a760b2c18480a10e0e196438b86f704ee53ec158835927da129a006c005055e062c30180a50bc60034184853b02120c1a006c0a50bc6023432c876b0e0e1c5c01c8005055e062c30182eb060e042429d84db021615942f0800c8217065c3d3808a801b00841ef85870072003415d941b094e007c1a082b101322f6417b400d80420f7c2c3803904ee0032084c02107be00e42fa93e503a2042c15d40a58042001415783df0316180c237846d006e0c2c12686590dee029429d85f527ca074415d84b902c60b6415883590626129a052c18b0c06093432c876b0616008400282af07be161c26d9427004206a405d82ca811b062c301802106620284046400d85620d6404c84a7084e050ca0c40058072001402888c7004100160028021001a30f41fa8108801b00340028d950e721c141988c6b025a0294010412d866231ac2398cc329322d3c5fe400d800a00841e28109001a32a40968c9f0b12008413294d118a504b600283c50212003412d8ca88213001408480e90e721c141988c6b025a50dc5fe412d8072180c517802108e611c402f93cf05f2330c26c85550f82160a084c039009a533464f40b3a6d630c2006c0390042532c61e4005800a0f1c1e783c5001a03a439c8705016500360068109025a))))) (q (q (q (ReplayFast.packedGroup 6 0x14540ae8df082fb058c0b0856d05fa007c3438a030c664a6c8bf8dc5037a1fac169850f0a22142c0cb817d22c2062c0c88e9d1caa000c25d80631cf6554c3bd86b1036e45ec719899b1c8601ec9d389588323007c06a908706be1aac28a815d0eb9062e7ab8f6c82fb09aca4780d51ed6186c1af8ba300de27e20bdc61b06be15020b1c1bd14061a1c0b0816322fe0b4c28882fd00063f2c8a5816584d63cda0b1c1bd140605842b686870e3600543f5917f0a221064a3d87a91d4639ca0b0c2fd0d0e280c38d801300224a6c6e287eb0a1e144428581612486058c6ec8861032e07cc3a8906f1c9e416c19e9065061e05ea0b1ca030d0e0bf400f863302be4a6c3f58a030e36004c0b08dc505fa14dc0968333067a19a46ea416185fa467a0afc8f312222b644c5415da61a12aa096c15d038204b20aec06305fa41cc0de8f630a1e142c0cb801f25360b949278e4d1daa0f1435589e70912145428c851b0d6212ac83190190e6e01ec20e83b5075641b2096c063037a3d8c17e815d03ca1d8428e8087009a04b4190415d80c60bf40de850f0a22065c7a88d910cca0f1420984071cd6018c0cb82e502be3d446c8815d0cca0f14052906c82bf41cc7b18209207d05768268d91079a05668d0907482af07cc2ba85390acd05464e08b21161a3dcc58f414d8ada0fd40a4c511138d050e288850f169904be00c8afa80fb023459e807d012d04b60de82fd0a1621847b18ed502be32ba085c2fd0a1613143f2814f200e2d5c93041098ffe0d92074c8af1ec5038e25e88ba81a306940cf8e9e818f3c14784835f1be902f609a8ed4816749440c840b1803e1eaa054c5d30f3902867508edd0412012a04bd0371ed6097c76e400180020342046c08d114a3d72046c043007e3b42044cce51ede3b347504083810641cc46d907e8107020c826835320a1020e1a78b0880f309f43ae4065a58204345d84061950633a452f40398c6e1d241c5838d12fd00a605880ad019900162fc80c50052007c2a6854f293a17ec1688005264a1564414941d02ae0b3c2f240298ad6085c143944b153e2682010c29108d1001600f854d0a9e15dc9928559283a055c992941d0aee018ca4e8217012e1b0c0028021227a099c7dc4021868244841338faa800b43ec1338f96800714d400580210052000c002814f0072015e45993c4807314d400580210052000c82880190a3217247cd8005029e00e425d83991b7206948ae86b50ef21ac439b86ed0c3215b4200840721fa015c8818a4d2169015e2628b570b6e1fa41e293c3211d001603190508007002c01080290b920d1c03183470a323d7402b87750efe1c0c35d80451eba12ec1a384e5000a413c20f949f06520d8c001950317761e6c8ae40058926514c7ef80051afd015e7ae84bb0a7e0116104903a8053283c0cb93e3098e4a848bf851909ca14d400f91870d0e1c6c3f587e710c600a46ec8865008a0d2c027cdff1c3609ac74b404580c608f47b34029868e018c01482ed070e37ba014c34700c63d94a508f6c804314d400584e50ada008401484c722fe461c34393bf0e36493c50787eb22a200441e28197278a1004022801900c6013c7d7835f1c29013e00f88630a6a1f9c25d915d0d621cdc0278057100e186c3bd4057a256448c9ff8f1c809f007c43185350fce1bb428a84ab261a013c89582612135013e403835f0ef609ac6fc40459da641ac1358f60805307b482540218a6a002c272929b2096018c0228f950042065c0d280850051011627a9179037a144a010c0210a6a002c94d904b00c60064272856d003e00e43768515017a00ec13390f2807713143fd4039806a00fc01494410c810086005929b21da186430d888d21e5003658a8b23168625045a289d121723dda005ca0506d6006c044840b0105000601080390016131400084e5001a26cc301856f008a15b46628cc1003e32345ab84ab00c60d1c65d872b0067102c05b400d800200cc022800c8067002c000802109ca17d42aa81f30c4d003600580010042131427285f5003e155417e803900ae15b45ab84ab001a218c1488a050022075a006c00b00020084272855505fa00e4237846d07322f245d78a0b130a01bc14040018042002c0008039044e4a6c2fa8cb90ade334c0308cab187e00cca178cce8017000401c80210076002c9d78cb88017002c000803b18aa33440278039062e019461f804d145e333c8b9800d078e3332032c00b000200ec62a82651955016e1ef8a088077013c0058021007617e40c586031986314c02291a1198230f402b8cbf03721d0435d808c80af0114010858707be101c50483230776007495688d7060900ee027800b004200ec165853b00c2015c03c82af07be101c1df825f094500ee01085f9008a468402d8cf5189200ec0548cee80770f540058c5f009e00dc01c803b0cc61bf48589457068233ec4488cdc80b700848d080450bf2013c02d80a100f2311c1e380648143013c18b800b188a316c67683d51a0e325202dc0a90041013e0058001004211bc236804f00b62ffc2f18bf5014201148d08c0717e60f5442086f70dfa1cdc3a7803b08b6301430c83df0b7502a61ef80a5880e105a050c5e300022ffc0228c0700720a041a088911801013e00080390042013c9e083991971013e01c8021275e2ff2019c6210369) (ReplayFast.packedGroup 6 0x1ad43bc82290042371428785110a16007c2b68b7d0956106420384090e5600fa020c511077100d60408e60805b00340cb800302821ad43bc86b90dfe003c6e28511005a0d6473081f9080a42c403183c51566029483d402d8042000c006802d2102018c1ae805f1d2d00b60cb800302821ad43bc800d005a09e42d28540805b00840cb800302821ad43bc800d04520bf400f86330a220d3c1ae802d158e44a2016cdc5001e008400182fd005a017c01a403f9b960c2c88440359cea0c2c43d402d8042143c285805f1d0e00d473f400d85fa003c0de86a9000600846e2850f0a22142c0cb800d005a41fc79b8de32296050c020900d228201741e69445225244ec42e805f03da00d650280b706d6006c01a402d801a065c00181410d721bfc0218021001e0bf400f803f07a6038c34f9129069a026404680eb0c9a028437380910092013401640a18a1e142c00f856d20c102660018021001e371428782fd0a16380c32088891e52026405b836b0069023617e826704c2422a020c3e1083500fe00682fd001e06f435480031b8a14440cb9087000e050c80983b91bd6050435c86ff225209e4a40880f212a0d0474e913f00922814898403588161d42006c2fd04d6521a005c5d70835000e005800f037a0bf40018f9f001a09ac883400d80160bf400781bd00063e7c07880450ee1000e0cb850b001a0104001800b007e144401a90070292021c0788021001e143c28885d70b71021e00f86190b6a1454376404580421f043f44003808206dc01a80630a22401c010800f037a371417e850b032e007c7cd8d49276e3d0c1a98f97000600ec7c985311ea6266c35f86d9176901060db803500c61444803800d001603c4010800f037a371428782fd0a161aa40208f9b1a924edc7d08f4306a6186c7cb80031f26148c00f84ab24c214547a9853d2376266a020c2fd001e06f435481b7006a018c006800b032e554c358917b0a22401c0788021001e06f46e2850f0a161a8413591031b7e3ffc1a9834721f643cc001930d21d649844cd9028806b002c00781bd179600d401087c0806b03c43f48b3c801b003c0de82fd00323d7402290548017003c0de82fd001a002c0f2801910be166c768804d010d0036010800f037a0bf47cd8f5d1d4e3e7c031835f00be3842005c00f05fa003402f8f09001e3714006805f1a5a00d40108f0505fa010403186410a22401c287850b032e12ec1a98f0322ba0e7400586b106c63bfc32c917b169a34b475e84df13361da4763840124c2175c209405f837a0bf406280579f764b2a020c00f1da2468402f400d8042003c17e8197001a414476890550fca39244f386b523421de43b19056801b37140079475004206f4287851105fa142c0cb801f09ea401c0f680630dce031c1ce800b028605341b191850832106c31986a9080223a4393915d043a1ac4006865921ca1da426f8ff91ffa186c7ff402180ae003c51c83ef004201041f6800704ce3bb202fd05704ce40ea02bc041001e28e41f6802100ae099485d40218082065c17e81bd14720fbc0b1805f0142050435c86ff078a44a46e280210dae222404687951bee3402046c2fd1b8a28e41f7805f032e01041e281bd02c6028489480210dae22241ce80430ada143c00f80991a66193c046817c804328e41e2819700820bf400781bd07de017c05082791b8a03f4010822c8143006405040fd84f244a407e8343111103f6698830b1e19017e020804314720fb41f783c5001e06f46e282fd032e03ec00c82792252050435c86ff00ae017c07e8021212a55ac885830b1b99017e17e8dc514720f141ed83ed02c601040218197001e06f41f780fb003244a41ce81410d721bfc02b805f0d621cdc287850b003e1b5c84a8795076605f420e832d075615ec255417d8132065c19b85150dda1864234408d865a19e202fcddf228e0c2cab5911306d6449202bc26b008100860b1850b0ada143c00f805700420312020c16305fa003c0de8a3907da1aa41ed83ef078a37142888041011a3d747b58ea11eda3d9402f8f612ad61bdc39b817c80bf3d7436b839d03ea3d7c1b182db0dee19640db8ce28083058c17e800f037a28e41f686a907de0f146e2851103161b5c1ce8363032201047548d2100be00dc0cf404185fa14442878dc5001e06f451c8163031606441ce83630dae0fb435483db078a01040ce819b1f46354402f819f86160b6c37b86592a820bca0cdc19b02f9067602081ff05b61bdc32c8b4d1ce1066e02086d70d52198c37e82db03fe09a47c1830b1a8d06461f78ea707da3e841348f188317006417e800f037a28e41f683db07de0f14288818b1d4e3e647d08f9f1f2a15f40738519083210041d4873b0ef229347c0418b80c606f451c83ed07de062c1a18fb501873aac1348f848043102c32780c30041062e17e81bd14720fb41f78fd31d6a09a47bf417daa8220ea0b1c51103e60bf451c83ed07de06f48cf85370641057670f8e0304d63a72007d17f1b8a0bf400f81bd0e364a6c3f58a030d0e18cc0b1800f02ba057a0bdcfb304d63c820b0cdfd1c3209ac748400f9a3e003c6c381b11bb905760b181610ada4a6c8bf8dc5037a4544343850f05fa142c0cb817d000e2dbc0ae8ea101aa37b20aec4bf22ba1ad43bc815d01aa05ec76e415d803e380c30d86ed04c2)) (q (ReplayFast.packedGroup 6 0x2a94014806115521fbc54d40618056007c08e81e113e215ca014c02b00322a944d38001152e044c48b8aa70caa5462000c019019a006401589a7122e04740308aa901ea019454c82a90002045455185dd259a2a6c5a4869123ee04ec014806280c30a1c00c802b154e5634552402b805600f408e828d00ca03cc030857280cb41a49254061823a4c3c01e828d20be01940428019205e4a6400c80cd023a10642ee864f00fa0a7413e8233112a01b494180f500c101f608c92830b5d00ae00c80cd018a00f400c807d139e239c4df89cd02521954015806280fb021401e811d003224cc03e85770ae6022c1be817700c602040568e59047e24fc4978655089e1f1c27d91a91bc20bac06e893a8103346c0d392c11a0501f600c893300fa018c056803d010a04341468d030332341413e9275098a0c3203ec03d003224fc498893d0caa03d4155935f089e018a036c0192b01017e11f88b6803b00f40cb801d0bf6022c0b6805f102e23040c993890f45017e07d93db0111010e13389fa803b17ec0cb808b0086063c0c68497003600740ef82528087065c045816d010a00f40ec805f0326007412986e90f522f1492580431e99017e0cb808b02da021401e85d109d649448f082330c96182c02186eb1e81010e0cb8085133e40bc403806d1afa350c1038d0a807b17ec045815b00be065c2ad8573007a15342a487b9050e3c448b5804900860cbc00540438bf6022c27885f900be156c0cb85fb011615cc01e854900920cbc0ad854d0f72193c30a802d00864a14a15404380be156c2fd8573007a1524045815b0a9a1ee43278197009218541288f110856153c031802d010a4a9c109807d00864624366407d834a06ac4c3815f1f91010e6d9830d06b62d4a01ec05f0bf6156c2b9808b032e00f424b925109e250941438609009100f62fd805f0ab615cc0458197050e03cc2f4818e806f00f401b80431a05017e02f81970f8a17ec0459287050e063a030c0d11a420664691405f873a065c168855d0ad2022c143876480932314788400981ae12ec857890f0d7200243684045921229a4020806314ee19541c893a102962662020ca79050e295c4cc811312120a2c510806d14ee018c090868f0d2a1a4c37186890eae29a41c893a125d6476431e80cb14e209ec1448a4a807f000c0e1403ba53213142128e3680671134577402d8bf6001471a4021942a03fa007c1af13c500364598dc08017193c1488ce68007000c00781bd001a00b4429800b0042371428882fd0a16007c0db8045006600645b788650fca0f5451c83df007e15b4446803b0c32145403e403f90ca0f5400c87e501f204bc0f2851d062a40844af81c901ae200a019c02d00160084007851105fa00cc01f80490fc900fe019800b008a06dc016800d0006008400781bd1b8a144417e8197003e271c8038a1700c200fa019c00b008a06dc00181bd001a00b40108dc505fa065c1e283df006600fe13c885300c63d9c7b58ea11eb23d94a2b81c91c4e160437b8f4f0e6e0382019c00b005a00340018021001e06f46e2851105fa142c0cb801f0fca1b9c085814f200e087401d872b006622341e28853019a00fc0df81a1061644a411f8e1e807f0d641ae80871c3500b6006800b00060084288819700be00b4022803f0b7622341e2816904f239841a787df214100fe0b48619000600b4021805f0016003c28581970282021c35a81490ef201042a0402d801a002c0018021001e06f46e2803f1ece3a841ea802d029215b42ad80e903123d8a016cdc5037a00fc001800d1f223a8400580451eb200b402f84b900423d9c1ea82dd0dee1cdc28883df1eca1604aa087ec807f018c016c00b008a06dc001805f0972008400781bd0a220bf4285801f06b201049db803f1ece3d1c7bc8149111a00640a983df007600b43038fc10a2a1dd401985810d5a3e9202fc00b000600840de851105fa007c02f80811f960d347de860511190206007805f008228e41e2809d001a002c0018021037a371428882fd032e01148448097069a0d0400c91290132097c44790a3213a22341b5803303d1017e006800b037a0bf40228063012d012680381488083144417e856d0ab6055a01fc359069e3ee201ac0631ed500b600f86190076145429e400da342002e01081bd05fa002c00c800d1ece41fc1049040801b142c17e850f037a002c006802d0ada05a400c916104d609845b78a37206e082c3f0402d8016006417e801f004218cc001800f037a37142888083025a00b48b0812f062a22f2016c16900150036005801903ca0bf400f8021000606f46e2850f0a16350c7b58f6d006e1fdc28a85190a3612ac7b08f4f0fb2157404d8b7d085e294a005c2fd1b8a06f4001800d005a00d4031851105fa371400781bd000600340168035200e0084287850b003e0d641ad93b70016387a01acd431ed63db401b835903f246e4071402d8006003c0de8dc5001a00846a985111ece401c17e8fcb0d52143c285801f005a3e9401a835d276e386c005c05f001612ac398872a806b0c2c01b82d910361bdc24286592a824f32016c003001e06f400680211ece0bf40318fcb069e4edc36b8fb8801b00b4010800f0a2200341ff841a801b000c0cb804104f20084007851105fa00340f98082801b000c0cb804102820034894802d006a) (q (ReplayFast.packedGroup 6 0x29604187cd20e1028604c88351da902660488097813241b48d08ed5079e0f2c826906f09a24554323903f012e3dba04dd1a11daa134c7f68097812e026a04cc09923423b5204cc0a10bea4f4c2c48098814303c403f90710142020c65e40a189a24f7c7b1825f0b8a40c203fc085037632f4023807f282602141fa81bb12b9020e0418ed5014248e481840a181063b540ac825d207d020e07880a11b0a41343c886fb0ef212cc04884d30c8e020a050ced5209a36143c886fb0ef2237c82684b320ea02841f68083a07e41bc09b809b27b2522441e90730106079480c86210f15028683a84d30b8a026204ec0910137026c269903f013a0fc44718044813b171412d90308137134c3238099a062096c81f40979c9a04cc81f4091a0ea09a481f408f815a02bc0664087898601b2040c0bd1c9901ce5b180730e1e26c203ac497091e01b2030c4e100d901762fd805d111a0182034c221000202e2030c0030ade131c8c382e52536088400080fa80bb131c8bb801700220174272836f278a02a4036405dab26131c8bb801713e201b40c184c722ee004c0368497066e28c2028c537000e1cca027c5ef00d900d68c380508067374480f9138801310ec56d803315e5001e01a949d231200248c38687000e013c133950a800f3f4ca438006809f018402540358d0e461c004804f006a0fac77192c32312017201ad18723121a1c040808700ea1a1c8c39189006a0204043806904d6399409a804506aa0d243cc8a072191021e04780871c1e2124022834912d2281c7c2408f800e068c710804506aa0d247df8a071f69021e1348ded027201141aa8349013a281c7554081a30e02047c58eb104d23f32040d01700eb09941338006806b46240278009230e1a1c01a805da28e3f141358f30806b020400491870d0e3b8c1f98087006a3df4048915102ba01d47e78eb51aae3f4c7a5857d02a601740478fb3140e3ef41aa859c811f039c164808f0cc2515203acee307e6461c00486870102057403a80630afd01d677183f30012461c3438355069201d4503809a806b3b8c1f98009230e1a1c0ae8687230e00240408ee3078a0fcc0438401175200d404c809b012e107c1a4808f0afa09ac1d2873b0e2e0c941b18537073a3ca204dc17b22610266343800901023b8c1e283f308022ea48c38087006a281c04c835500e9026604b806309ed00d68a88d931c3e3f3c75a8d571fa604d4073857d07521d0439c873b0d1a1a0432e87170e9a040404c8fb3140e3ef41aa80348133023c1a4841f22c602d4230848500de135a04bce9d000e04d40228355069244fc50391308103013c00491870d0e3f2c8a591411dc60fcc0b2404f880e0f74341400997520024343804f05c20b8c927848d00220c14203918714ba4b9477180810fea0d8c04b8fc7228a44dc7488ddf0482281c35894b52249020670c8fc71d5e3edc7c48a07131a3eb2027c009230e1a1c1f58081009e3efc7e68a071f6a0d1c0318f6c809f461c1f58081009e0fcc75882691f15013e04083f30012461c0278a070139013e1ee83eb009e020404d92a1095a0fcc0049187013a0e741b180990185027675682691f0d026e00491871f823edc5038fad068e018c7b24099868e0262040c68700120fcc1f58081013a026c50380070142099486440a1868e018c1329046813b026c003826521b5026e133826b0095025e13582671de902068c38798809f0fcc00491870d0e025c027806320ea3d8c0318850809f020404b918707e6021c1f583c500121a1c503839d06c6013c04d809d000e04d4022409d80c612dc04c8ca2813714d48c3885b0136385404c8e208137018c8c38e550a6a216c04c826b0135026630d85192426527a027d151009e0b2429a80991b263f247588d531f9a3ebc073857d0a32023c84f87190cc60ea42008f7d1e8e054c8f74099813237948959149213e46dc12040998132279c1358261032e1f2c9018ee681331ac4381909f013102061f583f307ba461c34380811e5a450c1358fc081031a1c8c383dd07e60024040809d140e3eb4892826b1e3502767928fb704d644da040c68700120f741f99187010e020404e80a11f6e373c0d482ec81431a1c1ee83f3012e461c0438081013a023c28c85351a9602847e3861b073a0d8c90983268143018c17681a91b0d02768c38160812f1a1c8c383f307d6002404e804f0696025c0508a0729c5028678e826b225502761a3835f013602741358e15140e385a04ece8d140e3a1204dcdfb140e37e204cc09729c609ac5038f1c812f3ee45038fae8013002404380da81234efc24693e8811b388c69f408181023f0a043c4c709ca1c6c036801108224f12004d1870d0e4b9417082e31dc629749279331091a00441828407010e02440468008812338646a883570745002600480911a2e279c984880481230554748826b1bf900267478ddb04160022046c08d0352069c6d0408d85d60242043d1871dc6493c99882e300220b842468305080e021c52e92e50d0e0bac04680918e3e018c83c408d863219c469a40879aa20c647e140819e5e09ac8a240758d0e44fc03a83f304d63ca203ac2e105c63b8c246801127e644d2036c0030a25014602880c5018252747dd406184d63e3a015c1a7096a01d2014c00302e9000600c802b134e000454b8113122e) (ReplayFast.packedGroup 6 0xe63439053007241f406180772085030e1ad8e51005a0c0c1364077899601dc2a794d680ef00e483e8045018a073a01cc6310bf2221431884cb0bf22f6c343807700b646841f68a610071021e27280868127130c2b4809280a71124571805280df165421c806f0186252422a8ae70c1210cc30491df136a0ebc575811500ca031c3a386992af1031e1cf83af273a2baa061ca2900df10e422789710c1218e44c7854f11fe000430880c5143e01bc0428d088183245c0668aa500022aa415c8a9d0ca61fc49b940bd8c0e182c8e885590b5101ee42a807a812f01d444f4071977a167c04b89ce80d32d942fd80751b8a000c2b7807100d205ac00080999266350c6c782671af901a603885fb00060d84000856f0ada007c5b280751b8a46843e88069297e11ec4998d431afa099469340718bf6000c1b08071098a209c2b04071800600042b7805d16ca17ec1be84f5073a46140bb80c50f1202f421c80c1165a24d458d8b2b153a01c404c8474818301742b7800300022d943c480bd1b8a17ec0bf8933168e363c1348d26817b18ec40587e5165d010e02190d4814f007c053409f893a027a05dc49904dd02de2468442815f127c18040ab803227fa054c4c5084502860e987f8813f1234775408d9a82023472d406595ea02a451580a1159604a40328af90566194c04f892881432b7c97a89b7156a019457c8653172224a47fa80cb071e226c550409f841e2b7a032c0a90a9e0284055843f0c3228ac4268477013e1d548fb80a7136e0a340ed80651595029e4c985ad155d0286494837d0712467c572409f936e28ac57480f703ca24a4427884b08ee2c2c0508757021e04447fa809f014e1a4c32f81230ef2041c06a8752815702a44db854f125228ac304863908c62b7c574838f1fea0282054ca2b154e0ad44948adf071e2a9c515844f0156000405492fd01bd02a6515814725bd0286225813d028a11da03fc0f512a50076143801c80ab01544fb89f9008a56344fa4055851601cc042806313f229b402240539cae1cb2026c7a91d6500d62668063006a0ba4a488047857e0112014c56d005101068cb82a7066d005e029804d002e0882015cd7f04f2350a00bc54f0a9a010408383ef07c20f14015804700aa013400b8013083202a42ad807f010e15bc272837880ff0d8c03f85e5239a238c22c91e311da414203fca630e4a1c8c3ff91e305f6218a020d1a10056014c0238055009a005400980110142153c2fd9283020e310c054855b05a201048428a630e4600dc3ff91e304c201fc3ee88dd062e40d2020c5e10516253c34288a721263d04801835b008102a6015839d014b14dc02d4041974601045cf8451106100de7ae8d43062e3da2017c52b0a5e17ba015c03700a6013411080372506310c00b854900561534100805500c602942b5856f020e0a1c1428053009a00bc009839d08321c9c17d800b20c204ac2f68991119502960158037002e0044052854d050e041c05485690ffa1c9a054c57705ae156c0bc402b806e00ac0549007015e005c069804700a6065c02a804d005e004c4c486dd010615342a4886d06fa018c1ce80b5016e241422c86eb0b5d02de08383c500aa014c34e8019008e0134017801317ba05bc621841922ba0dec20086b10d6a1acc5ea87370db2197420e824501aa0b341d28ddb1b8621c46db40b580c61a740e1895b09e23df48f187af1cce09bc0cb837b0bda256c1118a72815f000c01540a9851600ae14685fb00aa00dc052828d007a178408380630a9e00640298047009a00bc00a8013002203c48d08c43250610444a7808d01524bd49d3818d17aa252409585ed0c56137401540a9849e08e4692808f089e220a052c0370143014c0268220811f28a45128801145900de0008197023a0064029804700aa01341458285007e000c2bb886d02ee0df4497815101224ff45ee816f23422d1c20d80d507c22a4c04785c715a5002e1b6800a806300dca3a8d490062384204ec55d0ab2156c580878c81370df49188536813306b43ab40978032026404b8019019a006449e806f0132167c328809b00020ae407a8cd72aa2188c27a85351311026604c809b8516000204cc019127e033400c81c71681024600c8091139e2d0449f800100060a144c48b130226000400c8a2708364ba42e090b881230004001811d00320a142bb89890122025c06c902a812f5634066409180020a1400c893d144e006458885cb139a4c7c8568697048e09243c98b172a66492c81540838006034c443857280a30df402840818002016a036c4c500d901fe1db825680b7020476a8cbd00b6024403f81bd017641c483a8097209a0f64041405b8102024465e80bb1daa016c83a80971db1016e02d8ed50103310c048405b8122016c2fd8081080e1062040c07f1b0a016c0788091196248ac040866507b627b202dc07f01e241c404c805b00fe361483890590622374c7b1809113b60f7c5684099a456020a02dc0f100b640c412f8f6280b70244203907100fe03bc1df805b07ba020c19040819c1a020204bc83f0123025c1e2807f012241d41f88099010641c40de809a8133025c048907507ea32f2048c0990b2e025c1e2918701223b5403f80a4810341bc76a8081013902667b18267207d025e04b895d012e41d404c8ed500fe0284836904d079a)))) (q (q (ReplayFast.packedGroup 6 0x362a6800d22ee005400882e52456021400480212006009c146800f0d0e1b32013c54d001a0b8414380328043153400682e10012022c00780330519003e006922b00710036042854f0a9a00240148035042e084c9088173002a003c0458027001a094c2998913047201bc0278d1100aa28b444e910e801b00d4004800d001e022c013854d02e600549088085073a564c2a4854f0052007c29a8369050e225c4438ad5106646bc1b583c30ffe008401b400f806a00342a68173002600441ce8213254e564c942800f050e0dec49682de806b0034ac9854d0a92002401a808b012a02141ce854f003e00f4443828d1476011c3ff82910efa13c44eb4047922a3d0201ec08b114e0014143803d22d63c44849872300921794215835b1e8100d60f2854f001a00d40138085073a564c2a4854d001200a400f85350072221c1468369008e349456a40478b2209f474487b68073001401c8218806b0214229806f078a018c039802a804f10e4042800d073a564c2a4854f0a9a0024014801f0a6a11a43d9894f009e009c23b87570d2600d48f085db03a900d611c81ef0aa60ab2006c009001900a601a80290a6e0df4992403580120df400640338832001ca91402d8a96151c55f40278a9a15242a7801f11861bcc01380630ad60e740198217005a22cc23c8a3b08ae1ffc01a829109e2022a019c6f3073a009c1b5856b1186018c019801f0cda39f422b84690f66028c5c083db083a3df46d7804b1516022c32287410db62a3412240358b2a1ffc01f84f1052100ce235805308ad008e461805e801b00342bc854d0aee157403380690045003600689dd0aed00362bc854d003e022c0068033051a15dc712929705ae156c6e0801b008d00ce2bc808b0a9e1d0c019400d8af2153c3a1800d00674c9448582050822504c02e400d8af208bc006854d003e0a342bb8e2505ae156c6e0824b0022006c0b9942a801b15dc2ad800c804715e4019821521ea008a019d297006615e42a68549264a0bdc009817312a9008e2bc8f0f1572019c2a78005293a008c032828d15ae167c2d584030aed00ce9188067010a15e42a6806b00b200d4036806f00ae0144019406d806a01bc48f94971dc1016600b802300b22b344838aab123e084c4228ac30baa089406a8e3a80d745dc0118173159a241c48f8845067e2b0c47085d5128e2fb2034c55b0e86278c059809d002222cc40b917700462b34483953b14e9019e04285790a9a1d0c04589e30aee02cc04e88b3002245dc0118173114e17946e983510672211419f81ab1a25018652d94ea80bb008404285f908a600b42358d751249015ea4b857880773fcc5684039850e17cc2fc85fb0072181c5088001007602f48e8856b0ab61b7c02d403ba29e077494b919d1e220e7201cc039129e10442fd85f9050e00b471a80c9011a013c02a803b01e2079c03784770eae1a4c02b88e5131e26e405682b910e5015e55e807f0241015648d8a1b15822aec05f89aa809f2b745148ab7124e26d4037811a807700ec329804f00aa23944d4898e809f1084047403b93722b8403792a8807317ec1438021020e114c042894d1c6a00de23592c31e0a3cd418b8d36805f00c446c80ab067611fc055891d006e07c44d74023870236c4250802300ce36c2011cdb1010a01ac36e40098bf6000c146805700060a3401d802f04fe09f401480030ade15a404391b10a9e09b404280390046417c14e8a350432026c0b880090f3228bc1b240238a9e09b48d880870ad215bc1cb94eb0f32008c20d8051013625aca15402f80ea00a47dd821b04fe00bc01c804f03c615b482f899680af00ec014805d00ae088202ec0030986224a02bc003007200ec01488b311264b14246854d1d06086c0278937060a300c518404f807600a47dd82212596467c017803b00060d8494c85370f31011e24f824b03c500ee2fd80390076248427284e30992000c1b080b1005e007c2ba828d17b21af44968537021100ee49084e300ea17fc00980031c1a19ec26480290ade087c03081e3053a0a0c14640398aba17ec01c84c90bbd00e6027856f007217ec2ae80290006086c0e68235169a518c08c8029009e15bc02b8220807301dc017c0290f7e000c1b08039073a15b403a854f005e04fc283863b087200ec110944b29d601f201dc5ff0b9238340098105022d00be01487bf00060d8401c805d0ada01d42a7801f09ea131403680470152060c01785ff1c1a059c0f6402f844200bc10d40398a9e007c01d8634805f01d40308b4d0c164614a06402996ca0224017803900060004034805b1b8a13d44998d7d1b1a0314684835700a22cbc014861d1b1d022601c85fb012d00e6001800100d237145b284f5011200e40fb80c5004a0262044c4f50c6a1a1c023404f8aba000c8e98093046900be0f2878908f600bca5f91d303ca01a2017c47b005e01d2023c0290072011c31c85f700da182c00184c5169a01d41388e0d046a0a34a06821b0d4602da023c4c50bee18b40304029807201dc26280470c5a138402791a1005213142fb80a726ee0222023c0290442468405c40298f9a2d9410f80c30ada011c3248028808f007c30380a90fca011a061c5ff00262d9400f85f7265e4c9c01d8131121901de0018126807300e42fb806d03a2324a01cd1a1208600e481a825b1db5) (ReplayFast.packedGroup 5 0xa7c4bd400d9bce1062005c39d0a6e07cc02d4007800a00341ce856b0a92153400f8001051600440078679019e0084003800b06f50036000800d003207ca006c00100b600343618a18801b001400d805b00a20f140f28001032e004c0dd91b527f20054022801d1b46202413c800c803b00042d085e4802b016c02880010006211499282f68027001400d805b00a200040018743078a153c3928013042e06bc10982a512f607ec47d4013800a006c02d80510002000c39283c50a9e07940cb803f1dca00547aa80130b3a00aa00ac00111660072009c05b1eaa238c1a8922316650046002854f0ad6221c1be801b0002000c1ce800f293a26548c38b6d007e004400980150b9a0184a4b83dd000e00cc1bd807b00820134482400f800a0e742a7856b110e006c2a4854d003e000400186790832193c01187b7001e0bec01283ff23ba4e1c30b80a106f500963d984688047193c2c880bb0bad00860c29184803728cc000401985160002002c005000214d4010837d0ad60a2c14288870046006c7ec8ed70f521d74751801900c60334815847d023e01c432d40238042000414280250ad60a2c44384cf287a0e742a89169015e1cc42af84688037000401f817700420a14012856b0516221c1be8003073a006c9538091004e05443d282b70045009e39190850cfe4094021401b800200fc14280210ad60e740f59425004a0a2c1be800312b6065443b801b102e4de41bd8bd5054e080c48240258ad600042668b99132a00fc0f5839c8043000414586dd03e6156c052401d850a1b7409287ba801f12640c3809e801b392409a8ed0800b000414585c108350006014800d0002016c0028085001e00a40068001005a4b040048021008e0074146827d004a221c0138493160a10c43ff402793ae1df2012c1810086161200ec00d003a0086014800d000200b401a9169000a0214004802110f20094143916b0e46253a012c00d0052000401a9169005a008443c80c1000a003c960828d110e009458280c5239a2c94811402593ae01e2002c009011600340148001005a00840608085001e4b04a12839d004e123c26584cd004a17840028037078a104401790211af20dea01bc45314c600ec84040258012022c0068029000200b4010839d230a00d432780c125820a3420c8e831302031401240358be62262013c00d284a00a4000802d003e154424d9169116a2262010c001003e151c2a583030cf218448e882a91c8d003e00780211702009a016c56b00b5009e0068027284a0004960801f08d603ec2948a1c804f00a4006800100b60086317854b0a8e007c2b5802d06d20a32007c0290102)) (q (ReplayFast.packedGroup 3 0x6bc109862b11d613749348e3911fa12c418b8225058e372a009c01f00020a2c2ad8083000615dc2a4854f0a9a00c405a401180020a2c00192f5053e0a8c109864912b60a5a007c005001a039400080030516002c2ad857706fa007c0418007002e52ec7ec8285153e03c42a7869b0f4a116400786eb053e397c1098b18801f2954353897b1fed00360008003000a0a2c005855b0aee0df400380170206041c7ec82850a9a0b942a7800f001a4cec482400f8e460fbc36b83b70ffe298a006c01f000a0004145800b0ab6000c2bb8007002e040c07688c129763f6454f854d05ca15242a785e5001a256c8f182131faa) (q (ReplayFast.packedGroup 1 0x40c0768011001e003407280030516002c2ad857706fa007c04188c1050a2a7c2a682e50a92153c0f284191bce478c17d843702561edc3ff857b0026) (ReplayFast.packedGroup 0 0x91c6a001c9418005000e005c7ec80012976)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33755 : (runProg 6 (evenMask 217) (s33755,get4 s33755 0) p33755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h88 h90 h94 h96 h100 h102 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R (R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96) u128 128)
  have u76 := (R u108 (R u92 (R u80 Z610 80) 92) 108)
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u111 := (R u80 (R u79 Z746 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u96 (R u80 (R u79 Z787 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z792 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s33755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4104 u76 76),Z7368,(R u1 Z3 1)⟩,⟨Z1090,(R Z5035 u76 76),Z1090,Z1090⟩,⟨Z2189,Z5999,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z6898,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4356 u112 112),(R Z7563 u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨(R u92 Z1376 92),(R (R Z5174 u78 78) u112 112),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2510 49),Z6323,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,Z7013,Z3380,Z3380⟩⟩,⟨⟨Z481,(R (R Z4752 u72 72) u78 78),Z7764,Z481⟩,⟨(R Z1813 u100 100),Z5319,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2670 u56 56),Z6713,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3641,Z7129,Z3641,Z3641⟩⟩,⟨⟨Z948,(R Z4888 u72 72),Z948,Z948⟩,⟨Z2032,(R Z5648 u112 112),Z2032,Z2032⟩,⟨(R u49 Z2932 49),(R Z6797 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3823,(R Z7238 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4160 u78 78),(R Z7434 u94 94),(R u65 Z27 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5064 u78 78) u102 102),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2315,Z6071,Z2315,Z2315⟩,⟨Z3197,Z6916,Z3197,Z3197⟩⟩,⟨⟨Z251,(R (R Z4553 u100 100) u102 102),Z7614,Z251⟩,⟨(R (R Z1495 u94 94) u95 95),Z5201,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2535 113),Z6419,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,(R Z7039 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z4775 u72 72) u102 102),Z7802,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1873,(R Z5380 u100 100),Z1873,Z1873⟩,⟨(R u113 Z2727 113),Z6731,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3680,Z7150,Z3680,Z3680⟩⟩,⟨⟨Z977,(R (R (R Z4917 u76 76) u78 78) u112 112),Z977,Z977⟩,⟨Z2084,(R (R Z5759 u100 100) u102 102),Z2084,Z2084⟩,⟨(R u26 Z2980 26),(R Z6830 u94 94),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3880,Z7256,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4220 u102 102),(R (R Z7518 u88 88) u94 94),(R u1 Z44 1)⟩,⟨(R Z1205 u56 56),(R (R Z5084 u78 78) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2356,Z6139,Z2356,Z2356⟩,⟨(R u63 Z3237 63),Z6944,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4634 u112 112),(R Z7705 u94 94),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5246,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6555,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,Z7066,Z3505,Z3505⟩⟩,⟨⟨(R Z695 u16 16),(R Z4798 u72 72),Z7838,(R Z695 u16 16)⟩,⟨Z1929,(R Z5413 u112 112),Z1929,Z1929⟩,⟨(R Z2777 u56 56),Z6749,(R Z2777 u56 56),(R Z2777 u56 56)⟩,⟨Z3706,(R Z7177 u94 94),Z3706,Z3706⟩⟩,⟨⟨(R u92 Z1016 92),(R (R Z4942 u76 76) u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2134,(R (R Z5798 u102 102) u112 112),Z2134,Z2134⟩,⟨(R Z3017 u90 90),Z6849,(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨(R Z4002 u72 72),Z7279,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4276 u100 100),(R Z7538 u88 88),(R u1 Z104 1)⟩,⟨(R u26 Z1297 26),(R Z5125 u78 78),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2373,Z6227,Z2373,Z2373⟩,⟨Z3323,(R Z6989 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R Z378 u16 16),Z4732,(R Z7732 u94 94),(R Z378 u16 16)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5284 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),Z6627,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3566,(R Z7096 u94 94),Z3566,Z3566⟩⟩,⟨⟨Z864,(R (R Z4860 u72 72) u100 100),Z864,Z864⟩,⟨Z1948,(R Z5484 u112 112),Z1948,Z1948⟩,⟨(R u127 Z2847 127),Z6769,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3767,(R Z7207 u88 88),Z3767,Z3767⟩⟩,⟨⟨Z1074,(R (R Z4987 u76 76) u112 112),Z1074,Z1074⟩,⟨(R u108 Z2166 108),(R Z5843 u112 112),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3071,Z6878,Z3071,Z3071⟩,⟨(R Z4060 u76 76),(R Z7313 u88 88),(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4117 u76 76),Z7385,(R u1 Z8 1)⟩,⟨Z1094,(R (R Z5043 u76 76) u112 112),Z1094,Z1094⟩,⟨(R u108 Z2218 108),Z6019,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),Z6902,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z194,Z4424,(R Z7584 u94 94),Z194⟩,⟨(R u92 Z1429 92),(R (R Z5183 u78 78) u112 112),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2518 49),Z6347,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,Z7019,Z3395,Z3395⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4759 u72 72) u78 78) u102 102),Z7772,(R (R Z509 u76 76) u90 90)⟩,⟨Z1821,Z5325,Z1821,Z1821⟩,⟨(R u120 Z2678 120),(R Z6717 u88 88),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3647,Z7135,Z3647,Z3647⟩⟩,⟨⟨Z960,(R (R Z4899 u72 72) u112 112),Z960,Z960⟩,⟨Z2039,(R Z5670 u100 100),Z2039,Z2039⟩,⟨(R u113 Z2947 113),(R Z6802 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3854,(R Z7242 u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4175 u78 78) u112 112),Z7452,(R u65 Z31 65)⟩,⟨Z1135,(R (R Z5069 u78 78) u112 112),Z1135,Z1135⟩,⟨Z2327,Z6091,Z2327,Z2327⟩,⟨Z3203,Z6922,Z3203,Z3203⟩⟩,⟨⟨Z260,(R Z4572 u100 100),Z7629,Z260⟩,⟨(R u26 Z1505 26),Z5207,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2539 113),(R Z6495 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3460,Z7044,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z621 15),(R Z4782 u72 72),Z7813,(R u15 Z621 15)⟩,⟨Z1896,(R Z5385 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2738 113),Z6735,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7156,Z3686,Z3686⟩⟩,⟨⟨Z986,(R Z4922 u76 76),Z986,Z986⟩,⟨Z2107,(R Z5769 u100 100),Z2107,Z2107⟩,⟨Z2992,(R Z6835 u94 94),Z2992,Z2992⟩,⟨Z3886,Z7264,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4240 u112 112),(R Z7522 u88 88),(R u65 Z64 65)⟩,⟨(R u26 Z1236 26),(R (R Z5092 u78 78) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2360,Z6159,Z2360,Z2360⟩,⟨(R u127 Z3253 127),(R Z6949 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4658 u112 112),(R Z7711 u94 94),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5254 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2571 113),Z6571,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3519,Z7080,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4809 u72 72) u112 112),Z7850,(R u15 Z734 15)⟩,⟨Z1933,(R Z5439 u112 112),Z1933,Z1933⟩,⟨(R u120 Z2783 120),Z6754,(R u120 Z2783 120),(R u120 Z2783 120)⟩,⟨Z3733,Z7185,Z3733,Z3733⟩⟩,⟨⟨Z1046,(R Z4946 u76 76),Z1046,Z1046⟩,⟨Z2142,(R (R Z5807 u102 102) u112 112),Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z6856,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R (R Z4016 u72 72) u102 102),Z7287,(R (R Z4016 u72 72) u102 102),(R (R Z4016 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨Z141,Z4284,(R Z7544 u88 88),Z141⟩,⟨(R u26 Z1307 26),(R (R (R Z5148 u78 78) u100 100) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R Z6251 u94 94),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3327,Z6993,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4736 u72 72) u76 76),Z7739,(R u1 Z426 1)⟩,⟨(R Z1763 u102 102),Z5296,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2632 113),Z6647,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,Z7104,Z3578,Z3578⟩⟩,⟨⟨Z903,(R (R Z4866 u72 72) u100 100),Z903,Z903⟩,⟨Z2002,(R Z5504 u112 112),Z2002,Z2002⟩,⟨(R u120 Z2886 120),Z6775,(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨Z3774,(R Z7212 u88 88),Z3774,Z3774⟩⟩,⟨⟨Z1078,(R Z5000 u76 76),Z1078,Z1078⟩,⟨Z2171,(R Z5859 u112 112),Z2171,Z2171⟩,⟨(R (R Z3097 u28 28) u44 44),Z6882,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,⟨(R Z4064 u76 76),(R Z7318 u88 88),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u78 78),Z7396,(R u65 Z19 65)⟩,⟨Z1108,(R (R Z5052 u76 76) u112 112),Z1108,Z1108⟩,⟨(R u108 Z2271 108),Z6035,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3164 127),Z6907,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4448,Z7594,(R u1 Z211 1)⟩,⟨Z1452,(R (R Z5189 u78 78) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2527 113),(R Z6371 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3433,Z7026,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4764 u72 72) u78 78) u112 112),Z7784,(R u15 Z517 15)⟩,⟨Z1828,(R Z5348 u112 112),Z1828,Z1828⟩,⟨(R u120 Z2691 120),Z6722,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3656,Z7141,Z3656,Z3656⟩⟩,⟨⟨Z966,(R (R Z4905 u76 76) u78 78),Z966,Z966⟩,⟨Z2048,(R Z5679 u102 102),Z2048,Z2048⟩,⟨(R u113 Z2956 113),Z6808,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3861,(R Z7247 u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4188 u78 78),(R Z7494 u88 88),(R u1 Z36 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5075 u78 78),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R (R Z2343 u77 77) u111 111),Z6107,(R (R Z2343 u77 77) u111 111),(R (R Z2343 u77 77) u111 111)⟩,⟨Z3220,Z6930,Z3220,Z3220⟩⟩,⟨⟨Z267,(R Z4588 u100 100),(R Z7690 u94 94),Z267⟩,⟨Z1509,Z5217,Z1509,Z1509⟩,⟨(R u49 Z2543 49),(R Z6511 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,Z7049,Z3488,Z3488⟩⟩,⟨⟨Z680,(R Z4787 u72 72),Z7817,Z680⟩,⟨(R Z1918 u102 102),(R Z5393 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),Z6740,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3692,Z7161,Z3692,Z3692⟩⟩,⟨⟨Z999,(R (R Z4928 u76 76) u102 102),Z999,Z999⟩,⟨Z2112,(R (R Z5784 u100 100) u112 112),Z2112,Z2112⟩,⟨Z3003,Z6839,Z3003,Z3003⟩,⟨(R (R Z3980 u72 72) u78 78),Z7269,(R (R Z3980 u72 72) u78 78),(R (R Z3980 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4250,(R Z7527 u88 88),(R u65 Z68 65)⟩,⟨(R Z1283 u90 90),(R Z5100 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2364,(R Z6191 u94 94),Z2364,Z2364⟩,⟨(R u63 Z3265 63),(R Z6956 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z356,(R Z4680 u112 112),(R Z7717 u94 94),Z356⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5270 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6591,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3530,(R Z7085 u88 88),Z3530,Z3530⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4829 u72 72) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1937,(R (R Z5464 u100 100) u102 102),Z1937,Z1937⟩,⟨(R Z2804 u102 102),Z6758,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3756,(R Z7191 u94 94),Z3756,Z3756⟩⟩,⟨⟨Z1053,(R Z4951 u76 76),Z1053,Z1053⟩,⟨Z2146,(R Z5816 u102 102),Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z6865,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R (R Z4034 u72 72) u112 112),Z7291,(R (R Z4034 u72 72) u112 112),(R (R Z4034 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨Z160,Z4306,(R Z7549 u88 88),Z160⟩,⟨(R (R u26 Z1314 26) u28 28),(R (R Z5157 u78 78) u102 102),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6271,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3353,Z6999,Z3353,Z3353⟩⟩,⟨⟨Z459,(R (R (R Z4742 u72 72) u76 76) u102 102),Z7746,Z459⟩,⟨Z1786,Z5305,Z1786,Z1786⟩,⟨(R u113 Z2636 113),Z6667,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,(R Z7120 u94 94),Z3595,Z3595⟩⟩,⟨⟨Z913,(R (R Z4871 u72 72) u102 102),Z913,Z913⟩,⟨Z2015,(R (R Z5613 u100 100) u112 112),Z2015,Z2015⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z6779 u88 88),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,⟨Z3799,Z7217,Z3799,Z3799⟩⟩,⟨⟨Z1082,(R (R Z5020 u76 76) u100 100),Z1082,Z1082⟩,⟨(R u108 Z2176 108),Z5955,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u92 Z3106 92),Z6888,(R u92 Z3106 92),(R u92 Z3106 92)⟩,⟨(R (R Z4084 u76 76) u100 100),(R Z7350 u94 94),(R (R Z4084 u76 76) u100 100),(R (R Z4084 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4140 u78 78),(R Z7404 u88 88),(R u65 Z23 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5058 u78 78),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z6051,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨Z3177,Z6911,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z227 65),Z4468,Z7604,(R u65 Z227 65)⟩,⟨Z1471,Z5196,Z1471,Z1471⟩,⟨(R u113 Z2531 113),(R Z6391 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3439,Z7034,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z531 15),(R Z4769 u72 72),Z7796,(R u15 Z531 15)⟩,⟨Z1837,Z5361,Z1837,Z1837⟩,⟨(R u49 Z2706 49),Z6727,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3666,Z7145,Z3666,Z3666⟩⟩,⟨⟨Z971,(R (R (R Z4912 u76 76) u78 78) u102 102),Z971,Z971⟩,⟨(R Z2054 u56 56),(R (R Z5753 u100 100) u102 102),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2968,Z6815,Z2968,Z2968⟩,⟨Z3874,Z7251,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4204,(R Z7500 u88 88),(R u1 Z40 1)⟩,⟨Z1185,(R Z5080 u78 78),Z1185,Z1185⟩,⟨Z2348,(R Z6125 u94 94),Z2348,Z2348⟩,⟨(R (R Z3227 u94 94) u128 128),Z6936,(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨Z271,(R (R Z4606 u102 102) u112 112),(R Z7695 u94 94),Z271⟩,⟨(R u26 Z1519 26),(R Z5237 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2547 49),Z6535,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,(R Z7054 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z691,(R Z4792 u72 72),Z7827,Z691⟩,⟨Z1925,(R Z5404 u112 112),Z1925,Z1925⟩,⟨Z2773,Z6745,Z2773,Z2773⟩,⟨Z3699,Z7169,Z3699,Z3699⟩⟩,⟨⟨Z1006,(R Z4936 u76 76),Z1006,Z1006⟩,⟨Z2121,(R (R Z5792 u102 102) u112 112),Z2121,Z2121⟩,⟨(R Z3013 u90 90),Z6844,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨(R Z3988 u72 72),Z7274,(R Z3988 u72 72),(R Z3988 u72 72)⟩⟩⟩,⟨⟨⟨Z87,Z4264,(R Z7532 u88 88),Z87⟩,⟨(R u26 Z1293 26),(R Z5119 u78 78),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2368,Z6207,Z2368,Z2368⟩,⟨Z3318,(R Z6982 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z369,Z4704,(R Z7728 u94 94),Z369⟩,⟨Z1735,(R Z5277 u102 102),Z1735,Z1735⟩,⟨Z2594,Z6607,Z2594,Z2594⟩,⟨Z3547,(R Z7091 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4837 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1941,(R (R Z5477 u102 102) u112 112),Z1941,Z1941⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6763,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3761,(R Z7202 u88 88),Z3761,Z3761⟩⟩,⟨⟨Z1063,(R (R Z4962 u76 76) u112 112),Z1063,Z1063⟩,⟨Z2156,(R Z5833 u112 112),Z2156,Z2156⟩,⟨(R u127 Z3061 127),Z6870,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4048 u72 72),Z7305,(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨Z165,Z4322,(R Z7554 u88 88),Z165⟩,⟨(R Z1364 u28 28),(R (R Z5163 u78 78) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2477 u16 16) u44 44),Z6291,(R (R Z2477 u16 16) u44 44),(R (R Z2477 u16 16) u44 44)⟩,⟨Z3373,Z7007,Z3373,Z3373⟩⟩,⟨⟨(R u26 Z473 26),(R (R (R Z4747 u72 72) u76 76) u112 112),Z7752,(R u26 Z473 26)⟩,⟨Z1791,Z5312,Z1791,Z1791⟩,⟨Z2656,Z6699,Z2656,Z2656⟩,⟨Z3633,(R Z7125 u94 94),Z3633,Z3633⟩⟩,⟨⟨Z922,(R (R Z4879 u72 72) u112 112),Z922,Z922⟩,⟨(R (R Z2028 u71 71) u111 111),(R Z5624 u102 102),(R (R Z2028 u71 71) u111 111),(R (R Z2028 u71 71) u111 111)⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z6791,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨Z3813,Z7223,Z3813,Z3813⟩⟩,⟨⟨Z1086,(R (R Z5028 u76 76) u102 102),Z1086,Z1086⟩,⟨Z2180,Z5971,Z2180,Z2180⟩,⟨(R u108 (R u92 Z3113 92) 108),Z6893,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩,⟨(R Z4094 u76 76),Z7358,(R Z4094 u76 76),(R Z4094 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4108 u76 76) u112 112),Z7369,(R u1 Z4 1)⟩,⟨Z1091,(R (R Z5038 u76 76) u112 112),Z1091,Z1091⟩,⟨(R Z2212 u44 44),Z6003,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),Z6899,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4362,(R Z7564 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1393 u75 75) u95 95),(R Z5176 u78 78),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u49 Z2511 49),Z6327,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,Z7014,Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4753 u72 72) u78 78),Z7765,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R Z1814 u100 100),Z5320,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2671,Z6714,Z2671,Z2671⟩,⟨Z3642,Z7130,Z3642,Z3642⟩⟩,⟨⟨Z949,(R (R Z4890 u72 72) u112 112),Z949,Z949⟩,⟨Z2034,(R Z5649 u112 112),Z2034,Z2034⟩,⟨(R u113 Z2940 113),(R Z6798 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3830,(R Z7239 u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4168 u78 78),(R Z7441 u94 94),(R u65 Z28 65)⟩,⟨Z1129,(R Z5066 u78 78),Z1129,Z1129⟩,⟨Z2318,Z6075,Z2318,Z2318⟩,⟨Z3199,Z6917,Z3199,Z3199⟩⟩,⟨⟨Z256,(R (R Z4556 u100 100) u102 102),Z7616,Z256⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),Z5202,(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,⟨(R u113 Z2536 113),Z6423,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,Z7040,Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4776 u72 72),Z7804,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1892,(R Z5381 u100 100),Z1892,Z1892⟩,⟨(R u113 Z2731 113),Z6732,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3682,Z7151,Z3682,Z3682⟩⟩,⟨⟨Z980,(R (R Z4919 u76 76) u78 78),Z980,Z980⟩,⟨Z2090,(R (R Z5760 u100 100) u102 102),Z2090,Z2090⟩,⟨(R u26 Z2981 26),(R Z6831 u94 94),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3881,Z7259,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4224,(R (R Z7519 u88 88) u94 94),(R u1 Z45 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5086 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2357,Z6143,Z2357,Z2357⟩,⟨(R u63 Z3239 63),Z6945,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4636 u112 112),(R Z7708 u94 94),(R (R Z296 u72 72) u102 102)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5248 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2568 113),Z6559,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3506,Z7067,Z3506,Z3506⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4803 u72 72) u100 100),Z7839,(R Z697 u16 16)⟩,⟨Z1930,(R Z5414 u112 112),Z1930,Z1930⟩,⟨Z2778,(R Z6750 u88 88),Z2778,Z2778⟩,⟨Z3716,Z7178,Z3716,Z3716⟩⟩,⟨⟨(R Z1019 u88 88),(R (R Z4943 u76 76) u102 102),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2135,(R Z5801 u102 102),Z2135,Z2135⟩,⟨Z3018,Z6850,Z3018,Z3018⟩,⟨(R Z4004 u72 72),Z7280,(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4278 u102 102),(R Z7539 u88 88),(R u65 Z117 65)⟩,⟨(R u26 Z1298 26),(R Z5126 u78 78),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2380,Z6231,Z2380,Z2380⟩,⟨Z3324,(R Z6990 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z406,(R (R (R Z4733 u72 72) u76 76) u78 78),Z7734,Z406⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5288 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),Z6631,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,Z7097,Z3572,Z3572⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4861 u72 72) u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1977,Z5486,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6771,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3769,(R Z7208 u88 88),Z3769,Z3769⟩⟩,⟨⟨Z1075,(R Z4990 u76 76),Z1075,Z1075⟩,⟨Z2167,(R Z5849 u112 112),Z2167,Z2167⟩,⟨(R (R Z3094 u28 28) u44 44),Z6879,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,⟨(R Z4061 u76 76),(R Z7314 u88 88),(R Z4061 u76 76),(R Z4061 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4119 u76 76),Z7392,(R u1 Z9 1)⟩,⟨Z1095,(R (R Z5047 u76 76) u112 112),Z1095,Z1095⟩,⟨(R u108 Z2223 108),Z6023,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3154 127),(R Z6903 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4432 u100 100),(R Z7586 u94 94),(R u1 Z195 1)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z5185 u78 78),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u49 Z2524 49),(R (R Z6359 u88 88) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,Z7020,Z3397,Z3397⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4760 u72 72) u78 78),Z7775,(R (R Z510 u78 78) u90 90)⟩,⟨Z1822,Z5326,Z1822,Z1822⟩,⟨(R u120 Z2680 120),Z6718,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3649,Z7136,Z3649,Z3649⟩⟩,⟨⟨Z961,(R (R Z4900 u72 72) u112 112),Z961,Z961⟩,⟨Z2041,(R Z5671 u100 100),Z2041,Z2041⟩,⟨(R u113 Z2952 113),(R Z6803 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3858,(R Z7244 u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4176 u78 78) u112 112),Z7486,(R u65 Z32 65)⟩,⟨Z1153,(R Z5071 u78 78),Z1153,Z1153⟩,⟨Z2329,Z6095,Z2329,Z2329⟩,⟨Z3208,Z6925,Z3208,Z3208⟩⟩,⟨⟨Z261,(R (R Z4574 u100 100) u112 112),Z7631,Z261⟩,⟨(R u26 Z1506 26),(R Z5212 u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2540 113),(R Z6499 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,Z7045,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z622 15),(R Z4783 u72 72),Z7814,(R u15 Z622 15)⟩,⟨Z1897,(R (R Z5386 u102 102) u112 112),Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R Z6737 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3689,Z7157,Z3689,Z3689⟩⟩,⟨⟨Z989,(R Z4924 u76 76),Z989,Z989⟩,⟨Z2108,(R (R Z5770 u100 100) u112 112),Z2108,Z2108⟩,⟨Z2994,(R Z6836 u94 94),Z2994,Z2994⟩,⟨(R (R Z3974 u72 72) u76 76),Z7265,(R (R Z3974 u72 72) u76 76),(R (R Z3974 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4245,(R Z7523 u88 88),(R u65 Z65 65)⟩,⟨Z1274,(R (R Z5093 u78 78) u102 102),Z1274,Z1274⟩,⟨Z2361,Z6163,Z2361,Z2361⟩,⟨(R u127 Z3254 127),(R Z6951 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4668,(R Z7714 u94 94),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5256,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),Z6575,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3521,Z7081,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z735 15),(R Z4811 u72 72),Z7851,(R u15 Z735 15)⟩,⟨Z1934,Z5441,Z1934,Z1934⟩,⟨(R u120 Z2790 120),Z6755,(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3742,Z7186,Z3742,Z3742⟩⟩,⟨⟨Z1048,(R Z4947 u76 76),Z1048,Z1048⟩,⟨Z2143,(R Z5810 u102 102),Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z6859,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4020 u72 72),Z7288,(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨Z146,Z4296,(R Z7545 u88 88),Z146⟩,⟨(R u26 Z1308 26),(R (R (R Z5153 u78 78) u100 100) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),Z6255,(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3328,Z6994,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4738 u72 72) u76 76),Z7740,(R u65 Z440 65)⟩,⟨Z1765,(R Z5299 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6651,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3579,Z7106,Z3579,Z3579⟩⟩,⟨⟨Z909,(R (R Z4867 u72 72) u100 100),Z909,Z909⟩,⟨Z2004,(R Z5505 u112 112),Z2004,Z2004⟩,⟨(R u120 Z2888 120),Z6776,(R u120 Z2888 120),(R u120 Z2888 120)⟩,⟨Z3793,(R Z7213 u88 88),Z3793,Z3793⟩⟩,⟨⟨Z1079,(R (R (R Z5012 u76 76) u100 100) u102 102),Z1079,Z1079⟩,⟨(R u108 Z2173 108),(R Z5864 u112 112),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3099,Z6883,Z3099,Z3099⟩,⟨(R Z4072 u76 76),(R Z7319 u88 88),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4126 u78 78),Z7397,(R u65 Z20 65)⟩,⟨Z1109,(R (R Z5053 u76 76) u112 112),Z1109,Z1109⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6039,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3165 127),Z6908,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4452,Z7595,(R u1 Z212 1)⟩,⟨Z1468,(R Z5192 u78 78),Z1468,Z1468⟩,⟨(R u113 Z2528 113),(R Z6375 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z7031,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4766 u72 72) u78 78),Z7786,(R u15 Z518 15)⟩,⟨Z1830,Z5350,Z1830,Z1830⟩,⟨(R Z2697 u100 100),Z6723,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3661,Z7142,Z3661,Z3661⟩⟩,⟨⟨Z967,(R (R Z4906 u76 76) u78 78),Z967,Z967⟩,⟨(R Z2051 u56 56),(R Z5694 u112 112),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2958 113),Z6809,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3863,Z7248,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4190,(R Z7497 u88 88),(R u1 Z37 1)⟩,⟨(R (R (R Z1179 u71 71) u88 88) u95 95),(R Z5076 u78 78),(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R (R Z1179 u71 71) u88 88) u95 95)⟩,⟨(R (R Z2344 u77 77) u111 111),Z6111,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R Z3224 u128 128),Z6931,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z268,(R Z4592 u102 102),(R Z7691 u94 94),Z268⟩,⟨Z1510,(R Z5218 u112 112),Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R Z6519 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,Z7050,Z3489,Z3489⟩⟩,⟨⟨Z688,(R (R Z4789 u72 72) u100 100),Z7820,Z688⟩,⟨(R Z1919 u102 102),Z5395,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,Z6741,Z2750,Z2750⟩,⟨Z3694,Z7162,Z3694,Z3694⟩⟩,⟨⟨Z1000,(R Z4930 u76 76),Z1000,Z1000⟩,⟨Z2113,(R (R Z5785 u100 100) u112 112),Z2113,Z2113⟩,⟨Z3005,Z6840,Z3005,Z3005⟩,⟨(R Z3982 u72 72),Z7270,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4252,(R Z7528 u88 88),(R u65 Z69 65)⟩,⟨(R Z1285 u90 90),(R Z5115 u78 78),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2365,Z6195,Z2365,Z2365⟩,⟨(R u63 Z3267 63),(R Z6957 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z359,(R Z4693 u112 112),(R Z7720 u94 94),Z359⟩,⟨Z1712,(R (R Z5273 u100 100) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2576 113),Z6595,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3542,(R Z7087 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4831 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1938,(R Z5472 u100 100),Z1938,Z1938⟩,⟨Z2806,Z6760,Z2806,Z2806⟩,⟨Z3758,Z7192,Z3758,Z3758⟩⟩,⟨⟨Z1057,(R (R Z4957 u76 76) u102 102),Z1057,Z1057⟩,⟨Z2153,(R Z5819 u112 112),Z2153,Z2153⟩,⟨(R u127 Z3050 127),Z6866,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R (R Z4036 u72 72) u112 112),Z7292,(R (R Z4036 u72 72) u112 112),(R (R Z4036 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨Z161,Z4310,(R Z7550 u88 88),Z161⟩,⟨Z1341,(R (R Z5158 u78 78) u102 102),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6279,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,Z7000,Z3357,Z3357⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4743 u72 72) u76 76),Z7747,(R u26 Z465 26)⟩,⟨Z1787,Z5306,Z1787,Z1787⟩,⟨Z2645,Z6671,Z2645,Z2645⟩,⟨Z3613,(R Z7121 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z4872 u72 72) u102 102) u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2024 u111 111),(R Z5616 u100 100),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),(R Z6782 u94 94),(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,⟨Z3800,Z7218,Z3800,Z3800⟩⟩,⟨⟨Z1083,(R (R Z5022 u76 76) u102 102),Z1083,Z1083⟩,⟨(R u108 Z2177 108),Z5959,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z6890 u94 94),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩,⟨(R (R Z4086 u76 76) u102 102),(R Z7351 u94 94),(R (R Z4086 u76 76) u102 102),(R (R Z4086 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4142 u78 78),(R Z7408 u88 88),(R u65 Z24 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5060 u78 78),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z6059 u94 94),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨Z3194,Z6913,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z239 65),(R Z4476 u100 100),Z7608,(R u65 Z239 65)⟩,⟨Z1473,(R Z5198 u100 100),Z1473,Z1473⟩,⟨(R u113 Z2532 113),(R Z6395 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3445,Z7035,Z3445,Z3445⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4771 u72 72),Z7799,(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1843 u44 44),(R (R Z5373 u100 100) u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2707 49),Z6728,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,Z7146,Z3668,Z3668⟩⟩,⟨⟨Z973,(R (R Z4913 u76 76) u78 78),Z973,Z973⟩,⟨(R Z2055 u56 56),(R (R Z5754 u100 100) u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u26 Z2969 26),Z6816,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3875,Z7253,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4208,(R (R Z7512 u88 88) u94 94),(R u1 Z41 1)⟩,⟨Z1188,(R Z5081 u78 78),Z1188,Z1188⟩,⟨Z2350,(R Z6127 u94 94),Z2350,Z2350⟩,⟨(R (R Z3229 u94 94) u128 128),Z6939,(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨Z272,(R (R Z4608 u102 102) u112 112),(R Z7696 u94 94),Z272⟩,⟨Z1520,(R Z5238 u102 102),Z1520,Z1520⟩,⟨(R u49 Z2548 49),Z6539,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,(R Z7057 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R Z692 u16 16),(R Z4793 u72 72),Z7828,(R Z692 u16 16)⟩,⟨Z1926,(R Z5408 u112 112),Z1926,Z1926⟩,⟨(R Z2774 u56 56),Z6746,(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3701,Z7171,Z3701,Z3701⟩⟩,⟨⟨(R u92 Z1010 92),(R Z4937 u76 76),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2130,(R Z5794 u102 102),Z2130,Z2130⟩,⟨(R Z3014 u90 90),Z6845,(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨(R Z3990 u72 72),Z7275,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨Z88,Z4266,(R Z7535 u88 88),Z88⟩,⟨(R u26 Z1294 26),(R Z5121 u78 78),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2369,Z6211,Z2369,Z2369⟩,⟨Z3319,(R Z6983 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z372,(R Z4716 u112 112),(R Z7729 u94 94),Z372⟩,⟨Z1736,(R Z5280 u102 102),Z1736,Z1736⟩,⟨(R u49 Z2597 49),Z6615,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3551,(R Z7092 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4845 u72 72) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1942,(R Z5479 u102 102),Z1942,Z1942⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6764,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z3763,(R (R Z7204 u88 88) u94 94),Z3763,Z3763⟩⟩,⟨⟨Z1070,(R Z4964 u76 76),Z1070,Z1070⟩,⟨(R u108 Z2163 108),(R Z5834 u112 112),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3062 127),Z6871,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R Z4052 u76 76) u78 78),(R Z7307 u88 88),(R (R Z4052 u76 76) u78 78),(R (R Z4052 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z167,Z4338,(R Z7556 u88 88),Z167⟩,⟨(R Z1366 u28 28),(R (R Z5164 u78 78) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2478 u16 16),(R Z6295 u88 88),(R Z2478 u16 16),(R Z2478 u16 16)⟩,⟨Z3375,Z7008,Z3375,Z3375⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4749 u72 72) u76 76),Z7753,(R u26 Z475 26)⟩,⟨Z1808,Z5314,Z1808,Z1808⟩,⟨Z2667,Z6703,Z2667,Z2667⟩,⟨Z3635,(R Z7126 u94 94),Z3635,Z3635⟩⟩,⟨⟨Z940,(R Z4881 u72 72),Z940,Z940⟩,⟨(R (R Z2029 u71 71) u111 111),(R Z5628 u112 112),(R (R Z2029 u71 71) u111 111),(R (R Z2029 u71 71) u111 111)⟩,⟨Z2912,(R Z6793 u88 88),Z2912,Z2912⟩,⟨Z3814,Z7224,Z3814,Z3814⟩⟩,⟨⟨Z1087,(R Z5029 u76 76),Z1087,Z1087⟩,⟨Z2181,(R Z5975 u88 88),Z2181,Z2181⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6894,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩,⟨(R Z4096 u76 76),Z7359,(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4114 u76 76),Z7370,(R u1 Z5 1)⟩,⟨Z1092,(R Z5040 u76 76),Z1092,Z1092⟩,⟨(R Z2214 u44 44),Z6007,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),Z6900,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z4364,(R Z7565 u88 88),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R Z5177 u78 78),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R u49 Z2514 49),Z6335,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3393,Z7015,Z3393,Z3393⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4755 u72 72) u78 78),Z7767,(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1815 u100 100),Z5321,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2672 u56 56),Z6715,(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3644,Z7133,Z3644,Z3644⟩⟩,⟨⟨Z950,(R (R Z4894 u72 72) u112 112),Z950,Z950⟩,⟨Z2035,(R Z5665 u100 100),Z2035,Z2035⟩,⟨(R u113 Z2943 113),(R Z6799 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3842,(R Z7240 u94 94),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4173 u78 78) u112 112),(R Z7442 u94 94),(R u65 Z29 65)⟩,⟨Z1130,(R Z5067 u78 78),Z1130,Z1130⟩,⟨Z2321,Z6079,Z2321,Z2321⟩,⟨Z3200,(R Z6918 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z257,(R Z4560 u100 100),Z7627,Z257⟩,⟨(R (R (R Z1497 u77 77) u94 94) u95 95),(R Z5204 u112 112),(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R (R Z1497 u77 77) u94 94) u95 95)⟩,⟨(R u113 Z2537 113),Z6435,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R Z7042 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z619 15),(R Z4777 u72 72),Z7807,(R u15 Z619 15)⟩,⟨Z1893,(R Z5382 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2732 113),Z6733,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3683,Z7152,Z3683,Z3683⟩⟩,⟨⟨Z982,(R (R Z4920 u76 76) u78 78),Z982,Z982⟩,⟨Z2104,(R Z5761 u100 100),Z2104,Z2104⟩,⟨(R u26 Z2984 26),(R Z6832 u94 94),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3882,Z7261,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,(R (R Z7520 u88 88) u94 94),(R u65 Z62 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5087 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2358,Z6147,Z2358,Z2358⟩,⟨(R u63 Z3242 63),(R Z6946 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4644,(R Z7709 u94 94),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5249 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),Z6563,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3510,(R Z7071 u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4804 u72 72) u102 102),Z7841,(R u15 Z731 15)⟩,⟨Z1931,Z5417,Z1931,Z1931⟩,⟨(R Z2779 u56 56),Z6751,(R Z2779 u56 56),(R Z2779 u56 56)⟩,⟨Z3719,Z7181,Z3719,Z3719⟩⟩,⟨⟨Z1023,(R Z4944 u76 76),Z1023,Z1023⟩,⟨Z2136,(R Z5802 u102 102),Z2136,Z2136⟩,⟨(R u63 Z3019 63),Z6853,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R (R Z4010 u72 72) u100 100),Z7281,(R (R Z4010 u72 72) u100 100),(R (R Z4010 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4280 u102 102),(R Z7542 u88 88),(R u65 Z118 65)⟩,⟨(R u26 Z1305 26),(R (R Z5128 u78 78) u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6235,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3325,(R Z6991 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4734 u72 72) u76 76),Z7737,(R u1 Z411 1)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5290,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),Z6639,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3574,Z7098,Z3574,Z3574⟩⟩,⟨⟨Z887,(R (R Z4863 u72 72) u100 100),Z887,Z887⟩,⟨Z1978,Z5487,Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6772,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3771,(R Z7209 u88 88),Z3771,Z3771⟩⟩,⟨⟨Z1076,(R (R Z4993 u76 76) u102 102),Z1076,Z1076⟩,⟨Z2168,(R Z5853 u112 112),Z2168,Z2168⟩,⟨(R (R Z3095 u28 28) u44 44),Z6880,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,⟨(R Z4062 u76 76),(R Z7316 u88 88),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4120 u76 76),Z7393,(R u1 Z12 1)⟩,⟨Z1096,(R Z5049 u76 76),Z1096,Z1096⟩,⟨Z2229,Z6027,Z2229,Z2229⟩,⟨(R u127 Z3162 127),Z6904,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4436 u102 102),(R Z7587 u94 94),(R u1 Z200 1)⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),(R Z5186 u78 78),(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,⟨(R u113 Z2525 113),(R Z6363 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,Z7021,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4761 u72 72) u78 78),Z7778,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1824,(R Z5342 u100 100),Z1824,Z1824⟩,⟨(R u120 Z2684 120),(R Z6720 u94 94),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3651,Z7137,Z3651,Z3651⟩⟩,⟨⟨Z964,(R Z4903 u72 72),Z964,Z964⟩,⟨Z2043,(R (R Z5676 u102 102) u112 112),Z2043,Z2043⟩,⟨(R u113 Z2953 113),(R Z6804 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3859,(R Z7245 u94 94),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4184 u78 78),(R (R Z7490 u88 88) u94 94),(R u65 Z34 65)⟩,⟨Z1168,(R Z5072 u78 78),Z1168,Z1168⟩,⟨Z2338,Z6099,Z2338,Z2338⟩,⟨Z3209,Z6928,Z3209,Z3209⟩⟩,⟨⟨Z262,(R (R Z4576 u100 100) u112 112),(R Z7688 u94 94),Z262⟩,⟨(R u26 Z1507 26),(R Z5213 u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2541,(R Z6503 u94 94),Z2541,Z2541⟩,⟨Z3465,Z7046,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z630 15),(R Z4784 u72 72),Z7815,(R u15 Z630 15)⟩,⟨Z1911,(R Z5388 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z6738,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3690,Z7159,Z3690,Z3690⟩⟩,⟨⟨(R Z995 u28 28),(R Z4925 u76 76),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2109,(R (R Z5775 u100 100) u112 112),Z2109,Z2109⟩,⟨Z2997,(R Z6837 u94 94),Z2997,Z2997⟩,⟨(R (R Z3976 u72 72) u76 76),Z7266,(R (R Z3976 u72 72) u76 76),(R (R Z3976 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R Z7524 u88 88),(R u65 Z66 65)⟩,⟨Z1280,(R Z5094 u78 78),Z1280,Z1280⟩,⟨Z2362,Z6167,Z2362,Z2362⟩,⟨(R u127 Z3257 127),(R Z6952 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4672,(R Z7715 u94 94),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5268 u100 100) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),Z6579,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3524,(R Z7082 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z737 15),(R Z4812 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1935,Z5442,Z1935,Z1935⟩,⟨(R u120 Z2792 120),Z6756,(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3745,Z7187,Z3745,Z3745⟩⟩,⟨⟨Z1051,(R (R Z4948 u76 76) u112 112),Z1051,Z1051⟩,⟨Z2144,(R (R Z5812 u102 102) u112 112),Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z6862,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4028 u72 72),Z7289,(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨Z158,(R Z4298 u112 112),(R Z7546 u88 88),Z158⟩,⟨(R (R u26 Z1309 26) u28 28),(R (R Z5155 u78 78) u100 100),(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6263,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,Z6997,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4739 u72 72) u76 76),Z7744,(R u65 Z441 65)⟩,⟨Z1770,Z5302,Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z6659,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7118 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4868 u72 72) u102 102),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2006,Z5508,Z2006,Z2006⟩,⟨(R u120 Z2891 120),Z6777,(R u120 Z2891 120),(R u120 Z2891 120)⟩,⟨Z3794,(R Z7214 u88 88),Z3794,Z3794⟩⟩,⟨⟨Z1080,(R (R Z5014 u76 76) u100 100),Z1080,Z1080⟩,⟨(R u108 Z2174 108),(R Z5865 u112 112),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u92 Z3101 92),Z6884,(R u92 Z3101 92),(R u92 Z3101 92)⟩,⟨(R Z4076 u76 76),(R Z7321 u94 94),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u78 78),(R (R Z7400 u88 88) u94 94),(R u65 Z21 65)⟩,⟨Z1112,(R Z5056 u76 76),Z1112,Z1112⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z6043,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3166 127),Z6909,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4456 u112 112),Z7596,(R u1 Z213 1)⟩,⟨Z1469,Z5193,Z1469,Z1469⟩,⟨(R u113 Z2529 113),(R Z6379 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3436,Z7032,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4767 u72 72) u78 78),Z7791,(R u15 Z519 15)⟩,⟨Z1831,Z5351,Z1831,Z1831⟩,⟨Z2700,Z6724,Z2700,Z2700⟩,⟨Z3663,Z7143,Z3663,Z3663⟩⟩,⟨⟨Z969,(R (R Z4908 u76 76) u78 78),Z969,Z969⟩,⟨Z2052,(R Z5703 u112 112),Z2052,Z2052⟩,⟨Z2961,Z6812,Z2961,Z2961⟩,⟨Z3866,Z7249,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4192,(R Z7498 u88 88),(R u1 Z38 1)⟩,⟨(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R Z5078 u78 78) u100 100),(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R (R Z1180 u71 71) u88 88) u95 95)⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z6115 u88 88),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R (R Z3225 u94 94) u128 128),(R Z6932 u88 88),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨Z269,(R Z4593 u102 102),(R Z7693 u94 94),Z269⟩,⟨(R u26 Z1517 26),Z5220,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2545 49),(R Z6527 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,Z7051,Z3491,Z3491⟩⟩,⟨⟨Z689,(R (R Z4790 u72 72) u102 102),Z7821,Z689⟩,⟨(R Z1920 u102 102),Z5396,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,Z6742,Z2753,Z2753⟩,⟨Z3696,Z7167,Z3696,Z3696⟩⟩,⟨⟨(R u92 Z1004 92),(R (R Z4933 u76 76) u112 112),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2115,(R Z5788 u100 100),Z2115,Z2115⟩,⟨Z3008,Z6841,Z3008,Z3008⟩,⟨(R Z3984 u72 72),Z7271,(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4254,(R Z7529 u88 88),(R u65 Z70 65)⟩,⟨(R Z1286 u90 90),(R (R Z5117 u78 78) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2366,Z6199,Z2366,Z2366⟩,⟨(R u63 Z3270 63),(R Z6958 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z365,(R Z4694 u112 112),(R Z7722 u94 94),Z365⟩,⟨Z1723,(R Z5275 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2577 113),Z6599,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3545,(R Z7088 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4834 u72 72) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1939,(R Z5473 u102 102),Z1939,Z1939⟩,⟨(R u63 Z2826 63),Z6761,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3759,Z7199,Z3759,Z3759⟩⟩,⟨⟨Z1058,(R Z4958 u76 76),Z1058,Z1058⟩,⟨Z2154,(R Z5824 u112 112),Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z6867,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4044 u72 72),(R Z7296 u94 94),(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨Z162,Z4312,(R Z7551 u88 88),Z162⟩,⟨(R Z1362 u28 28),(R (R Z5160 u78 78) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2475 u44 44),Z6283,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3359,Z7005,Z3359,Z3359⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4744 u72 72) u76 76),Z7750,(R u26 Z471 26)⟩,⟨Z1788,(R Z5308 u112 112),Z1788,Z1788⟩,⟨Z2647,Z6691,Z2647,Z2647⟩,⟨Z3620,(R Z7122 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4874 u72 72) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2025 u71 71) u111 111),(R (R Z5621 u102 102) u112 112),(R (R Z2025 u71 71) u111 111),(R (R Z2025 u71 71) u111 111)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z6789,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,⟨Z3810,Z7219,Z3810,Z3810⟩⟩,⟨⟨Z1084,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1084,Z1084⟩,⟨(R u108 Z2178 108),Z5963,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3111 108),Z6891,(R u108 Z3111 108),(R u108 Z3111 108)⟩,⟨(R (R Z4088 u76 76) u102 102),Z7354,(R (R Z4088 u76 76) u102 102),(R (R Z4088 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4154 u78 78) u102 102),(R Z7409 u88 88),(R u65 Z25 65)⟩,⟨(R Z1125 u88 88),(R Z5061 u78 78),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2295,Z6063,Z2295,Z2295⟩,⟨Z3195,Z6914,Z3195,Z3195⟩⟩,⟨⟨Z247,(R Z4480 u102 102),Z7610,Z247⟩,⟨Z1491,(R Z5199 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2533 113),(R Z6399 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,Z7036,Z3451,Z3451⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4772 u72 72),Z7800,(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1844 u44 44),(R Z5374 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2717 49),Z6729,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3670,Z7148,Z3670,Z3670⟩⟩,⟨⟨Z974,(R (R Z4914 u76 76) u78 78),Z974,Z974⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R Z5755 u100 100) u102 102),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z2977,Z6817,Z2977,Z2977⟩,⟨Z3878,Z7254,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4214 u100 100),(R (R Z7514 u88 88) u94 94),(R u1 Z42 1)⟩,⟨Z1194,(R Z5082 u78 78),Z1194,Z1194⟩,⟨Z2351,Z6131,Z2351,Z2351⟩,⟨(R u63 Z3233 63),Z6942,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z273,(R Z4616 u102 102),(R Z7702 u94 94),Z273⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5241,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6543,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,Z7058,Z3498,Z3498⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4795 u72 72) u112 112),Z7829,(R Z693 u16 16)⟩,⟨Z1927,Z5410,Z1927,Z1927⟩,⟨(R Z2775 u56 56),Z6747,(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3703,Z7172,Z3703,Z3703⟩⟩,⟨⟨(R u92 Z1011 92),(R Z4939 u76 76),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2131,(R Z5795 u102 102),Z2131,Z2131⟩,⟨(R Z3015 u90 90),Z6846,(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨(R Z3998 u72 72),Z7276,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4268,(R Z7536 u88 88),(R u1 Z91 1)⟩,⟨(R u26 Z1295 26),(R Z5122 u78 78),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2370,Z6219,Z2370,Z2370⟩,⟨Z3320,(R Z6985 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z375 u16 16),(R Z4718 u112 112),(R Z7730 u94 94),(R Z375 u16 16)⟩,⟨Z1737,(R (R Z5281 u102 102) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2598 49),Z6619,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3563,(R Z7093 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4847 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1943,(R Z5480 u102 102),Z1943,Z1943⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6765 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨Z3764,(R Z7205 u88 88),Z3764,Z3764⟩⟩,⟨⟨Z1071,(R Z4965 u76 76),Z1071,Z1071⟩,⟨(R u108 Z2164 108),Z5837,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3063 127),Z6872,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4056 u76 76),(R (R Z7309 u88 88) u94 94),(R Z4056 u76 76),(R Z4056 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4352,(R Z7561 u88 88),(R (R Z188 u72 72) u76 76)⟩,⟨(R u92 Z1369 92),(R (R Z5168 u78 78) u112 112),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R (R Z2479 u16 16) u44 44),Z6311,(R (R Z2479 u16 16) u44 44),(R (R Z2479 u16 16) u44 44)⟩,⟨Z3376,Z7009,Z3376,Z3376⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4750 u72 72) u76 76),Z7755,(R u26 Z476 26)⟩,⟨Z1809,(R Z5317 u100 100),Z1809,Z1809⟩,⟨(R Z2668 u56 56),Z6707,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3637,(R Z7127 u94 94),Z3637,Z3637⟩⟩,⟨⟨Z941,(R Z4882 u72 72),Z941,Z941⟩,⟨Z2030,(R Z5639 u112 112),Z2030,Z2030⟩,⟨(R u49 Z2920 49),(R (R Z6795 u88 88) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3816,Z7225,Z3816,Z3816⟩⟩,⟨⟨Z1088,(R (R Z5032 u76 76) u112 112),Z1088,Z1088⟩,⟨Z2182,Z5991,Z2182,Z2182⟩,⟨Z3124,Z6895,Z3124,Z3124⟩,⟨(R Z4098 u76 76),Z7360,(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4116 u76 76),Z7376,(R u1 Z7 1)⟩,⟨Z1093,(R Z5041 u76 76),Z1093,Z1093⟩,⟨(R u108 Z2217 108),Z6015,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3152 127),Z6901,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4366,(R Z7566 u88 88),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R Z5179 u78 78) u112 112),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u49 Z2515 49),Z6343,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3394,Z7018,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z4758 u72 72) u78 78) u100 100),Z7768,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1819,(R Z5323 u112 112),Z1819,Z1819⟩,⟨(R Z2673 u56 56),Z6716,(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3645,Z7134,Z3645,Z3645⟩⟩,⟨⟨Z952,(R Z4897 u72 72),Z952,Z952⟩,⟨Z2037,(R (R Z5668 u100 100) u112 112),Z2037,Z2037⟩,⟨(R u113 Z2946 113),(R Z6800 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3847,(R Z7241 u94 94),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4174 u78 78) u112 112),Z7451,(R u65 Z30 65)⟩,⟨Z1132,(R Z5068 u78 78),Z1132,Z1132⟩,⟨Z2326,Z6087,Z2326,Z2326⟩,⟨Z3201,(R Z6921 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z258,(R Z4561 u100 100),Z7628,Z258⟩,⟨(R (R Z1499 u77 77) u95 95),Z5206,(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R u113 Z2538 113),Z6447,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,Z7043,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4780 u72 72) u112 112),Z7812,(R u15 Z620 15)⟩,⟨Z1894,(R Z5383 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2733 113),(R Z6734 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3684,Z7154,Z3684,Z3684⟩⟩,⟨⟨Z983,(R Z4921 u76 76),Z983,Z983⟩,⟨Z2105,(R (R Z5764 u100 100) u112 112),Z2105,Z2105⟩,⟨Z2986,(R Z6833 u94 94),Z2986,Z2986⟩,⟨Z3883,Z7262,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4236,(R (R Z7521 u88 88) u94 94),(R u65 Z63 65)⟩,⟨Z1235,(R Z5089 u78 78),Z1235,Z1235⟩,⟨Z2359,Z6155,Z2359,Z2359⟩,⟨(R u63 Z3247 63),(R (R Z6948 u88 88) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4648,(R Z7710 u94 94),(R (R Z298 u78 78) u102 102)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5253,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z6567,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3517,Z7072,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z732 15),(R Z4806 u72 72),Z7842,(R u15 Z732 15)⟩,⟨Z1932,Z5436,Z1932,Z1932⟩,⟨(R u120 Z2781 120),(R Z6753 u94 94),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3724,Z7184,Z3724,Z3724⟩⟩,⟨⟨Z1025,(R Z4945 u76 76),Z1025,Z1025⟩,⟨Z2141,(R (R Z5803 u102 102) u112 112),Z2141,Z2141⟩,⟨(R u63 Z3023 63),Z6855,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R (R Z4012 u72 72) u100 100),Z7282,(R (R Z4012 u72 72) u100 100),(R (R Z4012 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4282,(R Z7543 u88 88),(R u65 Z130 65)⟩,⟨(R u26 Z1306 26),(R (R Z5129 u78 78) u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),Z6243,(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨Z3326,Z6992,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4735 u72 72) u76 76),Z7738,(R u1 Z415 1)⟩,⟨(R Z1762 u100 100),(R Z5294 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2624 113),Z6643,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3575,Z7103,Z3575,Z3575⟩⟩,⟨⟨Z902,(R (R (R Z4864 u72 72) u100 100) u112 112),Z902,Z902⟩,⟨Z2001,Z5492,Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6773,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3773,(R Z7211 u88 88),Z3773,Z3773⟩⟩,⟨⟨Z1077,(R (R Z4998 u76 76) u112 112),Z1077,Z1077⟩,⟨Z2169,(R Z5858 u112 112),Z2169,Z2169⟩,⟨(R (R Z3096 u28 28) u44 44),Z6881,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨(R Z4063 u76 76),(R Z7317 u88 88),(R Z4063 u76 76),(R Z4063 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4122 u78 78),Z7395,(R u1 Z18 1)⟩,⟨Z1101,(R Z5050 u76 76),Z1101,Z1101⟩,⟨(R (R Z2241 u75 75) u111 111),Z6031,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨(R u127 Z3163 127),(R Z6906 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4440,Z7593,(R u1 Z201 1)⟩,⟨Z1447,(R (R Z5188 u78 78) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R Z6367 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,Z7024,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4763 u72 72) u78 78),Z7779,(R u15 Z513 15)⟩,⟨Z1825,(R Z5343 u102 102),Z1825,Z1825⟩,⟨(R u120 Z2686 120),Z6721,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3654,Z7138,Z3654,Z3654⟩⟩,⟨⟨Z965,(R (R Z4904 u76 76) u78 78),Z965,Z965⟩,⟨Z2045,(R Z5678 u102 102),Z2045,Z2045⟩,⟨(R u113 Z2955 113),(R Z6805 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3860,(R Z7246 u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,(R Z4186 u78 78),(R Z7491 u88 88),Z35⟩,⟨(R (R (R Z1176 u71 71) u88 88) u95 95),(R Z5073 u78 78),(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R (R Z1176 u71 71) u88 88) u95 95)⟩,⟨(R Z2342 u111 111),Z6103,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3211,Z6929,Z3211,Z3211⟩⟩,⟨⟨Z263,(R Z4586 u100 100),(R Z7689 u94 94),Z263⟩,⟨Z1508,Z5214,Z1508,Z1508⟩,⟨(R u49 Z2542 49),(R Z6507 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,Z7047,Z3467,Z3467⟩⟩,⟨⟨Z643,(R Z4786 u72 72),Z7816,Z643⟩,⟨Z1912,(R Z5389 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2744 113),Z6739,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3691,Z7160,Z3691,Z3691⟩⟩,⟨⟨(R u92 Z998 92),(R (R Z4927 u76 76) u100 100),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2110,(R (R Z5779 u100 100) u112 112),Z2110,Z2110⟩,⟨Z3002,(R Z6838 u94 94),Z3002,Z3002⟩,⟨(R (R Z3978 u72 72) u78 78),Z7268,(R (R Z3978 u72 72) u78 78),(R (R Z3978 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4247,(R Z7525 u88 88),(R u65 Z67 65)⟩,⟨(R Z1282 u90 90),(R (R Z5098 u78 78) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2363,(R Z6179 u88 88),Z2363,Z2363⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z6955 u88 88),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4678 u112 112),(R Z7716 u94 94),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5269 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2574 113),Z6587,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3525,(R (R Z7084 u88 88) u94 94),Z3525,Z3525⟩⟩,⟨⟨(R (R u15 Z741 15) u16 16),(R (R Z4828 u72 72) u100 100),(R (R u15 Z741 15) u16 16),(R (R u15 Z741 15) u16 16)⟩,⟨Z1936,(R Z5450 u112 112),Z1936,Z1936⟩,⟨(R u120 Z2794 120),Z6757,(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3746,(R Z7188 u88 88),Z3746,Z3746⟩⟩,⟨⟨Z1052,(R Z4950 u76 76),Z1052,Z1052⟩,⟨Z2145,(R (R Z5813 u102 102) u112 112),Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z6863,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z4032 u72 72),Z7290,(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨Z159,(R Z4300 u112 112),(R Z7548 u88 88),Z159⟩,⟨(R (R u26 Z1311 26) u28 28),(R (R Z5156 u78 78) u100 100),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6267,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,Z6998,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4741 u72 72) u76 76) u100 100),Z7745,(R u65 Z452 65)⟩,⟨Z1772,(R Z5303 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2635 113),Z6663,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R Z7119 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z4869 u72 72) u102 102),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2009,(R (R Z5608 u100 100) u102 102),Z2009,Z2009⟩,⟨(R u120 Z2897 120),Z6778,(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨Z3795,(R Z7216 u94 94),Z3795,Z3795⟩⟩,⟨⟨Z1081,(R (R Z5019 u76 76) u100 100),Z1081,Z1081⟩,⟨(R u108 Z2175 108),(R Z5871 u112 112),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3105 108),(R Z6887 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩,⟨(R (R Z4082 u76 76) u100 100),Z7329,(R (R Z4082 u76 76) u100 100),(R (R Z4082 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4132 u78 78),(R Z7401 u88 88),(R u65 Z22 65)⟩,⟨Z1121,(R Z5057 u78 78),Z1121,Z1121⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6047 u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3175,Z6910,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z226 65),Z4464,Z7603,(R u65 Z226 65)⟩,⟨Z1470,Z5195,Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R Z6387 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,Z7033,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z524 15),(R Z4768 u72 72),Z7792,(R u15 Z524 15)⟩,⟨Z1834,(R Z5359 u112 112),Z1834,Z1834⟩,⟨(R u49 Z2701 49),Z6725,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3665,Z7144,Z3665,Z3665⟩⟩,⟨⟨Z970,(R (R (R Z4911 u76 76) u78 78) u100 100),Z970,Z970⟩,⟨(R Z2053 u56 56),(R Z5704 u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2965,Z6814,Z2965,Z2965⟩,⟨Z3868,Z7250,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4194,(R Z7499 u88 88),(R u1 Z39 1)⟩,⟨Z1183,(R (R Z5079 u78 78) u102 102),Z1183,Z1183⟩,⟨(R (R Z2347 u77 77) u111 111),Z6119,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R (R Z3226 u94 94) u128 128),(R Z6935 u94 94),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨Z270,(R Z4604 u102 102),(R Z7694 u94 94),Z270⟩,⟨(R u26 Z1518 26),Z5221,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2546 49),(R Z6531 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,Z7052,Z3493,Z3493⟩⟩,⟨⟨Z690,(R Z4791 u72 72),Z7822,Z690⟩,⟨(R Z1922 u102 102),(R Z5399 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2761,Z6744,Z2761,Z2761⟩,⟨Z3697,Z7168,Z3697,Z3697⟩⟩,⟨⟨(R u92 Z1005 92),(R Z4935 u76 76),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2116,(R Z5789 u102 102),Z2116,Z2116⟩,⟨Z3012,Z6842,Z3012,Z3012⟩,⟨(R Z3986 u72 72),Z7272,(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4262,(R Z7530 u88 88),(R u65 Z71 65)⟩,⟨Z1287,(R (R Z5118 u78 78) u102 102),Z1287,Z1287⟩,⟨Z2367,Z6203,Z2367,Z2367⟩,⟨Z3317,(R Z6960 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z366,(R Z4696 u112 112),(R Z7727 u94 94),Z366⟩,⟨Z1733,(R Z5276 u100 100),Z1733,Z1733⟩,⟨Z2593,Z6603,Z2593,Z2593⟩,⟨Z3546,(R Z7089 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1940,(R Z5476 u102 102),Z1940,Z1940⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6762,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3760,Z7200,Z3760,Z3760⟩⟩,⟨⟨Z1059,(R Z4959 u76 76),Z1059,Z1059⟩,⟨Z2155,(R Z5828 u112 112),Z2155,Z2155⟩,⟨(R u127 Z3057 127),Z6868,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4046 u72 72),Z7304,(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨Z164,Z4318,(R Z7553 u88 88),Z164⟩,⟨(R Z1363 u28 28),(R (R (R Z5161 u78 78) u102 102) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2476 u16 16) u44 44),Z6287,(R (R Z2476 u16 16) u44 44),(R (R Z2476 u16 16) u44 44)⟩,⟨Z3372,Z7006,Z3372,Z3372⟩⟩,⟨⟨Z472,(R (R Z4746 u72 72) u76 76),Z7751,Z472⟩,⟨Z1789,(R Z5309 u112 112),Z1789,Z1789⟩,⟨Z2655,Z6695,Z2655,Z2655⟩,⟨Z3632,(R Z7124 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z917,(R (R Z4875 u72 72) u102 102),Z917,Z917⟩,⟨(R (R Z2027 u71 71) u111 111),(R Z5623 u102 102),(R (R Z2027 u71 71) u111 111),(R (R Z2027 u71 71) u111 111)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z6790,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨Z3811,Z7220,Z3811,Z3811⟩⟩,⟨⟨Z1085,(R (R Z5027 u76 76) u102 102),Z1085,Z1085⟩,⟨Z2179,Z5967,Z2179,Z2179⟩,⟨(R u92 Z3112 92),Z6892,(R u92 Z3112 92),(R u92 Z3112 92)⟩,⟨(R Z4092 u76 76),Z7355,(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4156 u78 78) u102 102),(R Z7412 u94 94),(R u65 Z26 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5063 u78 78) u100 100),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2300,Z6067,Z2300,Z2300⟩,⟨Z3196,Z6915,Z3196,Z3196⟩⟩,⟨⟨Z249,Z4512,Z7611,Z249⟩,⟨(R (R (R Z1494 u77 77) u94 94) u95 95),Z5200,(R (R (R Z1494 u77 77) u94 94) u95 95),(R (R (R Z1494 u77 77) u94 94) u95 95)⟩,⟨(R u113 Z2534 113),Z6411,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,Z7037,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z4774 u72 72) u100 100),Z7801,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1871,(R (R Z5378 u100 100) u112 112),Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6730,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,Z7149,Z3672,Z3672⟩⟩,⟨⟨Z976,(R (R Z4916 u76 76) u78 78),Z976,Z976⟩,⟨Z2083,(R (R (R Z5757 u100 100) u102 102) u112 112),Z2083,Z2083⟩,⟨(R u26 Z2978 26),(R Z6829 u94 94),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3879,Z7255,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4216 u100 100),(R (R Z7515 u88 88) u94 94),(R u1 Z43 1)⟩,⟨(R (R Z1204 u32 32) u56 56),(R Z5083 u78 78),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2352,Z6135,Z2352,Z2352⟩,⟨(R u63 Z3235 63),Z6943,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4620 u102 102),(R Z7704 u94 94),(R (R Z294 u72 72) u78 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5243 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6547,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3501,Z7065,Z3501,Z3501⟩⟩,⟨⟨(R Z694 u16 16),(R Z4797 u72 72),Z7832,(R Z694 u16 16)⟩,⟨Z1928,Z5411,Z1928,Z1928⟩,⟨(R Z2776 u56 56),Z6748,(R Z2776 u56 56),(R Z2776 u56 56)⟩,⟨Z3704,(R Z7174 u88 88),Z3704,Z3704⟩⟩,⟨⟨Z1012,(R Z4940 u76 76),Z1012,Z1012⟩,⟨Z2133,(R Z5796 u102 102),Z2133,Z2133⟩,⟨(R Z3016 u90 90),Z6847,(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨(R Z4000 u72 72),Z7277,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4274 u100 100),(R Z7537 u88 88),(R u1 Z92 1)⟩,⟨(R u26 Z1296 26),(R (R Z5123 u78 78) u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2371,Z6223,Z2371,Z2371⟩,⟨Z3321,(R Z6988 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R Z377 u16 16),(R Z4720 u112 112),(R Z7731 u94 94),(R Z377 u16 16)⟩,⟨Z1758,(R Z5283 u102 102),Z1758,Z1758⟩,⟨(R u49 Z2610 49),Z6623,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,(R Z7094 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4859 u72 72) u100 100) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,Z5481,Z1944,Z1944⟩,⟨(R u127 Z2846 127),(R Z6768 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,(R Z7206 u88 88),Z3765,Z3765⟩⟩,⟨⟨Z1072,(R (R Z4982 u76 76) u102 102),Z1072,Z1072⟩,⟨(R u108 Z2165 108),(R Z5839 u112 112),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3068,Z6873,Z3068,Z3068⟩,⟨(R Z4058 u76 76),(R Z7310 u88 88),(R Z4058 u76 76),(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4354 u112 112),(R Z7562 u88 88),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u92 Z1371 92),(R Z5170 u78 78),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u49 Z2509 49),Z6319,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,Z7012,Z3378,Z3378⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4751 u72 72) u78 78),Z7763,(R u26 Z478 26)⟩,⟨(R Z1812 u100 100),(R Z5318 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2669 u56 56),Z6711,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3639,Z7128,Z3639,Z3639⟩⟩,⟨⟨Z943,(R (R Z4885 u72 72) u112 112),Z943,Z943⟩,⟨Z2031,(R Z5643 u112 112),Z2031,Z2031⟩,⟨(R u49 Z2921 49),(R Z6796 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3817,Z7226,Z3817,Z3817⟩⟩,⟨⟨Z1089,(R Z5034 u76 76),Z1089,Z1089⟩,⟨Z2187,Z5995,Z2187,Z2187⟩,⟨(R u63 Z3127 63),Z6897,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4100 u76 76),Z7361,(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33755 ok33755)
