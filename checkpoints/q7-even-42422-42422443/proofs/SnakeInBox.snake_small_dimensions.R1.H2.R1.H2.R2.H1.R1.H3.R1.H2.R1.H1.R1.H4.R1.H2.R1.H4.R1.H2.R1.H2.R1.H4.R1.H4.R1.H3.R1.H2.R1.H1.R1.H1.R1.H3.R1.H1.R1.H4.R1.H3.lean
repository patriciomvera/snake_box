import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s30776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981880387217866798) (lf 8707854105766852788298) (lf 57349)) (node (lf 12685107373) (lf 8264925065921484406828) (lf 12685107373) (lf 12685107373)) (node (lf 1597603) (lf 120952655151124) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 1044942872669356052) (lf 3162371) (lf 3162371))) (node (node (lf 5301985295) (lf 1080971125838446656) (lf 5301985295) (lf 5301985295)) (node (lf 12101532535098123534404) (lf 954858784151748654) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9150666052579048063176) (lf 1044912086343319560) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 8560181053094384680996) (lf 3547567) (lf 3547567))) (node (node (lf 56628003266567) (lf 6862945479326081286160) (lf 56628003266567) (lf 56628003266567)) (node (lf 63228026200147) (lf 116556554731572) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194349) (lf 909834881834975240) (lf 16175194349) (lf 16175194349)) (node (lf 3309929) (lf 111063291478076) (lf 3309929) (lf 3309929))) (node (node (lf 11142112669538808283150) (lf 783718702461075496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133398278219) (lf 954873080487510088) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 8117450174931155845132) (lf 136905775554793) (lf 136905775554793)) (node (lf 1008895936393117712) (lf 8707854092572713254962) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 872488965) (lf 13086933044) (lf 1099008059235991640) (lf 872488965)) (node (lf 565315) (lf 900814488306368556) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 11409285162) (lf 15638241445) (lf 15638241445)) (node (lf 3490065) (lf 1062964968028782612) (lf 3490065) (lf 3490065))) (node (node (lf 1243039680132456466) (lf 1117002669690388552) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1053962173398212802) (lf 7822347324439237607470) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 765702099425329160) (lf 16846250187) (lf 16846250187)) (node (lf 3375437) (lf 8707908128071660404772) (lf 3375437) (lf 3375437))) (node (node (lf 15637749927) (lf 774698309066784784) (lf 15637749927) (lf 15637749927)) (node (lf 48933972369429) (lf 900825483422728246) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 127550328864776) (lf 16443662515) (lf 16443662515)) (node (lf 3342709) (lf 120959567364166) (lf 3342709) (lf 3342709))) (node (node (lf 33538661834789) (lf 1008898681950617640) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510321755) (lf 9150593980134220103758) (lf 6510321755) (lf 6510321755)) (node (lf 16846250171) (lf 1044912086343942156) (lf 16846250171) (lf 16846250171)) (node (lf 864783491727163427) (lf 9002920938456868274236) (lf 864783491727163427) (lf 864783491727163427)))) (node (node (node (lf 4765048839) (lf 123156241842230) (lf 4765048839) (lf 4765048839)) (node (lf 125908377182341) (lf 864785694777147436) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 945863680263340100) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 8707628904894762926116) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 1008922877850550356) (lf 270351) (lf 270351)) (node (lf 1495245658788495372) (lf 116553870131252) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 132507057823917) (lf 882798990016725000) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424597) (lf 8560136018197622521894) (lf 3424597) (lf 3424597))) (node (node (lf 8633913991695749628042) (lf 8265006115321614434320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 900822188377571386) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 7305649320498383061004) (lf 68727329169461) (lf 68727329169461)) (node (lf 3506557) (lf 15838576728) (lf 3506557) (lf 3506557))) (node (node (lf 16711688361) (lf 7600959370658021179432) (lf 16711688361) (lf 16711688361)) (node (lf 778331) (lf 131949717749846) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 1098968476816801812) (lf 1056863) (lf 1056863)) (node (lf 92369916493864) (lf 945863679793578052) (lf 92369916493864) (lf 92369916493864)))) (node (node (node (lf 111062084059275) (lf 102265521143866) (lf 111062084059275) (lf 111062084059275)) (node (lf 127007486189767) (lf 9150539918246993887276) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807456308923179341512744) (lf 115455096979538) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359031) (lf 801730899531415588) (lf 3359031) (lf 3359031))) (node (node (lf 1466531) (lf 1080983770423492698) (lf 1466531) (lf 1466531)) (node (lf 16175079631) (lf 1116998268757737524) (lf 16175079631) (lf 16175079631)) (node (lf 16175194343) (lf 15838576648) (lf 16175194343) (lf 16175194343)) (node (lf 3375457) (lf 7305793452179133595690) (lf 3375457) (lf 3375457))) (node (node (lf 103915460059301) (lf 6862963506918730334248) (lf 103915460059301) (lf 103915460059301)) (node (lf 53332287348821) (lf 1080969471202082880) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 9395961868) (lf 8121147447) (lf 8121147447)) (node (lf 89619861782544) (lf 8117459203021131530290) (lf 89619861782544) (lf 89619861782544))) (node (node (lf 137451571470514) (lf 1080956277062549544) (lf 137451571470514) (lf 137451571470514)) (node (lf 942115) (lf 129749620613128) (lf 942115) (lf 942115)) (node (lf 8658067569) (lf 891810587452260372) (lf 8658067569) (lf 8658067569)) (node (lf 1008900885470511148) (lf 945864779305205830) (lf 1008900885470511148) (lf 1008900885470511148))))) (node (node (node (node (lf 548869) (lf 1116988376039227438) (lf 1044950569250914386) (lf 548869)) (node (lf 516155) (lf 837764092583641132) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 11006631972) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 945864778902454292) (lf 3285391) (lf 3285391))) (node (node (lf 10035172900632860393480) (lf 107215269625920) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 15638012101) (lf 7379562416274619760686) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 93461307097096) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260741) (lf 909817290588504100) (lf 3260741) (lf 3260741))) (node (node (lf 95668787273890) (lf 7822176171160722800656) (lf 95668787273890) (lf 95668787273890)) (node (lf 102157552558725185994768402) (lf 136347495612468) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952553) (lf 945864778902454280) (lf 17248952553) (lf 17248952553)) (node (lf 3375473) (lf 129754989428796) (lf 3375473) (lf 3375473))) (node (node (lf 11745444006) (lf 900812289283096616) (lf 11745444006) (lf 11745444006)) (node (lf 104576584825608357357961242) (lf 109959484981320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 7453376395475658784780) (lf 17249018101) (lf 17249018101)) (node (lf 1116982327450206224) (lf 7305793462074738245692) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 1409392645) (lf 131952334995508) (lf 1409392645) (lf 1409392645)) (node (lf 1614019) (lf 94566321930284) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 13288333382) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 134148203937812) (lf 3277077) (lf 3277077))) (node (node (lf 3959644179) (lf 954876381639639118) (lf 3959644179) (lf 3959644179)) (node (lf 8634058124478159274122) (lf 8855392014166615818286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 891802890870751240) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359055) (lf 97867675353126) (lf 3359055) (lf 3359055))) (node (node (lf 32438747504683) (lf 783705508321542160) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 1080969471201902646) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 1062977062656868360) (lf 16846315699) (lf 16846315699)) (node (lf 3424633) (lf 13556711498) (lf 3424633) (lf 3424633))) (node (node (lf 64324987412517) (lf 837761895439482920) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369947) (lf 116556554747988) (lf 8389369947) (lf 8389369947)) (node (lf 68727732019293) (lf 8707854071681992327180) (lf 68727732019293) (lf 68727732019293)) (node (lf 900812295390167080) (lf 8707854098070271393852) (lf 900812295390167080) (lf 900812295390167080)))) (node (node (node (lf 40134926016521) (lf 136350381572150) (lf 40134926016521) (lf 40134926016521)) (node (lf 1026937276495052932) (lf 8043681230626878980140) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 1062957271447494724) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 108862657576996) (lf 3326251) (lf 3326251))) (node (node (lf 778255) (lf 116561319788628) (lf 778255) (lf 778255)) (node (lf 61028197556295) (lf 900822184887795764) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957302050988) (lf 990885382684229640) (lf 131957302050988) (lf 131957302050988)) (node (lf 3490135) (lf 1044926379995103270) (lf 3490135) (lf 3490135))) (node (node (lf 59926403964965) (lf 900799096083251216) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470319301) (lf 8265042170506912530496) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676543674628493180980) (lf 9002749775282748817420) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3408255) (lf 134155183489116) (lf 3408255) (lf 3408255))) (node (node (lf 1531963) (lf 8265042157312772997160) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695256) (lf 4228022280) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 974959) (lf 11945787412) (lf 974959) (lf 974959)) (node (lf 94568939175980) (lf 990899676335767620) (lf 94568939175980) (lf 94568939175980)))) (node (node (node (lf 3020038157) (lf 927847087293972544) (lf 3020038157) (lf 3020038157)) (node (lf 126457663250626) (lf 1080958476085805100) (lf 126457663250626) (lf 126457663250626)) (node (lf 136905372803303) (lf 127550328922200) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506487) (lf 9002812838871671652388) (lf 3506487) (lf 3506487))) (node (node (lf 88253503491431971867082756) (lf 1080987068958376032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15101141137) (lf 1008916274136809524) (lf 15101141137) (lf 15101141137)) (node (lf 16040943791) (lf 891810587452260360) (lf 16040943791) (lf 16040943791)) (node (lf 3490145) (lf 1062942977796276266) (lf 3490145) (lf 3490145))) (node (node (lf 130304812884139) (lf 774711500656181288) (lf 130304812884139) (lf 130304812884139)) (node (lf 66526963769431) (lf 8855419045659984740416) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130803) (lf 134149814779916) (lf 16712130803) (lf 16712130803)) (node (lf 864780748316999696) (lf 909824987169898546) (lf 864780748316999696) (lf 864780748316999696))) (node (node (lf 35738222026805) (lf 8855419032465845207080) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990885) (lf 882782499154460684) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 1062947375842476052) (lf 8658034785) (lf 8658034785)) (node (lf 1116987276527599660) (lf 1044943972181147718) (lf 1116987276527599660) (lf 1116987276527599660))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214866432052) (lf 9003002015344788996178) (lf 77978150488493595035746308)) (node (lf 1441187619047702560) (lf 954857684640104492) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7315693637) (lf 909817291058266148) (lf 7315693637) (lf 7315693637)) (node (lf 3457287) (lf 1098987168514752532) (lf 3457287) (lf 3457287))) (node (node (lf 1224996691971768328) (lf 109962102227016) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 7181295691) (lf 9150449847353957941294) (lf 7181295691) (lf 7181295691)) (node (lf 7315742763) (lf 107756703088648) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 945846087607533604) (lf 3211591) (lf 3211591))) (node (node (lf 126455515504802) (lf 8855193839290336739344) (lf 126455515504802) (lf 126455515504802)) (node (lf 119860996235458) (lf 119855089664052) (lf 119860996235458) (lf 119860996235458)) (node (lf 7852679219) (lf 1098987168514752520) (lf 7852679219) (lf 7852679219)) (node (lf 3482023) (lf 13154058308) (lf 3482023) (lf 3482023))) (node (node (lf 130853629149350) (lf 981877083783725096) (lf 130853629149350) (lf 130853629149350)) (node (lf 138003542139083) (lf 1008916276016054344) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 7748542315054057996300) (lf 2056315) (lf 2056315)) (node (lf 774711505823563816) (lf 8117450201319434911804) (lf 774711505823563816) (lf 774711505823563816)))) (node (node (node (lf 4630683653) (lf 10939760692) (lf 4630683653) (lf 4630683653)) (node (lf 1613893) (lf 8264979109117012951084) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 14764728412) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1099005860212703252) (lf 3178789) (lf 3178789))) (node (node (lf 6107389979) (lf 1008919579315667022) (lf 6107389979) (lf 6107389979)) (node (lf 7315628107) (lf 95665833820206) (lf 7315628107) (lf 7315628107)) (node (lf 7315742765) (lf 1044925280483049480) (lf 7315742765) (lf 7315742765)) (node (lf 3490127) (lf 111061815083046) (lf 3490127) (lf 3490127))) (node (node (lf 96218878664843) (lf 1008885487811067920) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672078421) (lf 7822284280641524072506) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329415221) (lf 9395404812) (lf 68727329415221) (lf 68727329415221)) (node (lf 3539321) (lf 134153975529546) (lf 3539321) (lf 3539321))) (node (node (lf 64325524299797) (lf 7379562412976084877352) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369941) (lf 9150666041026793046100) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419804) (lf 11006148628) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 92369916182568) (lf 8560181070686570725444) (lf 92369916182568) (lf 92369916182568)))) (node (node (node (lf 9740205152083120300036) (lf 878307492936286266) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 56630687899719) (lf 900814491796176940) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 990900776048754758) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 120957285662756) (lf 3408175) (lf 3408175))) (node (node (lf 6510092321) (lf 131952334995542) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339913230) (lf 102262903357492) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211051) (lf 12616957960) (lf 7584211051) (lf 7584211051)) (node (lf 3293529) (lf 11409227818) (lf 3293529) (lf 3293529))) (node (node (lf 33538124849165) (lf 8265069165716397735952) (lf 33538124849165) (lf 33538124849165)) (node (lf 134154714497220) (lf 954868679890862144) (lf 134154714497220) (lf 134154714497220)) (node (lf 1117027414004498644) (lf 765688908372852748) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 107215269134371) (lf 9002857882564526833714) (lf 107215269134371) (lf 107215269134371))) (node (node (lf 67623924949035) (lf 7822347321140702724136) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450662432) (lf 103360468844552) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105591) (lf 13556596756) (lf 2105591) (lf 2105591)) (node (lf 878307491996762156) (lf 8560280149878373056580) (lf 878307491996762156) (lf 878307491996762156)))) (node (node (node (lf 11611021453) (lf 107215269314624) (lf 11611021453) (lf 11611021453)) (node (lf 40136939708425) (lf 9150593961442522431532) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 1062977062656868447) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440955) (lf 8707709969688055742500) (lf 3440955) (lf 3440955))) (node (node (lf 95119098552453) (lf 123158389555296) (lf 95119098552453) (lf 95119098552453)) (node (lf 123159128375440) (lf 954876376337989684) (lf 123159128375440) (lf 123159128375440)) (node (lf 8855513644349823500462) (lf 990889780730806280) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195235) (lf 115460666966066) (lf 3195235) (lf 3195235))) (node (node (lf 130303739076749) (lf 9150359772062875484200) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865737) (lf 1080969472007602240) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440295513) (lf 9002812825677532119052) (lf 66528440295513) (lf 66528440295513)) (node (lf 927831143100301328) (lf 945853784188928050) (lf 927831143100301328) (lf 927831143100301328))) (node (node (lf 68723570860085) (lf 1008898683830009896) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 90166329114644) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 945859281344233492) (lf 8657838145) (lf 8657838145)) (node (lf 95668450803758) (lf 8707854103567829532742) (lf 95668450803758) (lf 95668450803758))))) (node (node (node (node (lf 1335435) (lf 113262784528436) (lf 1044956066809086040) (lf 1335435)) (node (lf 1441222253865320480) (lf 1080958476085526572) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6778560549) (lf 1044925280483532836) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 1098989367538040852) (lf 3326217) (lf 3326217))) (node (node (lf 5570256915) (lf 1008916278633300040) (lf 5570256915) (lf 5570256915)) (node (lf 99740291233317385788735498) (lf 900815588757667886) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 127550328307720) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 1062939679261392932) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241161) (lf 774698304234946576) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 1117024657037197364) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 115454627168264) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3178869) (lf 134153572876356) (lf 3178869) (lf 3178869))) (node (node (lf 92487031319405306755432466) (lf 92367298658344) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 137453719216330) (lf 954876379022393422) (lf 137453719216330) (lf 137453719216330)) (node (lf 8255135803) (lf 9002920912068589207564) (lf 8255135803) (lf 8255135803)) (node (lf 107213658423336) (lf 8560181066288524214332) (lf 107213658423336) (lf 107213658423336)))) (node (node (node (lf 13221798021) (lf 109962102112310) (lf 13221798021) (lf 13221798021)) (node (lf 97926681115941660810297348) (lf 7822284272944942678060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 891810589130145842) (lf 7449927751) (lf 7449927751)) (node (lf 3326245) (lf 9002758795676143108132) (lf 3326245) (lf 3326245))) (node (node (lf 1802428) (lf 113262784905294) (lf 1802428) (lf 1802428)) (node (lf 6241689613) (lf 1008901982364893230) (lf 6241689613) (lf 6241689613)) (node (lf 8389501029) (lf 846767993437601800) (lf 8389501029) (lf 8389501029)) (node (lf 3227987) (lf 127554489745446) (lf 3227987) (lf 3227987))) (node (node (lf 6862972516324592599178) (lf 954842291477331984) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327403610133) (lf 8855301948771138011194) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867061) (lf 6272631652368769122316) (lf 68727597867061) (lf 68727597867061)) (node (lf 3391869) (lf 129756465823826) (lf 3391869) (lf 3391869))) (node (node (lf 11363716799950764670996) (lf 8265006128515753967656) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14832853205) (lf 119855089664086) (lf 14832853205) (lf 14832853205)) (node (lf 114852565098911132447113276) (lf 909817289648668692) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (node (lf 1008898681950724136) (lf 909834882774548548) (lf 1008898681950724136) (lf 1008898681950724136)))) (node (node (node (lf 5033517067) (lf 981886984287633466) (lf 5033517067) (lf 5033517067)) (node (lf 98530627489893313900199942) (lf 954857684774584364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129453998121) (lf 111057050468426) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 7231925407792333471780) (lf 3162419) (lf 3162419))) (node (node (lf 417827) (lf 13087244374) (lf 417827) (lf 417827)) (node (lf 130855776895174) (lf 105558888153140) (lf 130855776895174) (lf 130855776895174)) (node (lf 7449960527) (lf 14093533192) (lf 7449960527) (lf 7449960527)) (node (lf 3490139) (lf 134151828045866) (lf 3490139) (lf 3490139))) (node (node (lf 11068316684945203691532) (lf 8265123208911926280208) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 65426915254343) (lf 9150539929242110165056) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615636) (lf 107761535320076) (lf 134706416615636) (lf 134706416615636)) (node (lf 878296495001272336) (lf 9002893911361545863218) (lf 878296495001272336) (lf 878296495001272336))) (node (node (lf 103916399648939) (lf 8855392010868080934952) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 115455096930312) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 15570108436) (lf 2023663) (lf 2023663)) (node (lf 954857689941966892) (lf 9003056050843736145988) (lf 954857689941966892) (lf 954857689941966892)))) (node (node (node (lf 1140973575) (lf 1008911876090257472) (lf 1140973575) (lf 1140973575)) (node (lf 57730333745221) (lf 1116987273910353964) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803273) (lf 882782497342062600) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440961) (lf 8707745998485074772004) (lf 3440961) (lf 3440961))) (node (node (lf 1026913085091496068) (lf 6346436645261274316816) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728595) (lf 981901273039798324) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 882808885621522440) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342691) (lf 129754318340146) (lf 3342691) (lf 3342691))) (node (node (lf 1062944631225090188) (lf 7379481348182792060968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12691900407449987498068) (lf 8043735289215570313288) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955258445950943320) (lf 7305793435686459179020) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 89619862044688) (lf 990889780731117618) (lf 89619862044688) (lf 89619862044688))) (node (node (lf 68723839311917) (lf 783720896652492844) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 108858027065364) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 891820483057057812) (lf 17248952545) (lf 17248952545)) (node (lf 900815593925050414) (lf 8707809069770579001418) (lf 900815593925050414) (lf 900815593925050414)))))) (node (node (node (node (node (lf 90117) (lf 1008901984982138926) (lf 8707908148962381332554) (lf 90117)) (node (lf 12953559213) (lf 9150368781461153497132) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 127550328922132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 1062957271447273492) (lf 3187075) (lf 3187075))) (node (node (lf 1187857) (lf 1116998271643877440) (lf 1187857) (lf 1187857)) (node (lf 12101532535098123517960) (lf 1008901980485500974) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9150666052579048063144) (lf 1062926485121237000) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178821) (lf 8707755005684329529380) (lf 3178821) (lf 3178821))) (node (node (lf 88859811084653856798556166) (lf 7084306408210998558736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026216531) (lf 119852807929908) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194345) (lf 107758045659144) (lf 16175194345) (lf 16175194345)) (node (lf 3342697) (lf 115461338054716) (lf 3342697) (lf 3342697))) (node (node (lf 11142328850567594852366) (lf 92362601037864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398212635) (lf 981894675970048072) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130805) (lf 8560172032700990390284) (lf 16712130805) (lf 16712130805)) (node (lf 1008913528579162128) (lf 9003001997752602951730) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 1409359877) (lf 119859854393396) (lf 9003056064037875679324) (lf 1409359877)) (node (lf 581699) (lf 954857684640120876) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 891806191083634730) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 1098993765584617492) (lf 3522833) (lf 3522833))) (node (node (lf 10182981059645083369476) (lf 1117002671837872200) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 981897982089117834) (lf 8265069182209072152622) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 11006148616) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 9003056033251550101540) (lf 3391821) (lf 3391821))) (node (node (lf 15637749925) (lf 7084333429808762830864) (lf 15637749925) (lf 15637749925)) (node (lf 51132995625029) (lf 954868679756480566) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 129749620555784) (lf 16577880275) (lf 16577880275)) (node (lf 3252619) (lf 127556637229126) (lf 3252619) (lf 3252619))) (node (node (lf 33538661834773) (lf 1116985074618122280) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057755) (lf 981901273039814740) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 1062926485121859596) (lf 16846119099) (lf 16846119099)) (node (lf 864783498371137576) (lf 1044938474623008828) (lf 864783498371137576) (lf 864783498371137576)))) (node (node (node (lf 9666409167489381498887) (lf 123158389325878) (lf 9666409167489381498887) (lf 9666409167489381498887)) (node (lf 1026937276696404162) (lf 7600959372857044434988) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 107758515585092) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 97867541135396) (lf 3195179) (lf 3195179))) (node (node (lf 516129) (lf 1080980471888609364) (lf 516129) (lf 516129)) (node (lf 1495254456089526284) (lf 5771804724) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 131957302051044) (lf 891806189405683720) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359063) (lf 9002857875967457067046) (lf 3359063) (lf 3359063))) (node (node (lf 1417261) (lf 8855301925681393827856) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 7822320312737077985344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187077582389332) (lf 738667310608580620) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3539325) (lf 16375513176) (lf 3539325) (lf 3539325))) (node (node (lf 2040001) (lf 7822320299542938452008) (lf 2040001) (lf 2040001)) (node (lf 778327) (lf 1080987064193646688) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 11140382740) (lf 1007735) (lf 1007735)) (node (lf 783720904101576748) (lf 8117513256112264724548) (lf 783720904101576748) (lf 783720904101576748)))) (node (node (node (lf 1155085) (lf 900825489529700416) (lf 1155085) (lf 1155085)) (node (lf 1035941177416278210) (lf 954857687324721196) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 108807751456828358694338600) (lf 1044950569250971730) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408183) (lf 8117369123332002562084) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 1117012567442522202) (lf 1351717) (lf 1351717)) (node (lf 15101190289) (lf 105561438289972) (lf 15101190289) (lf 15101190289)) (node (lf 16175194319) (lf 16375513096) (lf 16175194319) (lf 16175194319)) (node (lf 3408225) (lf 8560172049193664806954) (lf 3408225) (lf 3408225))) (node (node (lf 95119232770189) (lf 7084324435803647606824) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603593) (lf 1116998268757917760) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986896951) (lf 120955675049996) (lf 7986896951) (lf 7986896951)) (node (lf 107212047826960) (lf 8560181060790966075442) (lf 107212047826960) (lf 107212047826960))) (node (node (lf 137451571470506) (lf 1116985074618384424) (lf 137451571470506) (lf 137451571470506)) (node (lf 106994141370981130044981282) (lf 738667311078342668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 945853783786012692) (lf 8658067553) (lf 8658067553)) (node (lf 1008900880973979692) (lf 8560235114981610897478) (lf 1008900880973979692) (lf 1008900880973979692))))) (node (node (node (node (lf 155655) (lf 95668451377198) (lf 1062964968028831826) (lf 155655)) (node (lf 516151) (lf 864785690750517292) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 846766896274964516) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 108857557303316) (lf 3293443) (lf 3293443))) (node (node (lf 1224988445433233416) (lf 927851487487967304) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 127556839325892) (lf 7822284274044454305838) (lf 127556839325892) (lf 127556839325892)) (node (lf 9150666052578913616040) (lf 163848) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293509) (lf 8117477209723059650596) (lf 3293509) (lf 3293509))) (node (node (lf 1035923583082487970) (lf 756683908007133200) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 102158438002440724053245970) (lf 8322203700) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 108857557303304) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3408241) (lf 134153036005436) (lf 3408241) (lf 3408241))) (node (node (lf 130853629149350) (lf 927833887449972776) (lf 130853629149350) (lf 130853629149350)) (node (lf 104576584825608357357895706) (lf 8265123239698251857992) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114409) (lf 7748524300655548481548) (lf 16712114409) (lf 16712114409)) (node (lf 1116999919636250640) (lf 7453367414664683094076) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 2483134469) (lf 131954482479156) (lf 2483134469) (lf 2483134469)) (node (lf 1630403) (lf 7084387488397454164012) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 13556768842) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 1044956066809085972) (lf 3293461) (lf 3293461))) (node (node (lf 6107127827) (lf 954876383787122766) (lf 6107127827) (lf 6107127827)) (node (lf 6241738821) (lf 9150539919346505515054) (lf 6241738821) (lf 6241738821)) (node (lf 7584194667) (lf 909817289648668680) (lf 7584194667) (lf 7584194667)) (node (lf 3408207) (lf 103365233573926) (lf 3408207) (lf 3408207))) (node (node (lf 90068884478223274941366282) (lf 864770297587728400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 954873077803057206) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 1099005860212703240) (lf 16309182643) (lf 16309182643)) (node (lf 3449251) (lf 120959835799626) (lf 3449251) (lf 3449251))) (node (node (lf 64324987412501) (lf 8264979106917989695528) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321749) (lf 8855446078252865290324) (lf 6510321749) (lf 6510321749)) (node (lf 68727329366109) (lf 8707908114877520871436) (lf 68727329366109) (lf 68727329366109)) (node (lf 900827139132686376) (lf 9003002003250161090620) (lf 900827139132686376) (lf 900827139132686376)))) (node (node (node (lf 79791760605864921497911300) (lf 136352529055798) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1630279) (lf 8265042159511796252716) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 909835982755938374) (lf 16577781927) (lf 16577781927)) (node (lf 3391789) (lf 111061680865316) (lf 3391789) (lf 3391789))) (node (node (lf 10551960982613844508686) (lf 119859854393430) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12322920488879339946054) (lf 954865381221548084) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 130307833233580) (lf 1044928579017981960) (lf 130307833233580) (lf 130307833233580)) (node (lf 3178841) (lf 103365502009386) (lf 3178841) (lf 3178841))) (node (node (lf 33538124898317) (lf 8265042144118633463824) (lf 33538124898317) (lf 33538124898317)) (node (lf 134705007206597) (lf 9150485886046581620800) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187076642734132) (lf 91268860657676) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3473791) (lf 129757942218856) (lf 3473791) (lf 3473791))) (node (node (lf 33539064487979) (lf 8855337967672552390696) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600517664) (lf 6375505928) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 909407) (lf 12616957972) (lf 909407) (lf 909407)) (node (lf 107213926875180) (lf 1044942872669519940) (lf 107213926875180) (lf 107213926875180)))) (node (node (node (lf 9731940491) (lf 927848738507571264) (lf 9731940491) (lf 9731940491)) (node (lf 1646665) (lf 1116987273641639980) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 129749620613208) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 7305757420083579682852) (lf 3522871) (lf 3522871))) (node (node (lf 88255274378863047984037892) (lf 1117015863829921888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16174882961) (lf 1080973869248479284) (lf 16174882961) (lf 16174882961)) (node (lf 16040911055) (lf 909824986230177800) (lf 16040911055) (lf 16040911055)) (node (lf 3514795) (lf 103366038880306) (lf 3514795) (lf 3514795))) (node (node (lf 130303739125901) (lf 8043555127638289121320) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882121) (lf 981890280205271104) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 7305712370893166362636) (lf 16712130791) (lf 16712130791)) (node (lf 878307490117713936) (lf 8117477217419641045042) (lf 878307490117713936) (lf 878307490117713936))) (node (node (lf 35738222026797) (lf 981877086065737768) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876163) (lf 909804096918732812) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 1098976173398310932) (lf 8658034753) (lf 8658034753)) (node (lf 94568939749420) (lf 1062958370959065158) (lf 94568939749420) (lf 94568939749420))))) (node (node (node (node (lf 1138821) (lf 105564055535668) (lf 8707908153360427843666) (lf 1138821)) (node (lf 1441222253865320508) (lf 94563771777068) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7315693605) (lf 945846088077295652) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 945866977925742612) (lf 3178761) (lf 3178761))) (node (node (lf 1187980) (lf 109964249710664) (lf 1187980) (lf 1187980)) (node (lf 5302214667) (lf 864786794288775214) (lf 5302214667) (lf 5302214667)) (node (lf 7181262891) (lf 108856348934152) (lf 7181262891) (lf 7181262891)) (node (lf 3227975) (lf 8560235096289913225252) (lf 3227975) (lf 3227975))) (node (node (lf 1384489) (lf 9150341744470226436112) (lf 1384489) (lf 1384489)) (node (lf 133055135768770) (lf 1080987063388209204) (lf 133055135768770) (lf 133055135768770)) (node (lf 7986896979) (lf 1044946171204288520) (lf 7986896979) (lf 7986896979)) (node (lf 3506545) (lf 120959433146436) (lf 3506545) (lf 3506545))) (node (node (lf 1466419) (lf 1008898681950601256) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 1080973870054113352) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615723) (lf 909804096448970764) (lf 8389615723) (lf 8389615723)) (node (lf 92362466721827) (lf 8560172059089269456956) (lf 92362466721827) (lf 92362466721827)))) (node (node (node (lf 4630814725) (lf 13087244340) (lf 4630814725) (lf 4630814725)) (node (lf 5704851525) (lf 837764097012875308) (lf 5704851525) (lf 5704851525)) (node (lf 7449944167) (lf 15570108511) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 1099008059235991572) (lf 3195173) (lf 3195173))) (node (node (lf 14832607373) (lf 1080977171206242382) (lf 14832607373) (lf 14832607373)) (node (lf 6241738765) (lf 981880384600621102) (lf 6241738765) (lf 6241738765)) (node (lf 8389533805) (lf 1062939679260966920) (lf 8389533805) (lf 8389533805)) (node (lf 3539279) (lf 115459861659686) (lf 3539279) (lf 3539279))) (node (node (lf 129204361732267) (lf 1080943082922737680) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133264076821) (lf 864793388808405050) (lf 51133264076821) (lf 51133264076821)) (node (lf 64329148440629) (lf 76971719688204) (lf 64329148440629) (lf 64329148440629)) (node (lf 3187075) (lf 14093582418) (lf 3187075) (lf 3187075))) (node (node (lf 64324987297813) (lf 7822284270745919422504) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492374438441861204) (lf 1080980467123880020) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419772) (lf 801730896981164052) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 981877088682983464) (lf 8707755023276515573828) (lf 981877088682983464) (lf 981877088682983464)))) (node (node (node (lf 1138699) (lf 900827140340645946) (lf 1138699) (lf 1138699)) (node (lf 47833655336967) (lf 927836087010312236) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500754985) (lf 1044943972181205062) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457327) (lf 127554355527716) (lf 3457327) (lf 3457327))) (node (node (lf 303139) (lf 131954482479190) (lf 303139) (lf 303139)) (node (lf 13893198023) (lf 900825483422728244) (lf 13893198023) (lf 13893198023)) (node (lf 7584211047) (lf 13153894408) (lf 7584211047) (lf 7584211047)) (node (lf 3342681) (lf 120957688315946) (lf 3342681) (lf 3342681))) (node (node (lf 59927477723173) (lf 8855391997673941401616) (lf 59927477723173) (lf 59927477723173)) (node (lf 1098999269653364932) (lf 8043735284817523802176) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136355885498596) (lf 8707628891700623392780) (lf 136355885498596) (lf 136355885498596)) (node (lf 109964249595939) (lf 7305793456577180106802) (lf 109964249595939) (lf 109964249595939))) (node (node (lf 94905178124558541550665770) (lf 954855485751328808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248821469) (lf 107758515421192) (lf 17248821469) (lf 17248821469)) (node (lf 2105583) (lf 14093533204) (lf 2105583) (lf 2105583)) (node (lf 900814494413422636) (lf 8707854102468317904964) (lf 900814494413422636) (lf 900814494413422636)))) (node (node (node (lf 11610988677) (lf 981890282822516800) (lf 11610988677) (lf 11610988677)) (node (lf 57730333745223) (lf 1008900882853265452) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388457) (lf 76967156219912) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 9002857874867945439268) (lf 3350935) (lf 3350935))) (node (node (lf 774711505958748292) (lf 131952335093872) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131955221397648) (lf 113255469662260) (lf 131955221397648) (lf 131955221397648)) (node (lf 1974385) (lf 1044932977064558600) (lf 1974385) (lf 1974385)) (node (lf 3228003) (lf 11946098738) (lf 3228003) (lf 3228003))) (node (node (lf 130304812884109) (lf 774711503206318120) (lf 130304812884109) (lf 130304812884109)) (node (lf 66526963769417) (lf 7822347338732888768584) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926621122649) (lf 7305757406889440149516) (lf 70926621122649) (lf 70926621122649)) (node (lf 927848735286345744) (lf 8117513246216660074546) (lf 927848735286345744) (lf 927848735286345744))) (node (node (lf 68723570860077) (lf 9150666016837537234984) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 93464864047124) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 103359999082516) (lf 17249018097) (lf 17249018097)) (node (lf 837765199141748782) (lf 8707908146763358076998) (lf 837765199141748782) (lf 837765199141748782))))) (node (node (node (node (lf 1597579) (lf 116559171977268) (lf 1098999263142838360) (lf 1597579)) (node (lf 17248559293) (lf 1116987273641361452) (lf 17248559293) (lf 17248559293)) (node (lf 15906709733) (lf 1062939679261450276) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 115454627168276) (lf 3375377) (lf 3375377))) (node (node (lf 5570453523) (lf 1008916274136809539) (lf 5570453523) (lf 5570453523)) (node (lf 129207314800843) (lf 8265042160611307880494) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 129749619998728) (lf 15906726059) (lf 15906726059)) (node (lf 3424585) (lf 1098968476817227812) (lf 3424585) (lf 3424585))) (node (node (lf 57727112224777) (lf 7379472327789397770256) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133264076883) (lf 131949717749812) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577896691) (lf 1044950569250865160) (lf 16577896691) (lf 16577896691)) (node (lf 3195253) (lf 111063962566726) (lf 3195253) (lf 3195253))) (node (node (lf 12483715234) (lf 864783491727278120) (lf 12483715234) (lf 12483715234)) (node (lf 137453652033738) (lf 981897974504931406) (lf 137453652033738) (lf 137453652033738)) (node (lf 16846315739) (lf 8560235083095773691916) (lf 16846315739) (lf 16846315739)) (node (lf 92369915920424) (lf 7748542341442337062972) (lf 92369915920424) (lf 92369915920424)))) (node (node (node (lf 107763146522757) (lf 109964249595958) (lf 107763146522757) (lf 107763146522757)) (node (lf 125908377215173) (lf 8265006130714777223212) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 1044938474623066172) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 93469494558756) (lf 3162407) (lf 3162407))) (node (node (lf 14765490316) (lf 116561319477332) (lf 14765490316) (lf 14765490316)) (node (lf 7315431437) (lf 1080959576402952238) (lf 7315431437) (lf 7315431437)) (node (lf 8389500973) (lf 1098969576328445960) (lf 8389500973) (lf 8389500973)) (node (lf 3277139) (lf 129753513033766) (lf 3277139) (lf 3277139))) (node (node (lf 8633913991695816810658) (lf 7822257235954015617040) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045637) (lf 864793391358541882) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305913909) (lf 90169349013516) (lf 66528305913909) (lf 66528305913909)) (node (lf 3416479) (lf 134154512400466) (lf 3416479) (lf 3416479))) (node (node (lf 1396180759832092722) (lf 8855301938875533361192) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 15101305045) (lf 1080987063388209238) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792886373586534460) (lf 90165859352596) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (node (lf 1008913530189774888) (lf 8117477227315245695044) (lf 1008913530189774888) (lf 1008913530189774888)))) (node (node (node (lf 11476770955) (lf 1008908582051905594) (lf 11476770955) (lf 11476770955)) (node (lf 98531217785703672605851654) (lf 8043735273822407524396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 990902975072010314) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309875) (lf 7305712384087305895972) (lf 3309875) (lf 3309875))) (node (node (lf 1351843) (lf 1008926174237950042) (lf 1351843) (lf 1351843)) (node (lf 15101190345) (lf 981890277923356724) (lf 15101190345) (lf 15101190345)) (node (lf 7449927727) (lf 720904) (lf 7449927727) (lf 7449927727)) (node (lf 3178845) (lf 801734198066298922) (lf 3178845) (lf 3178845))) (node (node (lf 11068532857727317475340) (lf 6420241649148895789096) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104422856315822162) (lf 954868682440998976) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136355885383892) (lf 108861046964236) (lf 136355885383892) (lf 136355885383892)) (node (lf 783715955024183312) (lf 7453376416366379712562) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 138001394393267) (lf 9150539916047970631720) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 6376062984) (lf 876647) (lf 876647)) (node (lf 140754267586798) (lf 15838576660) (lf 140754267586798) (lf 140754267586798)) (node (lf 954870334929666092) (lf 9003074065242245660740) (lf 954870334929666092) (lf 954870334929666092)))) (node (node (node (lf 3154255887) (lf 1008913531800387648) (lf 3154255887) (lf 3154255887)) (node (lf 48933166948361) (lf 954858784151732270) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803241) (lf 891789696731021320) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473729) (lf 9002893903664964468772) (lf 3473729) (lf 3473729))) (node (node (lf 1026915284114751620) (lf 6420223621556246741008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033618231379) (lf 1008922871206674484) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723052) (lf 103359999082504) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178857) (lf 134152364916786) (lf 3178857) (lf 3178857))) (node (node (lf 1062952877763674252) (lf 7822203205952626606120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12691900403601495457864) (lf 8265096218100487585864) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 13872528070710259515496) (lf 7453367388276404027404) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 107212048089104) (lf 1044932977064869938) (lf 107212048089104) (lf 107212048089104))) (node (node (lf 68723570810925) (lf 7084333445201925619756) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925283) (lf 111057050353684) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 945863679390810132) (lf 17248952513) (lf 17248952513)) (node (lf 927837191689322542) (lf 9002956974950468698186) (lf 927837191689322542) (lf 927837191689322542)))))) (node (node (node (node (node (lf 155653) (lf 1008913530592428078) (lf 9003074068540780544074) (lf 155653)) (node (lf 105565801365676) (lf 783720901484331052) (lf 105565801365676) (lf 105565801365676)) (node (lf 1876069) (lf 129749620613140) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 1098986069003108372) (lf 3195139) (lf 3195139))) (node (node (lf 18143082815497) (lf 1116999922857476160) (lf 18143082815497) (lf 18143082815497)) (node (lf 13490512069) (lf 7822257252446690033710) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 1098955282677071880) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195205) (lf 9002902910864219226148) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120682653817520134) (lf 7379454313390888255504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63227757748243) (lf 123151745466420) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175177961) (lf 1062957271447273480) (lf 16175177961) (lf 16175177961)) (node (lf 3244397) (lf 12617187388) (lf 3244397) (lf 3244397))) (node (node (lf 11142328850567594819598) (lf 837761893560385576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357961290) (lf 1008916274136924232) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130793) (lf 8707745985290935238668) (lf 16712130793) (lf 16712130793)) (node (lf 1080953530431176720) (lf 9003056040948131495986) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 2483101701) (lf 123156241842228) (lf 9003074078436385194076) (lf 2483101701)) (node (lf 614467) (lf 1008900880973873196) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 12617244732) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 127550328864788) (lf 3178773) (lf 3178773))) (node (node (lf 10182981059645083369476) (lf 109962102538312) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1053955576127045770) (lf 954858784286212142) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 801730896981164040) (lf 15772246187) (lf 15772246187)) (node (lf 3457357) (lf 9003074047650059616292) (lf 3457357) (lf 3457357))) (node (node (lf 127554691580068) (lf 7822203192758487072784) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327672045651) (lf 105558888153142) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 134148203937800) (lf 16577880243) (lf 16577880243)) (node (lf 3375481) (lf 129755660517446) (lf 3375481) (lf 3375481))) (node (node (lf 64325524299827) (lf 7084387486198430908456) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241869909) (lf 1008922871206690900) (lf 6241869909) (lf 6241869909)) (node (lf 1130536563082215610) (lf 1098955282677694476) (lf 1130536563082215610) (lf 1130536563082215610)) (node (lf 864783491928686632) (lf 1098981670956761148) (lf 864783491928686632) (lf 864783491928686632)))) (node (node (node (lf 22541129293829) (lf 131952334995510) (lf 22541129293829) (lf 22541129293829)) (node (lf 954873085387358340) (lf 7822320301741961707564) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911047) (lf 990899676537126980) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 103365099356196) (lf 3244331) (lf 3244331))) (node (node (lf 221199) (lf 1117009268907638868) (lf 221199) (lf 221199)) (node (lf 1495254456089477132) (lf 136347495350324) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1080994218402152620) (lf 909820588183601160) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3408215) (lf 891803991590617126) (lf 3408215) (lf 3408215))) (node (node (lf 33538124898341) (lf 864770301614358544) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510330785989) (lf 900825484362317888) (lf 121510330785989) (lf 121510330785989)) (node (lf 112434676557187077582389300) (lf 8560027917512914272268) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3359103) (lf 127558113624156) (lf 3359103) (lf 3359103))) (node (node (lf 2039977) (lf 900812290222784552) (lf 2039977) (lf 2039977)) (node (lf 778319) (lf 1117024657305698416) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 11408850964) (lf 1007727) (lf 1007727)) (node (lf 94568939159596) (lf 8707809066472044118084) (lf 94568939159596) (lf 94568939159596)))) (node (node (node (lf 1140957195) (lf 900825483422752832) (lf 1140957195) (lf 1140957195)) (node (lf 113263121064130) (lf 981879282807259180) (lf 113263121064130) (lf 113263121064130)) (node (lf 108807751488355205487591464) (lf 1062964968028889170) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 8560090981101837107236) (lf 3424567) (lf 3424567))) (node (node (lf 29140078370853) (lf 119859854671962) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174932113) (lf 954873077803057204) (lf 16174932113) (lf 16174932113)) (node (lf 16175194287) (lf 846774590507466760) (lf 16175194287) (lf 16175194287)) (node (lf 3440993) (lf 8560181056392919564330) (lf 3440993) (lf 3440993))) (node (node (lf 130303739125925) (lf 7379472340983537303592) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426882133) (lf 105561438470208) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 127552744914956) (lf 7986798679) (lf 7986798679)) (node (lf 837759150552727568) (lf 9002902918560800620594) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 137451504287914) (lf 92367298936872) (lf 137451504287914) (lf 137451504287914)) (node (lf 1892581) (lf 765688908842614796) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 97862440861716) (lf 8658067521) (lf 8658067521)) (node (lf 1080958479508570156) (lf 9002956972751445442630) (lf 1080958479508570156) (lf 1080958479508570156))))) (node (node (node (node (lf 155659) (lf 13086670900) (lf 1098993765584666706) (lf 155659)) (node (lf 516143) (lf 900814488306352172) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 882795693293994020) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 1044943972181000212) (lf 3326211) (lf 3326211))) (node (node (lf 1224996691971784716) (lf 954873083104755784) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1663051) (lf 864786791738638382) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 97859890479112) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 8707773020082839044132) (lf 3342661) (lf 3342661))) (node (node (lf 1035923583082487970) (lf 8043537100045640073232) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 102158438020455122562727954) (lf 1008926169741606964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 1044943972181000200) (lf 1990771) (lf 1990771)) (node (lf 3441009) (lf 108864805060676) (lf 3441009) (lf 3441009))) (node (node (lf 15973343402) (lf 954855485616848936) (lf 15973343402) (lf 15973343402)) (node (lf 121510733439179) (lf 9150566955237920948296) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018089) (lf 8560181039900245147660) (lf 17249018089) (lf 17249018089)) (node (lf 89619862355984) (lf 7748515319844572790844) (lf 89619862355984) (lf 89619862355984)))) (node (node (node (lf 4630618117) (lf 136347495333923) (lf 4630618117) (lf 4630618117)) (node (lf 1663171) (lf 7822257251347178405932) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 14093639762) (lf 15369543845) (lf 15369543845)) (node (lf 3326229) (lf 1062970465587003412) (lf 3326229) (lf 3326229))) (node (node (lf 3959644171) (lf 113262784593998) (lf 3959644171) (lf 3959644171)) (node (lf 7315480645) (lf 954858786836348974) (lf 7315480645) (lf 7315480645)) (node (lf 8389501035) (lf 945846087204503560) (lf 8389501035) (lf 8389501035)) (node (lf 3440975) (lf 107763280150566) (lf 3440975) (lf 3440975))) (node (node (lf 90068884532266470469812234) (lf 900799095143563280) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 1008916274136809526) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 1099008059235991560) (lf 2007157) (lf 2007157)) (node (lf 3473785) (lf 127556905664586) (lf 3473785) (lf 3473785))) (node (node (lf 33538661720085) (lf 8855274917277769089064) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057749) (lf 9150593983432754987092) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366077) (lf 9003056020057410568204) (lf 68727329366077) (lf 68727329366077)) (node (lf 927833893154439208) (lf 7453376426261984362564) (lf 927833893154439208) (lf 927833893154439208)))) (node (node (node (lf 9740205152082650513412) (lf 13087244342) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 47834058006599) (lf 8855337969871575646252) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 945864779774967878) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 115459727441956) (lf 3457325) (lf 3457325))) (node (node (lf 4362346513) (lf 123156241842262) (lf 4362346513) (lf 4362346513)) (node (lf 12322848423038629232654) (lf 1080966172666970164) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 131957302001836) (lf 1062942977795899400) (lf 131957302001836) (lf 131957302001836)) (node (lf 3211609) (lf 107763548586026) (lf 3211609) (lf 3211609))) (node (node (lf 59927477723179) (lf 9150485859658302554128) (lf 59927477723179) (lf 59927477723179)) (node (lf 120960574963908) (lf 900825486912454720) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905641320661) (lf 93467883945996) (lf 136905641320661) (lf 136905641320661)) (node (lf 3506559) (lf 134155988795496) (lf 3506559) (lf 3506559))) (node (node (lf 67624059232307) (lf 9150485872852442087464) (lf 67624059232307) (lf 67624059232307)) (node (lf 106390194929471084095537184) (lf 90166329114632) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 13153894420) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (node (lf 837764099630121004) (lf 1062957271447437380) (lf 837764099630121004) (lf 837764099630121004)))) (node (node (node (lf 11610988683) (lf 954868685058244672) (lf 11610988683) (lf 11610988683)) (node (lf 48933166964805) (lf 94566322192428) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 1044956066809110620) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 846766895805202468) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414891845003001860) (lf 1117015865977405536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16175079569) (lf 1117002666804314164) (lf 16175079569) (lf 16175079569)) (node (lf 16040911023) (lf 945853783786012680) (lf 16040911023) (lf 16040911023)) (node (lf 3539297) (lf 107764085456946) (lf 3539297) (lf 3539297))) (node (node (lf 103915460010125) (lf 8264916056523206393896) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287332425) (lf 9150593972437638709312) (lf 53332287332425) (lf 53332287332425)) (node (lf 136356019716326) (lf 7748434228663000907788) (lf 136356019716326) (lf 136356019716326)) (node (lf 900809545336029200) (lf 8560199075189475590194) (lf 900809545336029200) (lf 900809545336029200))) (node (node (lf 68723839311931) (lf 8855446054063609479208) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 945832893937762316) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 882808885621522452) (lf 8657969249) (lf 8657969249)) (node (lf 107213927448620) (lf 1098987168514900038) (lf 107213927448620) (lf 107213927448620))))) (node (node (node (node (lf 1335429) (lf 107215269134388) (lf 9003056058540317540434) (lf 1335429)) (node (lf 11806492703664705601568) (lf 981879282806980652) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 90166329540644) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 111056580591636) (lf 3211529) (lf 3211529))) (node (node (lf 3422724115) (lf 981894683016511560) (lf 3422724115) (lf 3422724115)) (node (lf 7181393995) (lf 7600959373956556062766) (lf 7181393995) (lf 7181393995)) (node (lf 16040960235) (lf 111055640625160) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 8707809048879858073636) (lf 3260743) (lf 3260743))) (node (node (lf 22542605918217) (lf 756683910557270032) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970819895490) (lf 1117015860944044084) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 8255332435) (lf 1062960569982205960) (lf 8255332435) (lf 8255332435)) (node (lf 3539313) (lf 127556503011396) (lf 3539313) (lf 3539313))) (node (node (lf 32439284441139) (lf 1080956277062271016) (lf 32439284441139) (lf 32439284441139)) (node (lf 120960977617098) (lf 1117002667073142856) (lf 120960977617098) (lf 120960977617098)) (node (lf 8389615707) (lf 8117477196528920117260) (lf 8389615707) (lf 8389615707)) (node (lf 92369915904040) (lf 9002893916859104002108) (lf 92369915904040) (lf 92369915904040)))) (node (node (node (lf 11074117765) (lf 107214866432054) (lf 11074117765) (lf 11074117765)) (node (lf 6778593349) (lf 7379562415175108132908) (lf 6778593349) (lf 6778593349)) (node (lf 7047274567) (lf 15838576735) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 91270471270436) (lf 3260709) (lf 3260709))) (node (node (lf 1540236) (lf 1080977173353726030) (lf 1540236) (lf 1540236)) (node (lf 7315480589) (lf 8855446057362144362542) (lf 7315480589) (lf 7315480589)) (node (lf 68727060930605) (lf 1098968476816801800) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162451) (lf 11140792358) (lf 3162451) (lf 3162451))) (node (node (lf 129205167038635) (lf 1116971880478572560) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327403610181) (lf 8043645209526441345082) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867109) (lf 1044912086343385100) (lf 68727597867109) (lf 68727597867109)) (node (lf 3219847) (lf 120960372670546) (lf 3219847) (lf 3219847))) (node (node (lf 11363716799950764785700) (lf 864783493203755048) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 123709890978005) (lf 1008926169741606998) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658288700) (lf 882795691481792532) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 1008898681950502947) (lf 9002902928456405270596) (lf 1008898681950502947) (lf 1008898681950502947)))) (node (node (node (lf 2885787659) (lf 927843788759089210) (lf 2885787659) (lf 2885787659)) (node (lf 56630687883271) (lf 8265069181109560524844) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642313) (lf 1062958370959122502) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 129753378816036) (lf 3506479) (lf 3506479))) (node (node (lf 319523) (lf 136350381572182) (lf 319523) (lf 319523)) (node (lf 16040714443) (lf 927847081589604404) (lf 16040714443) (lf 16040714443)) (node (lf 7584211023) (lf 13288128520) (lf 7584211023) (lf 7584211023)) (node (lf 3359067) (lf 127554758180906) (lf 3359067) (lf 3359067))) (node (node (lf 59926403915789) (lf 9150539902853831098384) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184283844) (lf 8265096213702441074752) (lf 134155184283844) (lf 134155184283844)) (node (lf 136355885498580) (lf 97865930522636) (lf 136355885498580) (lf 136355885498580)) (node (lf 756694357259911184) (lf 7748515314347014651954) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 94905178124558541550665754) (lf 8043735271623384268840) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181712604) (lf 108858027065352) (lf 17181712604) (lf 17181712604)) (node (lf 2056439) (lf 720916) (lf 2056439) (lf 2056439)) (node (lf 900827139401121836) (lf 9003002007648207601732) (lf 900827139401121836) (lf 900827139401121836)))) (node (node (node (lf 774698310208405636) (lf 981891934036115520) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 48933166964745) (lf 9150666019036560490540) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835899593) (lf 738667307118723080) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375425) (lf 7453367401470543560740) (lf 3375425) (lf 3375425))) (node (node (lf 1026915284316102818) (lf 131954482577520) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 131956429406352) (lf 1117005965339246644) (lf 131956429406352) (lf 131956429406352)) (node (lf 62129856946281) (lf 1062947375842476040) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260771) (lf 120958225186866) (lf 3260771) (lf 3260771))) (node (node (lf 846771849111306380) (lf 783718697629237288) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103972048137830297584173128) (lf 9150512912042392404040) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528306077785) (lf 7748479264659274694668) (lf 66528306077785) (lf 66528306077785)) (node (lf 954852740864573456) (lf 8560235103986494619698) (lf 954852740864573456) (lf 954852740864573456))) (node (node (lf 35738221977645) (lf 1080956277868068904) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892515) (lf 778260) (lf 1892515) (lf 1892515)) (node (lf 17249018081) (lf 1062952873400696852) (lf 17249018081) (lf 17249018081)) (node (lf 864786796906020910) (lf 9003056051943247773766) (lf 864786796906020910) (lf 864786796906020910))))) (node (node (node (node (lf 106663500660868) (lf 116561319460916) (lf 1062977062656868440) (lf 106663500660868)) (node (lf 17181450428) (lf 94566321913900) (lf 17181450428) (lf 17181450428)) (node (lf 16443580645) (lf 891803992060379174) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 990907372917112852) (lf 3408145) (lf 3408145))) (node (node (lf 1243022085866012676) (lf 1008916280780783688) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 120410416439435) (lf 9150485876150976970798) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 134148203380744) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 8560280132286187012132) (lf 3162443) (lf 3162443))) (node (node (lf 11342766245) (lf 8264916043329066860560) (lf 11342766245) (lf 11342766245)) (node (lf 48933972369477) (lf 136347764326452) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846332147) (lf 1098993765584617480) (lf 16846332147) (lf 16846332147)) (node (lf 3277173) (lf 115462009143366) (lf 3277173) (lf 3277173))) (node (node (lf 16241811618) (lf 900812289283113000) (lf 16241811618) (lf 16241811618)) (node (lf 1810525) (lf 1008919572671807566) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 8707809035685718540300) (lf 16846315707) (lf 16846315707)) (node (lf 107213658439720) (lf 8117477222917199183932) (lf 107213658439720) (lf 107213658439720)))) (node (node (node (lf 2617319431) (lf 13086933046) (lf 2617319431) (lf 2617319431)) (node (lf 117111478853765) (lf 8855301941074556616748) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 891820484734795844) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 6936741473815424745508) (lf 3211559) (lf 3211559))) (node (node (lf 14765490316) (lf 981901277938794580) (lf 14765490316) (lf 14765490316)) (node (lf 7315628045) (lf 1116988373421981742) (lf 7315628045) (lf 7315628045)) (node (lf 110016824881924623630630956) (lf 11408850952) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293523) (lf 134151559610406) (lf 3293523) (lf 3293523))) (node (node (lf 8633859947400709554314) (lf 7379562399781945344016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995510293) (lf 7822320309438543102010) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329300565) (lf 6567779557548658819084) (lf 68727329300565) (lf 68727329300565)) (node (lf 3441021) (lf 14764703832) (lf 3441021) (lf 3441021))) (node (node (lf 1396180759832092710) (lf 9150449844055423057960) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 123160135155924) (lf 1117015860944044118) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056891) (lf 1044925280483049492) (lf 1056891) (lf 1056891)) (node (lf 1080956280485314600) (lf 8707773037675025088580) (lf 1080956280485314600) (lf 1080956280485314600)))) (node (node (node (lf 13624254603) (lf 1008913531397734458) (lf 13624254603) (lf 13624254603)) (node (lf 98531217821732469624815622) (lf 8265096202707324796972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 1044946171204460618) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375413) (lf 7453286336677250744356) (lf 3375413) (lf 3375413))) (node (node (lf 1368227) (lf 1008926176385433690) (lf 1368227) (lf 1368227)) (node (lf 16174932169) (lf 1008911876090232884) (lf 16174932169) (lf 16174932169)) (node (lf 7449731119) (lf 14764703752) (lf 7449731119) (lf 7449731119)) (node (lf 3293533) (lf 8560136020396645777450) (lf 3293533) (lf 3293533))) (node (node (lf 11068532865973856059404) (lf 774711498374479912) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12618104422856315822150) (lf 981890277923536960) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 8121147495) (lf 111060070252556) (lf 8121147495) (lf 8121147495)) (node (lf 89619861766160) (lf 7748524321546269409330) (lf 89619861766160) (lf 89619861766160))) (node (node (lf 138001394393259) (lf 954855488301465640) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 120952655151112) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 16375513108) (lf 2105473) (lf 2105473)) (node (lf 94568939438124) (lf 8560199086184591867974) (lf 94568939438124) (lf 94568939438124)))) (node (node (node (lf 5301739535) (lf 1080969474624847936) (lf 5301739535) (lf 5301739535)) (node (lf 57729259970569) (lf 1008901980485484590) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 909804095508938760) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506497) (lf 7453376408669798318116) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 756683905725431824) (lf 1368103) (lf 1368103)) (node (lf 63227757764691) (lf 1080980466318344244) (lf 63227757764691) (lf 63227757764691)) (node (lf 1657395039200723048) (lf 1044938474622779400) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3211625) (lf 107764756545596) (lf 3211625) (lf 3211625))) (node (node (lf 1062952877763625100) (lf 8264925063722461151272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12691900407449987498056) (lf 8855392028460266979400) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 13872528070710259515480) (lf 7748515293456293724172) (lf 13872528070710259515480) (lf 13872528070710259515480)) (node (lf 981874338628845584) (lf 1098976173398622258) (lf 981874338628845584) (lf 981874338628845584))) (node (node (lf 106115557187757) (lf 7379481350381815316524) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990851) (lf 115455096930324) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 107758045659156) (lf 17248821441) (lf 17248821441)) (node (lf 954858789453594670) (lf 1062960569982320714) (lf 954858789453594670) (lf 954858789453594670)))))) (node (node (node (node (node (lf 286725) (lf 1080959579020197934) (lf 990907372917162066) (lf 286725)) (node (lf 532543) (lf 94561624293420) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 765702102982148132) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 909835981346619412) (lf 3219847) (lf 3219847))) (node (node (lf 10035172900632860393480) (lf 105564056027200) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 15638012103) (lf 8264979110216524578862) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 90162369560584) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227973) (lf 7748542328248197529636) (lf 3227973) (lf 3227973))) (node (node (lf 127005338443943) (lf 7600815242275805528080) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020456222141603906) (lf 131948912230452) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952557) (lf 1098986069003108360) (lf 17248952557) (lf 17248952557)) (node (lf 3285391) (lf 127555966140476) (lf 3285391) (lf 3285391))) (node (node (lf 131403384971431) (lf 864783491727261736) (lf 131403384971431) (lf 131403384971431)) (node (lf 104575551798932480008470554) (lf 1117002666804428872) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956283625) (lf 9002893890470824935436) (lf 141303956283625) (lf 141303956283625)) (node (lf 1080971122617221136) (lf 9003074055346641010738) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 4630585349) (lf 123158389325876) (lf 9003074085033454960744) (lf 4630585349)) (node (lf 680003) (lf 1080958476085542956) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 13154115652) (lf 15906676901) (lf 15906676901)) (node (lf 3195157) (lf 129749620555796) (lf 3195157) (lf 3195157))) (node (node (lf 1243039680132456452) (lf 109964250021960) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1053962173196812426) (lf 8265096203806836424750) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 846766893925957640) (lf 1941613) (lf 1941613)) (node (lf 3490125) (lf 93469628776486) (lf 3490125) (lf 3490125))) (node (node (lf 1400875) (lf 8855220860888101011472) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 1008911876090232886) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 1044956066809085960) (lf 16846315731) (lf 16846315731)) (node (lf 3408249) (lf 134153707094086) (lf 3408249) (lf 3408249))) (node (node (lf 29140480991253) (lf 7379535391378320605224) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605909) (lf 1117009263874195540) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084845) (lf 8560280119092047478796) (lf 68727732084845) (lf 68727732084845)) (node (lf 878307491728326696) (lf 8560280145480326545468) (lf 878307491728326696) (lf 878307491728326696)))) (node (node (node (lf 40133315338245) (lf 131954482479158) (lf 40133315338245) (lf 40133315338245)) (node (lf 1026930679425286276) (lf 900814489246040108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 1044942872669577284) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 107763145932836) (lf 3309867) (lf 3309867))) (node (node (lf 778267) (lf 116559172304980) (lf 778267) (lf 778267)) (node (lf 1695823) (lf 864793387331960884) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 93464394285064) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3424599) (lf 8707755006783841157158) (lf 3424599) (lf 3424599))) (node (node (lf 24741897609229) (lf 7822320286348798918672) (lf 24741897609229) (lf 24741897609229)) (node (lf 134705007206611) (lf 8043681241621995257920) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434528969722038816768052) (lf 8707601870102859120652) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3383707) (lf 129757136912476) (lf 3383707) (lf 3383707))) (node (node (lf 16644571304) (lf 8043681228427855724584) (lf 16644571304) (lf 16644571304)) (node (lf 1843297) (lf 76972189384712) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 1062942977795899412) (lf 1007711) (lf 1007711)) (node (lf 107213926858796) (lf 9002956971651933814852) (lf 107213926858796) (lf 107213926858796)))) (node (node (node (lf 1140957189) (lf 900827140743299136) (lf 1140957189) (lf 1140957189)) (node (lf 126457260597442) (lf 1008900880974135340) (lf 126457260597442) (lf 126457260597442)) (node (lf 108807751488355205353373736) (lf 120952655151192) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473719) (lf 8707664933691781955620) (lf 3473719) (lf 3473719))) (node (node (lf 55528894341157) (lf 1080987066810892384) (lf 55528894341157) (lf 55528894341157)) (node (lf 16175079625) (lf 109956934729780) (lf 16175079625) (lf 16175079625)) (node (lf 16040943823) (lf 882803388063301640) (lf 16040943823) (lf 16040943823)) (node (lf 3473761) (lf 7748542331546732412970) (lf 3473761) (lf 3473761))) (node (node (lf 103915460059277) (lf 7600833269868454576168) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332287348809) (lf 8265123235300205346880) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986667575) (lf 129751768203276) (lf 7986667575) (lf 7986667575)) (node (lf 878304191582781456) (lf 7748542335944778924082) (lf 878304191582781456) (lf 878304191582781456))) (node (node (lf 1548349) (lf 8265123222106065813544) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 9396019212) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 1044932977064558612) (lf 8658034801) (lf 8658034801)) (node (lf 1080971124496269356) (lf 990900775847395398) (lf 1080971124496269356) (lf 1080971124496269356))))) (node (node (node (node (lf 286739) (lf 102265520603188) (lf 8560280157574954451026) (lf 286739)) (node (lf 1581121) (lf 927836086473228332) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 891802892548751396) (lf 7852630117) (lf 7852630117)) (node (lf 3408135) (lf 1062958370958917652) (lf 3408135) (lf 3408135))) (node (node (lf 1224996691971784712) (lf 954873085252239432) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 6107553867) (lf 8855301942174068244526) (lf 6107553867) (lf 6107553867)) (node (lf 7315742795) (lf 103358119706632) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 9002920925262728740900) (lf 3162439) (lf 3162439))) (node (node (lf 126455112851618) (lf 8264898028930557345808) (lf 126455112851618) (lf 126455112851618)) (node (lf 133605361361107) (lf 1117012562409111604) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 1062958370958917640) (lf 7852679251) (lf 7852679251)) (node (lf 3457393) (lf 111063828348996) (lf 3457393) (lf 3457393))) (node (node (lf 15973343398) (lf 92364748521512) (lf 15973343398) (lf 15973343398)) (node (lf 138003542139091) (lf 9150593976835685220424) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284712) (lf 8707754992490189996044) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 107212048400400) (lf 882808886963765308) (lf 107212048400400) (lf 107212048400400)))) (node (node (node (lf 2483200005) (lf 136347495456820) (lf 2483200005) (lf 2483200005)) (node (lf 1728707) (lf 837764094462738476) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 778328) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490079) (lf 1062977062656868372) (lf 3490079) (lf 3490079))) (node (node (lf 6107127819) (lf 1008919577168183374) (lf 6107127819) (lf 6107127819)) (node (lf 5033730061) (lf 1080959575597432878) (lf 5033730061) (lf 5033730061)) (node (lf 68726792478765) (lf 90165859352584) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457359) (lf 108862791794726) (lf 3457359) (lf 3457359))) (node (node (lf 102816082665643) (lf 954842291477315600) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133264076869) (lf 7379562422871689527354) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329415253) (lf 738667307118788620) (lf 68727329415253) (lf 68727329415253)) (node (lf 3506553) (lf 129755928952906) (lf 3506553) (lf 3506553))) (node (node (lf 64325524299813) (lf 9150422822457658785832) (lf 64325524299813) (lf 64325524299813)) (node (lf 8389402717) (lf 1008922873085821012) (lf 8389402717) (lf 8389402717)) (node (lf 68727329235005) (lf 9003074034455920082956) (lf 68727329235005) (lf 68727329235005)) (node (lf 954855490918711336) (lf 891820484265033796) (lf 954855490918711336) (lf 954855490918711336)))) (node (node (node (lf 9740205152083120300038) (lf 864793393975787578) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 43435608825863) (lf 9150485875051465343020) (lf 43435608825863) (lf 43435608825863)) (node (lf 9076870068535266164902) (lf 108858027212870) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 11006574628) (lf 3359023) (lf 3359023))) (node (node (lf 6509830161) (lf 123158389325910) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 1116994970222805044) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 11945787400) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 108863060230186) (lf 3277145) (lf 3277145))) (node (node (lf 59926403964941) (lf 900799098633388048) (lf 59926403964941) (lf 59926403964941)) (node (lf 134155184283858) (lf 927847084676726848) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905641205973) (lf 6936741460621285212172) (lf 136905641205973) (lf 136905641205973)) (node (lf 3539327) (lf 134156257230956) (lf 3539327) (lf 3539327))) (node (node (lf 32439015923739) (lf 900812292772921384) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 778248) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 13288128532) (lf 2105595) (lf 2105595)) (node (lf 864785697394393132) (lf 1098986069003272260) (lf 864785697394393132) (lf 864785697394393132)))) (node (node (node (lf 9731940485) (lf 954870336271843392) (lf 9731940485) (lf 9731940485)) (node (lf 57729259987013) (lf 8855446056262632734764) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 1062970465587028060) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391803) (lf 8560136017098110894116) (lf 3391803) (lf 3391803))) (node (node (lf 88255274414894044026257412) (lf 123156242071648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 131956429406408) (lf 109959484866612) (lf 131956429406408) (lf 131956429406408)) (node (lf 16040714415) (lf 97862440861704) (lf 16040714415) (lf 16040714415)) (node (lf 3162467) (lf 108863597101106) (lf 3162467) (lf 3162467))) (node (node (lf 130304812884133) (lf 8855211866882985787432) (lf 130304812884133) (lf 130304812884133)) (node (lf 66526963769429) (lf 1008911877969543232) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 8560090967907697573900) (lf 2039929) (lf 2039929)) (node (lf 900827137522073616) (lf 9002920932959310135346) (lf 900827137522073616) (lf 900827137522073616))) (node (node (lf 33539064504365) (lf 9150593959243499175976) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925351) (lf 76972190007308) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 891816085010481172) (lf 8657969217) (lf 8657969217)) (node (lf 95668450787374) (lf 8560280150977884684358) (lf 95668450787374) (lf 95668450787374))))) (node (node (node (node (lf 1597573) (lf 109964249595956) (lf 9003074072938827055186) (lf 1597573)) (node (lf 11806492703664705601568) (lf 1008900880973856812) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 990882084351082532) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 1062960569982205972) (lf 3293449) (lf 3293449))) (node (node (lf 5570207763) (lf 1008916274136809507) (lf 5570207763) (lf 5570207763)) (node (lf 6107521035) (lf 7822320302841473335342) (lf 6107521035) (lf 6107521035)) (node (lf 16846266603) (lf 5905743880) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 1044925280483475492) (lf 3293511) (lf 3293511))) (node (node (lf 57727112241189) (lf 6420241635954756255760) (lf 57727112241189) (lf 57727112241189)) (node (lf 133055538421954) (lf 123153624596532) (lf 133055538421954) (lf 133055538421954)) (node (lf 7718199347) (lf 1098989367538040840) (lf 7718199347) (lf 7718199347)) (node (lf 3539315) (lf 129755526299716) (lf 3539315) (lf 3539315))) (node (node (lf 92487031301390908245950482) (lf 1116985074618105896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 137453719216338) (lf 8265096221399022469198) (lf 137453719216338) (lf 137453719216338)) (node (lf 8389615675) (lf 8707773006888699510796) (lf 8389615675) (lf 8389615675)) (node (lf 92363473453096) (lf 7453376421863937851452) (lf 92363473453096) (lf 92363473453096)))) (node (node (node (lf 13221601413) (lf 105564055535670) (lf 13221601413) (lf 13221601413)) (node (lf 6778691653) (lf 7600923344060025405484) (lf 6778691653) (lf 6778691653)) (node (lf 7047274535) (lf 16375513183) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 6936723459416915230756) (lf 3309861) (lf 3309861))) (node (node (lf 1802380) (lf 113260637421646) (lf 1802380) (lf 1802380)) (node (lf 7315628101) (lf 9150593962542034059310) (lf 7315628101) (lf 7315628101)) (node (lf 7584194605) (lf 11140382728) (lf 7584194605) (lf 7584194605)) (node (lf 3195219) (lf 120957419880486) (lf 3195219) (lf 3195219))) (node (node (lf 102816082649227) (lf 79173159125008) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972254741) (lf 8265006138411358617658) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 1098955282677137420) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375485) (lf 127557442535506) (lf 3375485) (lf 3375485))) (node (node (lf 11363716799950764785684) (lf 8043645199630836695080) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101305051) (lf 1080983764853276758) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672121417788) (lf 891802890870751252) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 1008898686447255592) (lf 7748542345840383574084) (lf 1008898686447255592) (lf 1008898686447255592)))) (node (node (node (lf 5033271307) (lf 107214866661434) (lf 5033271307) (lf 5033271307)) (node (lf 98531217821735768226848834) (lf 927836089560449068) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642281) (lf 945866978798223434) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522863) (lf 134151425392676) (lf 3522863) (lf 3522863))) (node (node (lf 352291) (lf 136352529055830) (lf 352291) (lf 352291)) (node (lf 16040714439) (lf 954868679756480564) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 13556596744) (lf 7584210991) (lf 7584210991)) (node (lf 3391835) (lf 129753781469226) (lf 3391835) (lf 3391835))) (node (node (lf 59927477723149) (lf 954842294161932304) (lf 59927477723149) (lf 59927477723149)) (node (lf 48934106587207) (lf 8855392024062220468288) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117027414004498644) (lf 103363488743436) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 774708755769425936) (lf 8707746006181656166450) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 94905178124558541550600218) (lf 8265096200508301541416) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 111057050353672) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 14764703764) (lf 2056431) (lf 2056431)) (node (lf 927836092177694764) (lf 8707908145663846449220) (lf 927836092177694764) (lf 927836092177694764)))) (node (node (node (lf 1140973579) (lf 1008911880586788928) (lf 1140973579) (lf 1140973579)) (node (lf 57729259986953) (lf 1080958476891324460) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 9395339272) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408193) (lf 8117450188125295378468) (lf 3408193) (lf 3408193))) (node (node (lf 8412490009117514285188) (lf 136352529088632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 131956429357200) (lf 116554004594740) (lf 131956429357200) (lf 131956429357200)) (node (lf 13577380161132323242088) (lf 1098976173398310920) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309923) (lf 127555295051826) (lf 3309923) (lf 3309923))) (node (node (lf 1062952877763674276) (lf 7084333443002902364200) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12691792317210438565960) (lf 954873077937373256) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 70926621024345) (lf 8707709956493916209164) (lf 70926621024345) (lf 70926621024345)) (node (lf 954870333050617872) (lf 9002956961756329164850) (lf 954870333050617872) (lf 954870333050617872))) (node (node (lf 68723839311925) (lf 1116985074887098408) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 107758515421204) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 1098981670956531732) (lf 17249018049) (lf 17249018049)) (node (lf 878307492130979886) (lf 8560235117180634153034) (lf 878307492130979886) (lf 878307492130979886))))) (node (node (node (node (lf 1089541) (lf 10939449396) (lf 1099005860212703320) (lf 1089541)) (node (lf 1597507) (lf 864785690750533676) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1044926379995160614) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 1044950569250865172) (lf 3457297) (lf 3457297))) (node (node (lf 1243039678052057092) (lf 1080973874818842696) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 129206509461643) (lf 900815591307804718) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 747687700647411720) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 8707854084876131860516) (lf 3244363) (lf 3244363))) (node (node (lf 128104447402149) (lf 8855211853688846254096) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327403610195) (lf 864793387331960886) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662547) (lf 120952453791752) (lf 16443662547) (lf 16443662547)) (node (lf 3309941) (lf 13288276038) (lf 3309941) (lf 3309941))) (node (node (lf 133053390676130) (lf 92364748537896) (lf 133053390676130) (lf 133053390676130)) (node (lf 53332555817045) (lf 8265123242996786741326) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 9002956940865608237068) (lf 16846250203) (lf 16846250203)) (node (lf 837761900606865448) (lf 8560199080687033729084) (lf 837761900606865448) (lf 837761900606865448)))) (node (node (node (lf 4764803079) (lf 119859854393398) (lf 4764803079) (lf 4764803079)) (node (lf 125907571875973) (lf 9150449846254446313516) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 909834883244310596) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 765702102512386084) (lf 3227943) (lf 3227943))) (node (node (lf 270363) (lf 981901280086278228) (lf 270363) (lf 270363)) (node (lf 1495254456089526340) (lf 105557411676212) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 132507057873069) (lf 801734195516096520) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342675) (lf 9002812839971183280166) (lf 3342675) (lf 3342675))) (node (node (lf 8633913990596238000266) (lf 864770299064221712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045589) (lf 8265042167208377647162) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329300533) (lf 6936714439023520940044) (lf 68727329300533) (lf 68727329300533)) (node (lf 3473789) (lf 15570108504) (lf 3473789) (lf 3473789))) (node (node (lf 1581225) (lf 864783495753891880) (lf 1581225) (lf 1581225)) (node (lf 794719) (lf 123153624596566) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 1062939679260966932) (lf 1056879) (lf 1056879)) (node (lf 1116985077504344104) (lf 9002920942854914785348) (lf 1116985077504344104) (lf 1116985077504344104)))) (node (node (node (lf 13624500363) (lf 1080966176089964602) (lf 13624500363) (lf 13624500363)) (node (lf 98531217821735768159698950) (lf 8855392013067104190508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820840) (lf 1062960569982378058) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424565) (lf 7748434241857140441124) (lf 3424565) (lf 3424565))) (node (node (lf 1400995) (lf 1080983768276009050) (lf 1400995) (lf 1400995)) (node (lf 13893181585) (lf 1080969471201902644) (lf 13893181585) (lf 13893181585)) (node (lf 16175194347) (lf 15570108424) (lf 16175194347) (lf 16175194347)) (node (lf 3318163) (lf 8707709972986590625834) (lf 3318163) (lf 3318163))) (node (node (lf 11068532865973856010252) (lf 774711498508697640) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12618104422856248672326) (lf 1008911876090413120) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147479) (lf 115458116829196) (lf 8121147479) (lf 8121147479)) (node (lf 107212047810576) (lf 891810588660383794) (lf 107212047810576) (lf 107212047810576))) (node (node (lf 103366643826858) (lf 1008898681950879784) (lf 103366643826858) (lf 103366643826858)) (node (lf 843811) (lf 127550328922120) (lf 843811) (lf 843811)) (node (lf 8658067577) (lf 882803388063301652) (lf 8658067577) (lf 8658067577)) (node (lf 981879287706239020) (lf 8707773038774536716358) (lf 981879287706239020) (lf 981879287706239020)))) (node (node (node (lf 3154239495) (lf 1080969471201927232) (lf 3154239495) (lf 3154239495)) (node (lf 57730333745161) (lf 1116988373152989230) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835670185) (lf 76971719622664) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522881) (lf 891802892078989348) (lf 3522881) (lf 3522881))) (node (node (lf 30239724216359) (lf 756683905859649552) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834460741651) (lf 1117009263874179124) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657395039200706664) (lf 1062952873400696840) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3260777) (lf 108864268189756) (lf 3260777) (lf 3260777))) (node (node (lf 1433647) (lf 9150368779262130241576) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 9150539933640156676168) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417176) (lf 882782498684698636) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 981891930814890000) (lf 8560280139982768406578) (lf 981891930814890000) (lf 981891930814890000))) (node (node (lf 12953559227) (lf 783720898934194220) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 6376062996) (lf 1990819) (lf 1990819)) (node (lf 1157561459784024256) (lf 990899676335603732) (lf 1157561459784024256) (lf 1157561459784024256)) (node (lf 954870335063883822) (lf 1098989367538155594) (lf 954870335063883822) (lf 954870335063883822)))))))
set_option maxRecDepth 524288 in
private def p30776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc18b4311845e0c42084c0dd0211099e1158266833f03840cf414181be0502134c22b04d1098e115826284cb08ac13242a5845a0a92153c22d054d0c561178314a20f08ac89540f7884e03da87bc0df21ed1006200910681f3036c07c508581c242128a2c037209d181e06e8606a28710742a9513fa27e2b12087c109021e111c0c651418c7e043c221828aa27f2c242b381bca27b00c411c50d3a1a608e2315c6df0c56028a89dc41d090644e61f885528d931bac36446658e56199289bc4e50a1544d62a3913384721a2c38f5131812a444a897d0db0e3d44b62128248a25711341344239844208e2894c3bf0be20f32892d125063e449e19c83351bf54496892832d065237f2892ce1b06823f02189c22f0625448e058859905f60e221e8c3bf07a144861b7836513bd447e2218486a23b138426f8402a2370efc2f4861f0af2446637287298e561ca288bc4430905366615682bb1b31434621690d0a22b38147e783211f8d444e11080310146434c11c43138a560c4a888c22f04520d42887c06d0169443678c8ddd06563cea885c28b05a609a2884c22d094a100a07bc03502e203da883c3f3021d19263398648a20b00e412451038896111c2ed510182ae34ea87fc22f062543f621a803f08c643ee02690678e02185e36f861682170374221810a8c9f419c32750f980f6061287bc4a500be04fa87ac5df0a7216d2879cd4d1aae05346b350f18816118a0c5c18b1f9713b4274840286f70d5c1bd4faf81ae01540964da985160b5c1344d959b2a3f2c13b8fae9b2b09f41388fe89b032c6458790c9163935ee6bd8d951b020ab46d44d959af636541558d84a1df09f420582389b2b0ac46bdcd971b2a0adc6bd50ed85763d2a875cead02323c52874c51d0a420792873c2b3055e3f4a872c0d700b204b2871c0db02da03ea870c5550a3e0d32345c6df0d1503e6216803901f1437e2158552a1bb025c01781b3065a161c82f50db8dbe18aa86cc03501e5435e070810f07e2067207dc03501f543562118552a1a71a34316c6730c59434601c80f68c8b0fbc1f885a48c7f1134851461f86de0f322b1c0cf0bda0efc26b820d00f6072437086e70e8e1c4432787450c3e1c3c8668185011a023c27d84fd024e10dc01e80550922101c09686450e461bcc31f83e3020a158c2e6859103c5433e2fe821ca19b135c865c20d00f6060a864c5e10b2a12cc1d485b709f6431e39c873b0e15431626b84b509f508562f28214a1870efc2f683cea183104c24880d700aa41d409586410c61065e2888339012a028c0cb90bf8cb2189285ec5850b1a176a85dc339014519663998658a17312dc2598a72a16f42dc20b84131fb542de73c840f1cf542d672381151d5906ee10581baa16718543425091840e4242858c03501ed42be02e82a2a15b19d4855c7470c9d42a66d881151b85429e83386a881ef036c07b410d81ba0432852c05d0549428e06e810ea143128415282a10032166c201509f883a162c241509d89ae13f284dc4d701fe061284cc05d054d425e2cd830f861e0e5a84ac3bf01a242441e790938cfa1ba637586e8a123034410c508f8b3202c40ea508d8b42137c2ed508b87760f52844c5a30bb5421e236858ea10b14ac0ce5083881a03b2840c43b0082097283fc04b20fb18cc30ac7350c2941ee08d80eaa0f31a3c34150778b560cfc2a4507581a600ac0aa80ee8c53034c0d7814501dd182634486090c52027a382c7230e0941ce0d790718b5a1522837c01b0026091a835c32d20c7025c052505f882e06cc0775059844e143c04b830ca09b18d4348c7070c51161e31a86090c52028a2c0c5810b0e176a321c037048d18f6272818e8c77108407a4045845a0112303c4430242043a022c4a500be0a92001c00320c6009402280231b610116011804520b205c46ed4045804e007c02280db1e2e109c07d4603a0be18ea022c1711e2d000e03d8047008a01f404180250046418c0018db0801308a414282d3048e0f9c152400789de0b62001c023003e41348358229085a001c0a181631b8a000c1238643050a181c6e786910011001e00f842d01b603dc03a805b1b8a001c08e8dc2800f101c21b80070c7618f430186070df6190c23084b7000541b678982b11e1d4136011801f20d610b48268dd88d2f1b7c34b506b804e008c6e650698b9a13f43a290678e8e1c2234ec7330d391a3e301868ea0cb036c07c4007800e000421b8102a0c700840118d30a0c31a3c82fc7330df51a9638886a48c831ccc3204003800e000c248812aa0bb0ac478946bb8c121aea004c0090002416e21a825aa0b310b400f9046a0af118c37ec6070df9415679682b11e89414e3038690a0a310b4823504f883e41361148289048d412e399863aa0931c8c322504781b603ea822c43708c5410e04890418dce1336388861e899313341f384c8a07f01ec047503d897601a4161455b83fe087210bc207042d15562ad83e90aa940ee6a681551dad40e669d8e55029e38ea81bc1551ad140d60f78b309a1709bc13e82791a1503ae06980eaa06703741f88110a063173c0f0502f9c8a06a47754fa1845a08a47ca8fa105563eaa816c0370491387618e832f1c3934be816902f00420094697502fa05a321c0158c72a05b008c014802f18e940ae0ab814d1a9940a60a681531c75) (ReplayFast.packedGroup 6 0x13a409f519d8c721a3230dd0ab0c35466e2cc828f0715466604082d0a32f168c1cd51958982100a8c9c24d2323159c1ae516d89aa45b28c7c3e90339463603d918b842e45cc0465175825e06326a8cd5102aa3ba20ebd175162a075c57080d1163a46260f383af2269461e058838aa30b05040bc41d783ae2c728c1ca1b159e46062cb916f8bc60ebc25d870ba29a0f3a0ebd175162a178c38581e7075e080c0ff8a1b159e12ec2cb85b70e821cdc374866d079e02fc0eb8127025245ba8bad175163945fe2128242a2eb1c2c4cb81e705da0b9c170893515da2bd4024807d22fe2b842f280cd22e945fe4cb870b05da24d41738aed05c22bd403e80490bf2080c0ff8a1b159e12ec03485970116187438b83d503ce0e7405983bb0b723584698833915fd45f621380f4a2f303148bbc4d5059d459e2268266a17716541c5470b8e16459c58c8b150ba617740f38b1d0bfe12cc1d79177079e02fc10181ff14362b3c2cb90c10b6e29fc39b818d0cda42ea8bbc1e722ed459e38585dd1632265c0f385fd163a2b842599167126a033410b867b0e1e13e427d845909aa2bb416d8af4a2cf265c58c870b0bba17f45708b1d0966079c1748aed08b213e48a0c7150cfe084a860c5970e9a135c0948709215619b48b3818289ff168c1cc44f989fe16fc27c470b932e2c648608aed08b2079c58e85e1096613fc389870b0dd21c5c8a08b15075e0f3c2db80d10b2e2b840ff8acea283430457689971632116458e84b30bc213fc385871703ce45f426491410b6e17148bc8d80a2fb17840f38201159e165c8a085b6a1832c644cb90c1162a2c742f681e709660ebc8bb83cf018202fc06180d115c207fc5678ac50b2e16dc39b873f215619b4387909b03ae13ec53f8127099e06328bbc6e30dce1c5c3879176a2f717bc10b50c183ce43028bcc3b71e8d45de2db85c509f545d610b808f22e7188433e51718be2085a8b7d15b14fd44d62f89134a2db01f4167516b8e1e13f28b4c67f0e29459e06281d6a2cb06342778af4a2c7135427e5161879e457e3748712a2bb1aa430d515b89ca06328acc4ef0319455e26e8184a21b4494886515582da43628a9c41f0485454635d8688a29f16541c4514d8b6e452e38b86e2a29304647295141873a0f5289ac217212b425433e51238d16183a88dc42120c9410e067806920860f3a88ac60b0c1d43061ea82db05ce0edc860510ba086451a880c08d09f643f63118714a1f3105489a50ef9c8e105472b50e798ee33840a78cbca1bb35947a5814f1da9431638784faa1832bd458c84d51b0142ee09381d6a14314ac0cf50958dd20f3a843c5b5081e16da841c22d221541de21184c2821f0374087507381ba450282fc36f2235416e13b90fc832f03640cb503fa24a44523a7c0232175187e2f4861e8e9b1784862474b881e41da3a4c41720e51d1e10390948e8b0f04891473b856a439a39cc02721dd1cd60a991008e67083487c4215840e0852395c0d321b91c8e0aa90c08e3b088c82d4711805e417a314c4170c511bae06990828dbf08b485046d98ad6421a074c0d301d108661038218830708340c1412d81ae04b2095c0d702550a6611282988d03033481f43cf877e0f3a12bc22304ad0976111825c837b082c0de410581aa0412081c0d5020506161068184830308340c041d38412074a076c0d301d903be06980ee833303640cc4213840e084a108c20704210c2e113830a84b3088c12c425b8446096a12fc22304bd0c1e11383068613089c184438787820e1a1c5c3c107150b3e1e282ce870b0f041c2467f8d0219fa335c6810cd5195e34086568c471a0431140cb8dd6032a353c6eb0d4d1ac637586b08ce71bac36c46218dd61882008c673002118e633986388c3319cc30c460b8dbe182a36ec6df0db91b4636f86d08d7b1b7c35e460d8e221832387c7110e1d1abe38886ae8ca71c44329464d8e221932360c72b0d81197e395865e8d8f1cac363469b8e561a6a38bc73b0e711b5e39d86d68d471cec351466f8e7619ba325c73b0c951bce3a386f28dab1d1c36a46c38e8e1b0a354c7470d5119b63a3866c8cc31d1c33047078e0e1c72367c7070d9d1a7e391869e8d9b1cd4366462f8e6618ba300c7330c011ad639986b48b9b1d2c2e646f98e9e173237bc7490b991bd63a685cc8de71d142e645198e2e14621f1c6f507c51bc637983e28ddf1bc41f1462f8dde0f8a308c6f907c5183e37b83e2819718bc06540438c1e010a306c6110085004630680108c17182c00846058c0a0042300c6010021075610481d483af08240eb438987820e221adc3c306b50d7e1e1835e86bb0f0c1ae42cd878a0b32165c3c505950b461e282d0861b089c18643cd877e0f321e4c3bf07910f2e1df83ca9c3b0cdc70e512d845244b2894c0d1225140b6114902ca20b08a4882510981be442207dc0db01f5436606d90d8a28f033c86150918be24242872c49321c942be11690ae862f14ac18b5099845a426283ac41320e9423e104908e8c77036c31d50a5845a4292840c2232101190e114864281e7036c07940f581b603d209cc0df027104f606f813c8277037c09d42478452091a122c229048909261148248848708a412142a9845a0aa2151c22d05450a8611682a082230374088413f81be04fa0cdc0e103350676070819ca257)) (q (ReplayFast.packedGroup 6 0x486e07785470e0e18d290cc5110a8d485e2159064a42b135c27d521383ee0852908c2090b2e1bca564d21115a607b4564521183e207dc597520f83da159c0ca81bb042a198433a520d8bde462e066918aa33b467407545258a521492905c5970b6d482601780e8a40f06340c78133020e100a902c55f06d615e2901c49b098544fe040913ea4031aec1f151ff8ba2176428551fd8dd219cc1e780bf071547ee026907d01d947e62d18396a29b178c8a651f7877647d62fa83d4a3e745cc10c51f18bc60e8c1e751ef840608723a6c0cf0e9947b606783d0837b159c0de51eb831e467c2e9855aa3d3199433850b9883208e25e1cbc3217229ba8f3c561037947966b281551ca52f0e85c84bb1785478e1a3839aa0bf14dc82f516388ae458a8f0ce4f1e8205546b051df896a16ea8eec5950e15476e72b90371e9d47662af857c9f7735ec39d8fbb057640027fecffd1b460abc7e651d7896e12cc53c51ab8bca16541d491aaa06740cc0ce51d59c8a355c0a38ecaa2e303448b850cd8b32461a30ec0cd219a17bc85586750431122e379861c891312241f2848aa3a741040464105807a04128e8c4ef031d473e2fe83d4a383128c09f51bd8bfa422a8dcc5950b6d1abe35786e6a35f06548475165875a2c528a6c3cd218b452c2da509b878608242b381950376360633586f88e17178c3854395845e08b41ca4b1d832a3baa58cc56703751ab66c086ac962b12d42f19147229a1b9c2e290c495ff04c40c64af58dfa1bba061c1fd01852bb601b912c95c33e946f983411f1d2b3e2248266958b0be41a84a7f87ce0fdc2ab4a1b885603d24cbc0f301ea004c1f3813c926b41048d9482f8dae1b8a3a6c07d0119075e8ce8238818746bc10e40af815e030c1768b1503ae473a22cc421090d030e58c874d0186075c86740c3962a11640688ae10186030458c85ed015e075c10e81bf163a174c5628997096620bc53f818f234a286c2648f0903e62b3c86b9030905f135c84d864f09f5116658c8b1508b21d3657081d7105e1d3450d482fa34a02ba22cc0af0bda2c741d784b3079e1b9c38784fb09f2135457a82df08b22bb2355c6d70d55187638484fa82b7114414540af926a47040ad80af143620bc2fc82e115ea01a403e808d0c3a1a8c57f83d4961f17940fc830095ff0e741db8b0f163a0a3c81e482f815e286c0eb815b219e2b843a68b18905b1324784474d963a132425b81f91e1102ee2f281ed231502be0ad80bb05c22bd41738aed0bf224d405783d486bf358c6ac82ab1ab902be0eb90cf15c24704417882d073a0edc1dd8b0f15fe2c742f2874d14fe0d7c56781ed015d1d362f2807d076e2c3c8ba91bd0d6502ee0ad893503ae433c5708b1923821d3405d8b1d0bde47040eb91b909660d7c56781ed23163c2403e816b22c946e60eb8d5706be46e205dc93523821d3458c81d702b6433c570806306be2b3c58e85ef03ae12cc2cb81ed017646aa0adcb1503ae056c8e7d1b715c217c43a383af163947361578f16a39717c41ce8746a2eb0a3c89fc4dd059d442e2ce81e10a4b14942ed418389ba060a0adcb15126a47040eb8b190e9a45d489f8a1b05ea0bdc277826b031a049c8e5805b00ea007c0ad90f1873a02e20adc4b70bda451c88586e30dce192c351870f02b60b1427d84f90236106426980ed238e43c28e5cb19143612dc2648d66a2eb24d489f80691435116622c81bf132d44fe49a91c10e9a2c6458a82f509de45d4567913f1639472623191c78dfa18ca89fc20909de063c1d791470dca199489f51c58c621444317513f81fa44fa8e1c67d0dd20f428e0c1d7019a033c57090cf16291d3653f874d163946fe8df82b905663c3a8dfcf13055e3caa3a6cb1903ae1d348678ae10bde135c25984fb0e2a46f633f8218a37716840f151b983da2b3a3a6cb19126a2c542f68b1d0e9a018c25991b88e9b2c742f681d7237a451c37391bb0e1e1d3450d51bd83ae02ee1ce80baa377135c37086e721561c3c86684fb024e129c0bd51b980f6135c88051b78bf608728dac5a303c546ce03d808ca363178c1e751af825e173c0f151a38dce1c3c26686e1215601ec26b909d0e660464047435f825e45d42eb81e283af2c740eb835f05da468a8c4c0d1231146b60598092a30717948d541d7926a075c8c151ab842e16dc8d4c7170ced075e1af85f903ae0f52180c0cd00d2462a0ebc35f05c22bd41738aed03ae2b8406681e7105e20b41ce83b707762c745878aff0bca02be10b8233051e165403e867d0cee19cc35886a70e2e0e2c1c282cf059a0b0484380af01560c0426c8439049e019c88a5183926a2c5458e918315c2033c8c45183819e079c10181ff23062c728d2c07101253606363835c86bf2c646c08ae10bde079c58e84b306be45068a084fa86bf2c641af8935234a13541718af49b030d7c49a91a51632079c2fe82e315ea13546c08b09876e0f521afd1a51632079c58e85e1096646a457080cd22f619e433e86770cf61b1c31087170e1e13ec27c85c90b8a13542db85b315ea0e741d8852d15fe02dc031834f16120b6c04882f915da09dc1af51a996322c7425991a50bfa080c50d84c900d2359c8d3c0b307a9469658e91a3962a079c1d781d715c244d6068913483af06fc0eb514d8bda45348a351a1806e09128cfc189031e) (ReplayFast.packedGroup 6 0xb9c1de4d3783664a22647c1ad0b0e03ba642c4990549192622982430512025c229824304d600e400f86490a1e0cb46428cb11966102464786b70d6a1bf438c8285195232bc21a85751a67150c68bc4b308b9323e287845304860c2c01c828519520d5c6574c85a55e338263ec3ef021931d625282a68c93114c1218d2d0c9234aa38ed1c701d5192601c8cb501a6101c04b826b003e004c1428d111a4a10d41ab83210c92095c163871d1d1e4a9a38ec2270a1a0fdc18582a50d76345c24783e28c93025c34c86950c721aec83a830b0a1a3a3a229c037007210a4212823f0482107c1488013003e114c19683211e85114e22992a31c49114e2298c9d063e325a229c3e907ce10142298c750e3a19246e08e190236055415280eb058e18c4347906305a63842324c3e7080a192463e831f1c29320e1cd83bc98fb0a9408d815501d618c434782c720c60c7c1698e0a8e3b38cc6df8e170e3a0a9431882c70d1e418c1698e0e98eb0ad4719831f1c4d1c7608d8c7524b637a2324c31f1b75114e69b831f1a650a4600f80132486114c3248d3107ce10141f282270e3a38cc6df850f01a6046c1338e0f04ee00fc14886130c62012c03480ea852310d4347862f20c60a4416382a51c2d31d60758151028e37d46e38c7383b2067a38ec3e7080a0f9438e8dc118e636dc95082b51b7131ce28782b51b720a9c152837f058e418c34a86bb060e0d5c6dd471d8236055407586310d1e1c7415a8e19054a0b4c16390631c211c7608d815501d618cc37e863101a6089c2878c73056a1c741338e0698e7143c08d815501d618c435a868f054e0a941bf82c7061a002c13392a91b9d1c7621a82770c5e12ac230464987d20f9c64d8c87193a31cc287864920ea18c431a86410d6a1c1c3a48c8f0e3a323494c837f054e0ad464a471d833e07240ec8d71191119261f481a9033a3232229c3e907ce10141f2801f0026025c38e850f190a114c6598c751d12329c63e86bf0d6a192438c8c83035632940cf81c903b235c46504c838a1e48bc6574c7d861a0dfc15384af856a32aa229c50f012e089c06981b31a7a320c229830d06fe099c1538c7b18fa10d424783e30d2241aa229c1b301a61afc35d86b50c721c6437587110a92151c22984af07c534f60d98d3d0d7e18b48354d3da55e143c04b830b04ce343c1ab8d22990b0fa420283e5190a463c6a081b31a793506287809707ce10146a48e6703564ab46a04e6787ce399c35b9053056a397415282d3058e396c831c43504ee00fc12d4e67861a0dfc15382b51cb9350638f850f245e418c31286b51a81352628780971cce06ac945871f1a914a2e04b90db0e9e3a62744c1b120e24ab438f4d718922053c7d74d49a45e4aac6a0c50f012e0c341bf82a71d320ad47444c85833a321269ec11b2515041621b8104990b32140d581b31a793216642811b1a75321604b80a30c4e1a4430a86350dd6099c9428d408e3b0fa400f871d1a92321408d819d244635c27c3c43504ee118a38ec3e90e3a3a9469692b1033a3e1a958c11b003e488a38ec3e9003e1c7465a8e8f012e4a9c65a4e8f834e067467b471d80261c740aa82b5003e046c20280eb0c6e185c31883e907ca3a3c13f82771ffe4a847f64e8f812e046c069801f044e3a3c01f82670236007c91192b29d1f4ac4300471d812e0f9c74d827f056a3a3c15382a525420dfc1638e8506ae00fc38e924906114ace0ce8f64a563019402552a984ee1c725bec4b316f9490e1f292a92486407c00f901d1d2e3684957c0d302aa06cc9448710a55b436c83552aba51e1afa954cc992552099c70683571c494aa6712826716ee09d4706524384ce490a953c58720e9490e9218d8d1d023fcc7fa92a582aa1caa921c09706ae4a9413a8d291a5632c4640850f01a6055418592430e214a961ab8b76a5470c8418f8e30a5430f9494fc2d304c54a7601980eea53702542c352998136145c186529788461562006c00d03314a560f68a0aa52719fc39852918bd60862947c62d014502ee06680baa51b1804312528ba51203b293dc41b24f54a2619680970b0d41c6196850f20e144062599100a50f0554075528584ee4992941c04b2503419c230527f886a118293ec51f21fd42ce01382392166012a93dc505090149e634b860ea4af495c380527787de132a93ac3ef0985193e90a864f0e6549ce24c90a4a4e3108c2a85131868244c2937c3f70aa549b62b78554a4d712b4317526983ae03b2933c4ab0c5d499601f804ca4c7016c0a05261816605da92bc03f24ad41f601f907ca47f00fc91f525f894a017c0a0525d8c32013292dc02503521baa57acaf508c5496683e80eaa4af185c0265255892218ba929c3ef0549494604a81ab248a493e897874ea48b10240d59244a49b09741ee830aa4970c2c924c6bb0d29472620691c90dd541f683e804ca48f10242ba905aa44702540d39222a48b144491752438d7a18da920c601247f184c026523d889a044291dc4790b1d48e615083ef022148de24c9098a46b0b4c0225233886a095a918c38d213148be2ba83390a8d48b6214922c8a8b18d43838544a45b0d2c816522b8932130a32bc6570df148a6290819ea44f109c0b880faa44b147c2ac522381464134375522184ee10d401f825ca43b00bc90e521f8882099a90ec58701d9))) (q (q (ReplayFast.packedGroup 6 0x47761d191dca44700bc911464f89ae193a965d1e51e95477e2f091dea18307cc860518d819a46320cbc1ab032d4b0e19a92c2a56310f495852a3819e4a8a882c40d22094a1e0159286a513102c944410181a60402664c029199145d60409174a33702c48cd51b3819a46ca095c14f025533960128ce4820b0464082473984421ce2388c0d30e214b260f28204a58f10b4871412b80aa124409552c584f60cdc11c52c3882a09ec11c52c1871a0a9a8cfd19f02714afe21e843f0bb54af620f864287c70dbc1f152bb8ac206ea95cc201256f04bc8da52b580b60632959c3cf0d5e0b42958c4950836100a957c44504c54ab603e82cc9f0b025490e4e119f0a06a40d38e109f0b37840d98f649bcf4ab47c281b31bcd4ab60d481a71c614aa688190a2a51714940cf4f9d86d24a2a7c8cf91056e0ab47ce4f919f220ac47c541b7832a06da273c4e708054a8e03d91d3228d1d1e2f88746a53b12d42f084faa53301f426a82d0a51f016c09f528b8bd24762944c26f227949de0b58074a4d302540d39112a4b7274c1b489d6a4ab147c89552438a420672917c5210aa54806215811d20c947ee0008238a37f4804185516ba0c61a5e34b8636a2bf10a4816512f823a03e2882c11b01d9185630a8626a17f0fdc1f484caa11f00cc934507b80b604f2824c6190d313ebe01e91fa9d1f10943214e678d1e4202719c0d7080e495270cc19d03c9383e08980f89beb044c8324db9895211726a4c5ab0a8533fe29d8bb299eb10b48824103886e00f408c810299cb103483d4ccd881a03aa663c0d10be208648499128998b457c27d4cb388324a72655c68f0d6a0c2c18483dd051e095a650d1190afd05b60b68c88993f0f9493b4c9587ee44aa2dfc5bf079d323e8d485b2991310ac07d4c7383b208125e4c0a3225e15223a4c08103051c8e1bb86cd0d091c8604b850f22291bde2f784d5019a192632482188de317b48a386bda2be13f232dc5ef042519268b5867a8c8f03442f88595074607dc909861fa35216d218bc22f062d161e0b7917c8abb06cc07644db89320a82257c3d704710d7e8df835e87c70efc1d685370c3e44642be4199812a14440d5807f814642fc0cc4043808601fa12ac409245d01fe01c8ca28087338c324807f1916010c0d98319003e4a9a021cce319161cac12a801f00fe338c20b86490632322c64781b30086114c009814307c6105c31b84cb0de2331467f43e3863218aa12ac01f00fe338c3248c8b0086114c009872b028605540a384170632323c0d9850f0c5618dc32d82550996066437881c9027d09566728cf51a7a32fa04cc4432145010e021807f812e322a021c64919c602641fb850f047a0c6401c801f0086321c64a80d3082e015c12a863100fe067470b425587de123411386b50c5e180418582551b7101fe83a80ef1936051c24d8c888087192467183ef0a1e0c6400f8043035601fc95583e280ff338c324804303560c6400f92a719c61cac0a38ce1093632f2021c4db095e105c0d98039008601fc1f7848d0a1e08f418c8453003e089c39086110a8e15bc2ae84350b0e1c4407681470226121c694849b1995157611e83ef04ce343c24d8d491985136e00f84af063206cc94744af8072385465243e3847a0c6401c830b0d7a32ba03fc0d301ae32cc24d8ca08087026401c804301a612ba021c40f091a143c113804300fe18ba021c043003e103c74483f7007218c40808ca1194a31cc653410182aa1c4203fc01f01320fbc287823d063200e411386b50616099c080860104aa01fc654410180ae32ac03fc1b3254d010e00f840f1d1212342878319044e035c0a7807f008618ba03fc14f00aa035c00f840f07ee1234287823d063200e4318871100fe3292021c05501ae19047d78043025502661fb848d0a1e08f418c8039003e126425283e30132321c6598ca1012e103c0a780d700aa01fe3238df48087089c35a8601061a0c2c03f810104aa423c337804281330f8c0c9801f00720c6470c84a509321234287822701a6105c64f86f1012e0264318863517962f2464d8c890c8218bc38381550e921c8c7d785490a8e136c2cb85df0aba1bdc646c66f03a90f8e1f18c9f0136025c6464c9f8632105c00f8039047a38642878499094a1bc431a87070a8e15242ef80d3091a089c318862f0d6a0fbc186830b078216541338c9f199a330c1ab8cc6999b159406980550e46180410684db00fe040412a860d0b99327e6668d0f00aa095430046f1a0ea03bc0a38ccc87c7007c01c8319047a129424c83ef091a143c1138c871966328404b840f029e035c02a8647025605fc65786bd06161afc35d801107c604040888c9e8d7b0d5c707464787de1234113864720921af430586f1061609547074e199c2a385e70b81a90356321a70bcc8d0366329270ac3f70339383e1338ca89beb3ebc0e4819e9bd3141426183ef092e125485e927a991f05446474dc783b243da6dcc267192519263248c8a9a6f49241834cc583b204fa324c64919c600e46628ca2999306c48354cc5865a143c04b8453003e034c0d98d3720d6189434886b50c6a0c343888143028e132c24d849919920e046624d49828e1caa69ec49b02d2132a69bc1b301a60cb404b801f1a6e1c440a18d3d20d5350624d84c69a7b143c22982430c4a1ad4186837f0992) (ReplayFast.packedGroup 6 0x32cc20c803303ad444e04b832b22254eae2069026a7533d3c1a08ddaa74f10dc9d2c117239143be877841708323c629d1c50f0a2233b29d0ced102923d029cfcf43068237528a4cf191e220ce46e64e37a292337c71b8ca2a2934e7c8a48e34a73f046c08a8eb89d8337446eb82ab1b9938de08d8117196d32e62878548994f38dc67e8ca7022e32e271bcec11cde046471b4ec1822a046c760539d99c24e6e651814919794e6666d8eb5272f045472753959e3e3c441388cdaa7270dac1b888baa7233c7c66d82771e7d4e3e66d8f3f02323ad29c6c36517094e2e66d8e4f02363cfa9c4c9cd13920da44e2533fa67e0dac1b989de9aa305246a853878826101c74b5017a02e3f347ed831f1f89405e9c3831d066a405a9c3d0210652402a763c03f007a3b1a9c2c03f007a3aba8e2c411216d3b5e7a08ed11e863cfc6b08f1f23c2393c6ea8ef3080e035c2488029044610d48e280ee9c233b5c7084d0b9a06342c9c1ccdf04f63c529c0d3811ca5342e13f8d0b19a54e0676a81491e9540ae76681491c8d40a672481491d9d3b5e8148ed7028a395276fcecb029e3c22738c14b20563b5a708cecb1e1205247224d779aee3b7c0a38e708d7b384422a86bca6ff17bc10c537d8bde13ea9bdcf3d1e220aac79451c3a38642429bcc22b04520a2a9bbc12f0402078a9bac6a30dc54dce211922ea6e3197c0db46058dfa181296dc3af079d3e762f4836925b63e729b7c19d07fa00727ffc06100393eee24e82d50541323664692ba8df308242b081950df219ac95d4da58a6e0dbc1d6914c9af7369415a8ffe8e7735ec7dd873b057a0ae47de536da5264bda9b5c0df01b605d29b0c1f726c132366468662a6d30edc1cc53558bd64d52551c07d00f62a8a67dccf919f54d9e29c85df019a484c94991d8a6234c4497b5365892a130a9b1c0d107a14d860f88b38a6bf1c5c2d85041a0820f3a650c5e90abe0da46504f8f8ac23e3a959c5e325654d760678e74a6b709c47f6535989662a4a9abc49122294d562ef8b6ea6a708040bd53518bd6085a981c44504d14be625991dc9fcf12cc3854f9387864c0a7c7c5eb25f1347e7e48d1f04e23f9a67ccf8f04f209fc67c4f8f9f2609ec67e4cfb9f463e3c13e8cfaa69f4d1c0924ec5886e3b129a6c17902fa08040a0452b8a4214aa9a5c0df01b605e29a4d34b267b4d2499e836911254d2e9a588eca67b0dcc9a44b6396c64cf41b58365168536a66d4844505152a661b9836915314d2e46b836711454d26467836b11392b0e2af8ac2a68f175c2e9933aa68b127415253438abe09341ae5341832a2c6299fc9ef06ce278a99ecb4b06c62d625b1cb63168a0dc45a8533ba206044299cc34d06aa147c2a9452b8a560d4299bc01302794cd68748552a667127c09d47d588aa4072187c3b9061d1f4e3ea87d308054cc62e985d924754cbe358867ca65b10f4242532b81ba0492975c3ad25d54ca61f883f709e11cb62f3853909661cb42bd5327893e41ea992c43d090513ae24a84c689cf13ac27353238a5a0d42990c5df0a6e15f2710ce21063a380a98fcdfd1c1609c464b5319a632291c5278365148914ae070822f0a56100a98ec1b11d350e260d58e60816316640588388a6374c6c538836714d54c6e1b9836b14cd4c6698c836b06c6298298cca5906e229aa98bc0df01ba062284ac0d10be2425298ac5e3262942561d781f7212a085298ac3af07914c4e29d853913b94c462e190f48d5f1abc8ba530fa1fe0e6a986cb95170214ec57746aba3361aac8ba530ba2ea2852984c08105a14c1e2a080aea60b165c0e951fda37247f43a042d1849a159c16852eb83ee4baa981c5971b014c061d8915d84660b1284dc1d90275379e2f483d0811345740444db78b2e178c84d4cb59bce36dc97f8ea2993b327465a52ff835606cc7324d818416159c6c081bc8d5b32c40d48cf285a31ab41684e118bda0f426dec5ed079136de6f38dbc9b2b38446db4d039b2a340a97ec43523914b9e01f92e724fd344e6948d13056a320283fc02519ca09dc01f907ea08341040445003833a07827f5d0031b560abc7eb4d239c2e348c687826d1a09385e70b8fb304ea3f3270bc27104f63faa64ec0e31c2e32740d38cf6a5f71b548cd4e8d805e03aa742d107031136de7428db70356396a745c05d00e939d62f48e8a972712ec5c946039cea3a3473c82ab1d3d040e21b81030c06118265ace1719694be610b92930afd33fe29c8cfe9a0734846858d029a0f3444695826f1a0d4bde2ef85390af94bd60df81c309114bce2598a50a5d3034497452f18cf219940de50b3807e42ca977c4b314394bb60598354a5a70b5402292d2946703441b992e88e5b28cc39652eba252424c8b852e98be2470c8b852e7a0ce012a972c4ef05e94b8e1dd82f4a5c32844531853914c14b7e1d4828f20014b762e985d90b1d3a2e1b98ca199420f4273bc5610afd39d67458e77056239d2745c2ad056e3a2a96dd11907a14b662598972a5af28f42598a4094671c3c27b4a2b945607dc0f48a32945728ac0f88a40a5ab016c03a528da51a0292802c5410a7629e26d7cfdb200a0abc6d752d3831213c2968c96f097627d2967c2d5214944c60d59130a59b0c642aa52a780564a9a903cfcb240d35262078d48a0e306c483843e38bbe0f8a744c40f1d11)) (q (ReplayFast.packedGroup 6 0x10dc230467185a60a92335c6671c4e3f34195900a8ccf388419b83211f89197626e93088c4f00e4a15460d81ae015430045198a0a13220eac3572441074e2f284b527de029a0ddc097065a06de287830c818f109491540bf85e2377c17940ad881a046c67291c71f0d02a60ca85610b2e177c29c81bb28c602fc32e87250e6e08540db81b525ee15ec2da85b3005e034c1998407073a519c33881d503a6031406380a9015a12440a492bb0df2199c33584f5086651a422d811b022e027c31286270d9a0ebc1bb87e30c5e180428c83570c191f8e43288790fc6080c05c4865a39e2194173887ea8d300bc075863721b6027aa33c1950cca4aeaa32c5fb0a1502fe0ca80bea8c7198495d5371a6e219c2849d3ed21264dfa36bc3b701710e9e1d387448d8b1b5c36254618a9e1534201545f8882098aa2ec3f70ab14d463478256a53716d48d4935085375154201829b07314826904802f2535516e2d181e0a8b331941958c48a8af10a41215441845a108ca204b7d96fa2e02a22cc690672300aa21d44328895136a268c42a7cf4f9c20154558b36167c2015453a49209628a8c41522a151462598c48a89f00d4832544d86623112a25d42f286d512631c86d2a88f2f6c19c8bcaa88b300419c8c66a8870cc419f8bfea8831264201543f8c7250ea249c3c5078201642498298a87b0f041e183bf176950ee0d99104a8730cd419d8c66a2a30ca411c9151286f0f041e1850f060d50d618f8c42a8670ddc01f86cb0d1e0962a18c3c3077e0c841bb9429285f1ad4365437da4660df4a16c6cf0d2950ae2168246a4670f141e19232a8530f041e180970611509e01f8258a84b1a6434786390df6339425b927ea0a300e482844bd8b5a103c25e504d810241328cac4bf2329508e24d84ca98eb017c63a542185ca507431e4ee388e211a42014ee1802a006403a4ddf837e50826dacdb5036606a46ef4cc19dc23b8c13b8cc0a84313942fd9413226e433ca0d941f82d20632a0ec44d04c5506e2fd9413226e504664f9410a833294450691c18a72293a72cc1dd238136d66da81ab1cb1505e1f783e7090d50561368cd4a61b17ec8f748f7809223da90dd30d260e2b9429c8b7e99cf105c90d48f799de33a41368ce68a77505446488f70a7620caa0ad307118a14e440e54138c0e18f2a08d0a30c794c1e29b9306a81f3d1c79582b51ac5148e29385230bb550362c59142a81710941235409808a0632a03c34522fd5016091863aa8070ab479854018a3a146c2ed53ff855e35a29fec58b0aa94fee7a793f985763c629fbc42b0ab14fd684c85a1094a078a862c0cd03f2085a1d6c5e3075a15042cb90c50791455e04091568e67137407f8732a7e7106c24051c381a2470a9f8c56b0ad2100a84ec5ef0d0243f484e53ef8b8a16ca8f9c4d509f5023e06691f3011d4fb62f691ec853b0a7416c53eb80c602d22bcc5e723da1b9437387290e1e15e49f4c5c909f94f9e00c82a680a303940af404f80a2000402753e5a706336c79f827d1e214f8e29d853715dd4e0e9c1827f04f2334a9f0c4490bb54f7e2fe91ee93b74c4c4ed4b4195922d029adcfcf26b63492957d167031e13bc95749db815e276c2a089f6a7bb11544ca53db819a45ea92ac35524aa0d328a0c0cd042d2d065a681e91681413626e913f2282061232bc3c5041a137432b818481db47cc046409d805e03b4826809ca73f0fc4240514989ae1bca81ad035229228440f48a2ca29307d40f58acaa06b28e481a8ad69c7b38f49cf9148a7b34f549ebca0d146a07dc52853d5a7aa2b4c0fc8aeea7ab07d40fd8b4ca7a70d8c4624dbd9b7a3c4c7a483411bad4f461f283ef09894dbe070936ea52b282494a8a1ca79f3cdc78a832b1bb14f367898f350656375a9e5c4a10541323624b84c4817f02fc64641bb8cf219940dd53c999ba0ac466b53c78bae173c28546bd8bce1af29e2c5cf0baa163a9e1c749227e45063588654814f17bc8a040a1814e001405046f795fa2b5c49786f715e14f0620d83ef092e42f424153bf851e13542f084b30752165427b87130ce61ac41c593bd818a0b3a9ddd01f04ee3fb29dcc42509854ede2f685e316e14e361a081d6a71335940a38ed4a6ab3c546b282af1e594b1601192c4a0e3103c8384e8980523a228e2c4a723894cfe2f49354a33313748cc52c3804e4b0a882c02522094a1e2099286861f166c18752cf889a043281fc49d259d18ae04b862a9bd3106c6f44da9a6f236a25c3d03f271a2e3c1b08b86a0774cfc9c442d785ae4aba81cc5e9079935de69c8d769c7f40e471f903b028e359a9c6d03f06de4e32892c43d083e121281fcb7b16fe0da45bb4e3da2920cd419b8ddc9a7f234c47082fb118534e669c8d3e9a9f12741504d3982ae05340a98d389a7f38f469f81491a9d38f60aa8e3c9c4740fc8928337063a388a9dace4f1e7e045c75a51338836131a774c41500620d04899854a9b7b36f46ee833b1b9936f619f833d1e31350e6a18ee8998b17b46628dbc888f111c08651618bda458427d53b3868a33d2659ccb326fd4ec621e842109094ebe51a874714954eb64d88747139138fe81c8149207535466a88f4a9c7b053c0ab8e3c9aa3338408d8e549a87354471f814f1a853ba67748da3028e3a628bdccb322f545a613e82711fe932ce8b4937c83af) (ReplayFast.packedGroup 6 0x17c6778edb007e035c9ab46718a1e10d420783570aea0c2c35b86b50dfa1c64699454b8ce2522465f828919e509062468291036e0d1400480130632034c0aa81b30202090431886350e0e152c39586708a97088c21a82730a963dc2652c291036e0d1418c8e5f1cc232fc6524241891a0a440db83450012004c18c80d30366040431886350c661c1c37e8241284a19c68278f748483103c11184350a9609047b8454b881e143c9358cb8891b0a440db834506960c647be8f77197e33da0dbc00900260a4415e81b71f0610a41a4824719e23de47a88f72836f0af40db8cf0848315d42a541b7857a0a4418c9487057a002400980290c4e10b414486711ef10026148831900520ad415e81b707de0f9c0048241068a0d247b58f831ef212347b094531bea398a246c285253d09067788009036e12341488029056a0af4113809719d6090401f8f6f0c4e52247bc8f69080e10d41a584a51efa3b6c28780d700aa44527b7c29106320af47bc8e61069650947be424199d63d7c0db82bd056a0a446758f6f254a09027b7c3ef1a2e0a1413182d31ed133ae00481b707de0a4418c82b5057a33ac7a88cbf1a2e098c1698f6b06963dba65fc097005200fc13a8cbe9ea3025c18c802904d60a1468b803f197f0d5c65f83dd292e097268bcf6106963d92675c097036e0a4418c82b50a1e3d441208eef197f025c014835729260c2a120c3ef050a189c94f8e5c80130a4415e81b707ce33c41a2834b091a0c6415a8ced19d633dc6778227012e010c252840f0a1e091c0048cbf051233a406b8cf306ae10d48df41b785220af40db824119e20d146764241836e0a4412083451de1090615e82b5036e090414883191ed63dcc15283491a2e0b4c7bc8f6120ea521e731945383660404924c63721b6028283ac0291beb189c01c82890ce33dfc6fa9246836f0a4418c82b5057a025c0db8f6b054e0a941bf82c705a633c47b08f79007e09d41ab9452836f025c1488319056a0d2c338826b036e0a241428cf719de33ac6798ce90a1e0a9421a8357058e41d418541b78ce209ac148834b012e0c6415a82bd292a00fca4c850f290e3da4a4482a7054a10d41bf82c704b649240db5487812e0d5ca43830b24924882a4ac671050a0a4418c834b012e00a415a8f5b1eca0a9c1bf81b72927524c35f467185220c641a586270482091c0219495056a526c9528f6f0ce23d92a4dce5d0ce2396aa4ac097056a00fca4c94251cba52547305499807e3dbc7be9495854e0a941ab827506fe0b1ca29d45306110906148822907da090400e54819ed64a847b05425812e3d42953cf6f0a1e05542ba81b319cd41d683a86b69ea306cc9534d179ede4b047c14291a9025254148826b284a345c67a8289050a3d447ba8e65012e4a9c65a9491885215627a8c0291ea239847b894911ebd3d460148f511cb6397c1ab9221012e525e34c94938c5a027a148cd1719ea129c03191530486515c12282911ee2397ca498f74a92b509487f549384fe3d42a47c28922a5522e1428f60a903509415a82bd2902522c68b8cf5005239847b880d302aa089c04b832d1efa515ca44828519ca523c7af549181a605546728227012e523e01f907f0c620194300548b9ed2520c7bc5481a84a345c0148339064243fc67a8e5f1eee0554a2b826b05120a147ba8f5d19ca046c83e54259a2e33d415a82bd07ee0fa41248243002609aca45948106720c84142948f05120a9ca128f7f071a3dd2a47cf670a3e3dbaa12c3f7054a0a9c16394250a3e0e347c15425880e397c7ae811b284a418aa45c2b529165222a46c68f20c5522e203826b050a3d7c7308f6902360a94a1282c720c552261448f7aa9030fa4124801304860fdc2868d17056a0af4a40948784d60a241428f7f1eda3d8c96082a5054e00fc7ba82c706fe025c1ab94530619520668b83e9048609ac124801307ee143467a82b5057a3d447318e5d054e0a141bf8e5b29024b0472f5481812e0c3492481d49ea300a40aa8ce5023618dc86d8617009a002c04f4d1799ea0ad415e948104d63d446788ceb05120a146798ce919de10d468b84290182004ca428ced012e0d5c2ac850d07ee0c2c15286b7058e41d682982569a2f32942098c9d19ee41d42ba86350c661c1c37e854b9a2e152a7a8ccf119d63d44677832119da521628f9483871a0c52a40c243048a0f9c6788ceb0026114c9608cec9ea333dc19c8cee9bd737ac0d381ad1ea137ae6fb81a11bd545ce8b9808aa8bb0f9ca2e4cf999f2340a83fc11b20fd43868708552a8ff0d2c2aa547d817248b405a547b88361414261547987e20fa424351018bc24402a3bc3e9098551d621184c6a8e70d54960835081830d2c048c4290491022e04580c101214fa62f386790cf61ca438793e90afd51c619983311bb951be03e920c905f0e8414783cf105e0e2a82ec2ad20b951b60d58e56a8d70f941f88558a8d307c4054546789320a9aa31c3fb07da132a6a9cd47028a354aa15c3f507da12027acce27269538160718db51eb2069c70253ef8822102c20a90269b3f0c7419a8d9ea613482c95dd1a90425475e25b84bb1765471e8eb8a7509762f12805c3ef07ce120a7e6c3f307d6120a7c3c3f507da120a713c3fb07da130a710c3f907d6130a43fc3e504cd21e61f783e70901219688e850a8fc7)))) (q (q (q (ReplayFast.packedGroup 6 0x212c2cb81f121e914be2658e3e89f708a46c2822d1b2e08bc6d188bf051e22aa054c0a90f0617f41f5801b07f2005c86784fb0eb2156c05984cb027e411c71f44fb81524f7c3c140a99f2a1dcc1e2839d07fa1d8c10584fb0f1617a42b080a90f0e13542cc86e10de61644297876703fe400a2ccc5e907920da43bd452f845a08bc2c8859907361dfa054c5fb0ab60874054878e89f70704200863d03820fac00b90650bee0fac00d83f923de156c10e8759098a04fc0598e3e8153079c3b1876701521d7a164c2c9015513662658328859f3cbc7a382ab1e2d0b2616482ce870308a4116822f1b7a3cc47a48f3b070222fa194d137024218f2167c3eb00360fe400b807509963dba164c203219e4c347d542c3851e208a055c2c3015621ec7ae84fa858702ac43d8f9510d613ec114822b045a401c1dd82e710ea21bc433828f046f08cc7d6824d10e102ae3b58f9510d60ff41f58229045608b411780cf204a0e740558875232e214411b88890bc6165c1e786e30e2e0b3c16482c3110a0ee443785510a6e16c41568fb485873e541e384fb058611e417842c389f640941ce876b019e22242f183cf0dc61c5c117822d015621d48cb82c310a10b3e812839d0ed63e5443580cf1112178c1e786e30e2e1b84117822d015621d48cb885109f601f41e292b324223ea44428871049a219c23c82c38be60b0c25391368587165c2db824f83e2205211bc2370bc6222211bc76b1f2a21ac812839d00fa033c2df82370586129c16080ab10ea13ec1e790410dc21aa495682cf04e217244338889045e08b41ce83b9073621bc2e7913708a211e482f8884846f3e54435876b00fa033c812839d0b7e02ac43a84fb0ea208a4116822f07720e6c444886f0b22178c1e786e10dc61aa438b92ad059e10e426c823705763c3a11bc4f3043e08b411782bf0b6208cc11b83290a6e14bc3178ff90df6141422e8ff6815740941ce876b019e0f1c7ca886b00fa1d4410f837f051e3f4c25385bf05860afc032806711120ef42f191f10b2a0c6437086e3105e1aa436a871701564ab416783850b6210e426c850f082a183c345860b049e08e22dfc6a10d4a1aa437385bf059d3f4e7ca886b051e40941ce876b019e0f1c27d8fd305e2413c1e786e10dc640c435187d1207a2222827c5dd0bd244dc23c8884a0633e5443586d52336214409793529fa71dac06784fb0036005c03a8fd3282644da812cf9510d608b41ca887507420a3c7954ff186d221c27e9c3a11f2a21ac2ee85cf079e4ddc37092fb10a13f26114822b1fe209c47e94d05872a21d23d3c36710e113ee7ca82f31f5634143d38f9510d6220426a876b1f92409438984fb09662222812c07d0d6245dc1478875200f0edc1ca4fc98bce221423f93788d7b0dcc35e4d059f2a21ac3b58fc9110222242f08229045a38842598d051a2a47cc1578fcd8e2618840454fc9910222243b581131f2a21ac114822b0092219c7d5828b08a23f349df85f5161221d27d5cf9505e93ea62af88709f2b13bc7ca4fa190a216548cb88749f2b08ac11682d89ee73dd47b98f91045208bc7bc4f9187fa0fac2ac4f83845608b427182d89ef3401c7e4832920353dd61b68363119d3dce1ca83ab074a23727b7c229045a1cea30dc74d0c361d227b6d031043939a640e83fd07d615644648395117e39a40fb886f236e0ea471088c3038612cc29d90249cd30ff41f585591cd223048fa853b1f4139a61fe83eb0ab223241ca88bf045208b41d18fab0a7639a47c88fa89cd3178c1d18595094e16dc3a1867f22e2070c4374deb87ca0fc423488649b8312cc8b04db39b6606bc6f54db39cd237040d28db29cd3068c0d88e689ed7176c1c98f609ed30b4c6424f618a460c527aec5f907a93d4610080b49de3269ca3489ce9ddf07b49054edb894607740a04e7b875e0eac4ee4db587260d4a675cdb519d539c624a84970bb5398e1f292749bdb10646f64de59c5236ec0d48de49cc33f2c201849b031939761f3926e9c0b396410d85da9bef0d849754ded8066467411c4ae195c238146f683351bed381619b83391f2937d68e8804482db05b49764da39b460c746ce462b827a04e425181e088931124134413387ee04ca096c3210c5500360e5800d0259379e20c908e88a7091422982429a6f033c6f34d33a1a6028268bc1e71ce243ca39ac7351caa05446b34cf19df6069c6ee4ceb9c0a39ea65fcf4f1ad2053c76c418b8b420792099c133031532960f88195235e47a458c4305807e089c3478601060a488263ecd3724411bbe1908cbe8ce30d1ca424291854e0a4463e454b89420e44153448d85a65072148cc7522b20a8a120c3f107d212020dbc3912795002615d8eed00123722007c357086a088c2ba831f0a1e19c4007800b04ba1a5434790530e0e1bec3778db90a85035e95082d3048e004c929826280130ad4004801301ae06dc1208247083e3d8c9508f6c84830a241428f62836f035c0db82851ddd06de15e82b50522002400980d7036e0c640148627048e10a412092a10632345c7af8e5b1b2a15d4287815519cd09060148f69254e39720dbc1b7048e52041a28f5d25423d9a0dbc1b7068a522a0dbc2851eb9035e004801305220c6401482b5036e0d142468241194a189c2a58ef1086a09ac207822300a6025c28786711ed2) (ReplayFast.packedGroup 6 0x1d9c3b988bf11c21dee2598401202d1dce114822f051e22ac45a82fb096636743b5c2af1f891d9e114822d045e1d8c2598d3f1b220aec7db4763845608b41178ff906ae3f7a3afc2e90eed1abe114822d045e1abc7fd46a1845208ac18e831f06ae3ed2307c229045e367c6be831f1b0d0e2e115822f1bde0d5c6f84387870e183c1c546679f6e0d5c7d64663845608b41178e7d06ae3a1a307c2af0c1708a4115822f1f1a0d5c7c4438b845608bc6b983571ae90e1e115822d045e3e5c1ab8f9a85970e2c1c385c506ae0b2a2fbc60b0bee0ff41f58663117615640ce860f0cce06cc35047538aa64442331c3fd07d644442a986630386079c00d83b9119620fc58c86610cea45c41dd88dc8cc7182c888852d07fa0fac2a981e70386006c3a9875911b2198c58c4759873a191c3a8873d0cca2c641dd88ce8ea7213432383bb1085198e1ce86630cc21c5c33a91710ea20eec47847518b2a17942da46af855e3f1a350c22b045e3ddc1ab8f648ccf08ac1178e5f06ae396a307c22b045e378c1ab8de08c170ff40ce8229045a08bc410860b06ae3d546b682af1ecd182e114822b045a3d6c7a982af1ad517de114822f1c460c647c8452f8a5e393a29dd3a11c9d14be76881471ac113ee0d781ad1c5113660e1801a849f3ff41278fb9056a35fa200c3fd07d60d4e2a991f70ab1093e156824e8587222c178828f200e2252127c2bb1b25087e12783fd07d6087c1148017045608b41178cdb1e223ccc9ca8f1f1e5200fc01387530586044c1a98e4f1076411c40b819d1de6026c0ca923f0286190430090e500ae3b440b18d6086a7093c114822b272a205c1a983819de6069c6ea435387fa0672161c3f30f560b0c9cb90a31d690b0e1f5801720c9093e115822905160fe4127947b1e81093e114822d02833c441568f28827f41e411c40ab87421aaa00dc889027e006c0a080ab077221bc2a088148157050409f801b0a5a02ac114822f046f0d441de4141846e100409fc0ab10f60e741d18d04803708dc25380ab10f6178c05487f706a621bc00d83951ede21d4031824f0ed6033c95183cf11021b843548f7310ce45d416e886a80370d4c055887b0bc604fc116822f00361dac06783cf0dc61c5c2da82c30779006e11b801b0966220200dc24f06a608dc25380ab10f6178c09f80a900360fe4116822f077a12ec8cb87d107020504371817b0e2e079c2da4353846e02a43fb84d9077221d4259888106a61dac172886b0d5e0e021a9c23709b212cc44083b910ea02ac43d85e301521fdc0678353079d136611b8401894e02ac43d85e301521fdc114822b072a3dbc43a8063049e1dac06792a3079e220437086a922ea21ac16e88670f4e347a127c23700e212ec3e84237846e220405487f7049e0e5443a838106a71b8435491751f0621aa127c0ab049e0dfc1de823711020d4c1c0c0ab10f60ebc2f19315079e1e9c067886705d61daa1a9c0ab10f60ebc2f1813f045208bc3718717264616c2127c0ab10f60ebc09f822d045e21d48cb885106a6093c3854353815621ec1d782371102178c09f80cf0ed60bac43387a707921b8c38b85b7045e08b4161d197049e214211bc4f31c4202ac43d8237073a02a43fb84d7045208ac116822f198a376c7928f2f1a463ce47f8866706f60d5c04b8cab0d9508de27980ab10f60e5443a83a31c423d1a055d00710ea08dc1dd886f05860b84435828f05ce02aa161c2370776220471084b310de0ff41f58229045e156480b42379eba220471084b31ede018c8038875075202a43fb822d20020a3c43582e105c60b6c440876b10ce178490a8fc91f9904fe116822f0b2e3e82055c86b045208ac116823710cd02a605491a5015202ac3e88f9510d60fac00d83f9045208ac116822f0586456c09f919710ea0a3c44484cb09760bac7ef8fbd10ce09c468a42c39f2a02a4055886b11020b0c3e883eb07f208b41178889098a12d47848f2f03e621448cb828f10e90b260728e548587079c05480ab0fa23e54435801b07f208b411782c3027e465c43a88890b2a0b24176887b09760ea414785e323f90b2605480ab11121f447ca886b07d60fe444084c5096a46b411692de85870ff40c685d71c3202a410280ab87fa0fac00d8229045e02ac1ca91a523d610040e0855306a614ec1c040ab87fa006c1fc819d234a16fc09f818d0ba646b410e40a99f2a02ac164839d015214bc26c84fb103220ac26a860b0f320b0c389860f27be47bc41385f70de2115c057460f9056206426a87c7253a20ca161c07d073a1ba4358914722ee209c1db82c28c1702a427d882b1f2a0e741fe83eb07f207044198553015e158430587c7098a12d47a792e30a75182e2f08f95103213541e280c327be204441392110dc2451a2dfc1ff1ed913ee7d580a91f2a0ff41f5801b002e0edc1dd93df0ab2388403a85bf0c16232446184b500d213ea305c5bf1c4208a4116860b11ea150425d8dae8c1712dc114822f202d16fe7108229045e1fb43f387db0b3312cc80b44d98bf60fac1fc930d0c7a1364200452f81560b24054839d07d6006c1fc80170b3202cc0ff8203027e411c29787ca8b330fac00b8599208e1f2c1fe83eb109a20340fd81c3037e154c425879d0a72039473945998186087440685f727be4c344218847228e1b8c38b884d106a)) (q (ReplayFast.packedGroup 6 0x452c89442cb9b5e36647df82b51b0d0b0e11786c5074d09360678d3700d224d2117c2fb06b508b622d935c8457102c9448435224508a6271850a843f07fc0ef41cd83ee45c20adc6b10ce60a3c9de90ba802f005c10f40a9a6be1b8a00dce1d1bfe0c847e14017803602a400b91f502b6233c1ca88cb11760e7c166415b802e47d41ca8229045e056c1b08e1d11ba0bec6fd83331f85056e054801723ea23041b3888f059602a400b8395117e47d446086af0746070c0ad401b8152005c2cc84d9070e07344608e690ebe473c17381e71192006c16d88c3019a22ac25984d522f507361fe83eb045208bc2a88e228153005c114822f0699022618d8dfa802f0224054933d26920e14161822b049a22747ba88c1104e070c00d80b30772444442188f10c1e237429687590c160e2c00b826d034e39aa054c089049a08b41c288e9015223b41b286f1118102a63b580a907864de422888430386159c00d85ef09fa41a438687150b22199433f8b190426064c0e681e703c22172126c24d073a0b360e18747003509361c286f1070d08b6044838505860e7405991b700360bac1fe83f326f2142416e847d08f2140ca09856d0bb61d1c2c8878311e2210c45887bb11da2a8c40285df0ace03fc32b408987f20b9c1fc82e1070a401c3cc80890efe08b44454089870a0d8c1fc82ed05c20b0c03180b30776401c8db87990f4e1ddc00d828f00fa09340668667059a09ec04443f98bee0fe41c283fd07d608a411783bb0aa21004711888e8bef17dc1fc838507fa0fac114822f077615447108e23118623242598763051e0b6c3d345f787f20e141dd900711c60d9445f44d98802228c1b2888e88030dac9e943f987760e141fc90070f3210041b1822d0f391006710838507f208ac46188c9111e12cc3b3826d1e490fe61c282c300c6401c16d83f9118623243af87a709aa01f40e1801b019a44021fcce21045208bc335876f045a239425988e0845b08b411782fb051e199c19b8e12870b0fe4200801b119e0e140e186f0870b070c1c2440187f2233c410839d0e6e23621fcc229045e0eec2008e231175026e1bd83570136145ca17830a870f0d841b488c4870b22ec1b788d685871364161801787d6005c0e29064858713641f5801720ca0b0c1e384d92692048c9bc42c385860eec467831909b20fac1fc8753099605bc1c383850c1d0b0e2fb866309b20fac1fc82c30ea605bc26546639176198c4498229045608b4803877b11960b8411988ad051e3eb413a8d008cc722ec173877a8bef233c1fe83eb0ab22304114822f0d42449c79d44d98f0e13643a986630bee0fac1fc88430996209c0ca8f5110b91e1e26c87530bee0d9c3c3883b07d60fe426588171ea20654429478789b21d4c1f583f9098608a4115828b09b214143a940a9840e083405488048ee717bc27e476b89aa135c4588f951009198e26c866305ce38843a9c229045608bc3a9876b0cce0ad43b98d7c8ea708ac11787670ec60abc6ce83571b1d198e26c86630ea51dce1ab8d788edf22e425988b48ccf08a4115822d045e199a3b5c2bb055a1e3a3b3c229045608bc7e283571f651d4e3a982ed0ede0eec1b187768ea70eec80387870ea60d8c3c547539c421ddc46482e30ee61d9a331c4d9045208ac33190070ea61e741b187a705c21dac7108357077634fc464876709660abc7d947a7877622aa3b5c3bb1c4208a411788c911861d9c259876a8f3b1dfc44582e10f171e2c4534753a00e1e641f583f9045208bc3c7879d1afa1d4c156877f1116368c17084c28f3b1e3c1fc822904560bec1ab877f1af20ab413c8d8f28f636323a9c229045608bc6c5826d1af9198e803808309b217dc1fe83eb045208bc3cc828f0cc61e3c3ce87a70ea6223a3d3c22b045a0d8c1268e07034e20723cec2c7045208ac11683190efe09347d682f3057609e43b185051fb91e661dd87868f1f08ac116822f1b120d5c6c8477f8776223a26cc229045a08bc26c88bb0efe233c80388cb0ef60b8417388ad11260a3c1198fb7063e10047df477b91b208a411788d31c421dea3bfc4d90bee20f4116822f0efe465c42b819510411dfe1e383bc8ea7156471144d9873a0eec46c88cf0de2208426c873783ee44d2378c3fd07d61d4a2ccc8bb11b20ff41f58229045e235c2a8939306de224c46782e711a638842cc46af91e20d8446445f78bee02d2307c8ed11e2209c0fb84d8870b0ff41f5856f06d21d4c46042cb845208ac23c828a82b7006c2f880d106ce223c46190c30dc21b9c35486d5099a1c3c1c2815b115645e4165415b918608a41158f9505be1ffc3bb84d702b61bc21c2c28f11563e5416f87ff0eee485415a91b285870eec114822d045e0b0c464900706c6239445382fb05ce388416d88b9051e3edc6c882bb0ec50b0e1dd82c306ca0dac447900705ce22fc710876705b61dca161c3bb07fa0fac16188c50aa2183c35093070d5d0b0e1dd839d070e08a4116822f200e1dfc3c385950f1e0bb4170879906c60bec1618d91070a3edc0e186d505760cd400d87370bca16c23ccc1c3003607dc40e478fa00e1dfc3c38229045638843b387731f2a0b8c3c587771186223c3ff81c30bc212cc70b9215003643f4340478b9c4208a411783630ef6227a3c3c8bf06c622523bfd007045208bc17382db1c42) (ReplayFast.packedGroup 6 0x2036475836b11990b362f282cc8a570fa4295480b819a08623a2c5e50e891666198859890131794777477389ae1dca116c5610459201e0f38db2900b0344849480385d650823ffc3670cb91ff62f893628ff703349bf47f38be24eda1cac05b0729035e14280d68a570fc429547f186d64d0a3e9c3c31b011f468ac8e84875b0ffc87f910d11190d7e1af80bb01b603741fa83ad01660bac17287f104c638dc0a194630e7638f41aa888d118e12ec691473b87fe0fb42c585528c070ebc44343ad86be050c06d80df0eed0d7e1af87d10fd602ec07080db00320feca3183af05ca1fc41d687c5054a02cc6eb86030b6f069c77a43ad86be518c3f580bb03ce0ffc1f6801907f60fd43f882e50fae0a94200873b051e0bac17687df0fa61f8427e83b90f9a1f641b683ad0f890d7e17683fb00e20b9400c934b054a02ec1018201094e1fc41af839d03ce16dc477885b10ee179498445b7873a0b9405d81e70e8644d4427888710d2165c05585e30b6e21cc3a083b905d61ba4436886306da0f223f8c3ed002a0bac12347d185da1f823e5cd4d028a34ea3c3c0db2655032e0658654817702ec0a180db01be518c70847838cfa083403d80cd01951dfe1d787fe81771e0c07080df01761fac3bf81df0fa11dfe3bf80bb038a0ffc1f687c50aa61fc478540bb8f0e02ec418936b00c61e2c43081e90fee1fc4785835311dd02ee3c1878b017607dc3e540bba6d601c43c585e501b6037c0bb84a700c602ec3f887f30b2e4aec2d947f3a6d601c43c580630e8646343b247f181c2036c81740bb8e86203c05d875c8f0f1dfc3c381c50f06204c44383ff07da220c2a987f28fdf51a440947878f061f3c3c188870f161fbc427477f8f061fc43bf8887109e1e1c3f7c1f110251e1e06d87830fde1e8a3bfc7870fe21e0c3bf87eb0fa21ff23bfc0db01be05dc3bf80db01ba141471b47ef81ba3aac3f78e448f0f1fc43a1820d01c2037c3e087910f3e1fec2f287870eaa30947658eeb00f603343a281cf019619f23e8c7d10f9d20061dc80b68fff1d0c42d8781017701ec05d47fd8e86037475580ff0f911fee3e081ed0f3d1fe68e983ce8fef17c43a18071231a1e323bfc0db01be1dfa3fac67d0d6244fa3f8c0e101be077a3c1c783037e1fd43f887908feb0fb41fd91b70f0613143fa47e98f8a1fa4a3487cc8feb036c06f8e108fe714e478547f18e860ffc07080db07da03743f581c30fd2154c3e285390f9203fc75f8ec3034238e23f7c11519a11e6603187988fdb0ebc47947e781b6037471b477986b21de2180c3010f211f6e2f290c48fa307b43e6435387fe0fb41a947cb902620c40f6880e8f8f079c1ff83ed002a092418a8559221a22f445488c709aa43223e1d369076e173c1ea47bb8b2e0ea414791868e8b07b48a046c58d8a1d12161c56705851d0e98b87428f3b036c06f92611dc11d6e04a928c8e871d0c3e1875b100e12dc1fd83ed098e038406d8ddb1caa3be40d387ee8ef70fec1f684c701b6037c7708e3e8eb71e743bd87f50f761d6c40191350f4f0e7405b478f80320fec00a82e705c2502c152835e8eb71e3c3ad87430f861dec3fa880b161e01f417087fa8f1f1e9c3ce877b0fea1e3c89a47bb8f3a1d0c3bd87f51dc20bb440191350e863b84176878f10051eae06d80df1c7d1e763a187c30ef61fd40fa87ee8f33129c9a547438f321e744018743073a3d723cec7430f1f0ebc40547438f161fcc3cc877b0fea1e740f3880b0fde17943c7875b00e24d2c2538eef0e8619fc8b887a785da200a3c7c5970ef61fd42f280cd0f1e19dc38b90f50b6a20242a087fd23ee44d4401479d8f161fcc3cc877b0fea036c06f87870eb603343ce88030be20f3c371871702ee129c777880a8f3b005c3bd87f507fe0fb41fd83f5002a3d741dd83b70ffa0924405880127ce07b43ce82e70ff11e761198f8b05c20a3c3fd479990161e2c3f985970ef61fd40f688070bde036c3f787990f3a19dc38b8f5902e612cc2d98e550366376a3cec80b0fde1dec3fa9213019a1d6c0388f588f331dec3fa80db01be1e743cc92128f3b12cc3c587f30b2e1dec3fa81ed0bde19dc38b85b30b6e14e42a088090ffa47dc1d788028f3303343ad807102e91e3e3bd92130fe91e2e07080df0402077a3c3c07126d51dee3f881c310121dec3f987ef28d2202a3c1c0db01be46dc3bfce2702ed1dee07080df043d1ddea318e3e8b7b070c2aa45bb877602da2dcc5bb0b7a16e23b7c91312160da4487476b83c2077c251907a8ecf0d2c89647638a02141ca00475fa242496a3acce4f064239323a9c437081a045c23147378832102c729471581aa10dc6dc862e8c1300c430446af8d5e376a386cdd528e2375a378c7bd09661f02357cf4b1d76395477c811724451a8601880970c13182411c466796f22cf45c08b77194a2caa331cad3168a2c845a38b4d194a2cba324cae90e8e2b4a30fc5e50c3e084a307d02f1e15182e00b859d0b423b8a28bd3a319ee145c68e45f78352339a2ccc335063e3f0a18dc331065e0c6c7e344fd81c2037c26cc5a303c910066ae8f0f05763cba1fec5ef0c910fe620d84c287e7105411c43eb8be644da1e6c3ab0e8d0e9e2f9923a873f17c48e1439582ce3962117c567045d0e2e13e8ee4870f178c1e643859e8e417479542cd9dde))) (q (q (ReplayFast.packedGroup 6 0x1ac42c588648d6311e42e646738eaa1e8c29680bb03ce1f042f291410cee1c5c18084a70b6616542cb87b309fa1e7a180c7430176079c8c6806300f64d2c18046038c061cec05d81e70e8603843de87550f82135c3398791218212d43cf93db0b7e1e8a339c7550e861ef426b80bb03ce1bc49ed82030f45180e1ff83ed0b6f07142a943fb8176079c1f683fb0f1619cc2618f5900c61e742db86030efe1fda339c8e70f0204a443b465581b6037432a45b781c2036c6eb85b71ca1120606d83ed01ba0fd424081248cab162c092408d819e0232311c2a705b1186e2598cb28b9b0ffc1f6855281973aa471a81a91d7900663a180cb0032173430d80cf00f617b435986a90c461b84384808d079e0af490a461b8b9a032c30d88b722da00643a185ed0caa1c4c90a82b1056a4a8a32ac743116e033c03d8621011a17b437483cf056645b230dc0cb003217b41df874309ae02ec0f3820d0caa1dc430d913525d245c4068917b0b5219f433a86f30d621de48cc461b8c361da232ac0cb00321d0c328c4d7019e119a00cc7430196135c05d81e70b9a01ec328801910ee23bc9ed920d094e12d4031934b0fc1006632880cb0b9a00643a1807b09ae02ec0f388b7110e17bc9ed920d22820ad43fa401987f6032c00c82a50176195432887430b9a135c0f3812921921f0c439466f8e86135c05d81e71062204c25993da8cab194406585cd0f5613cc3bd46518196194405d874311de080c0ff889f0fc11946065801901760fec2fe82a521161f0c3e345cd81961e342e6861b81761d0c10181ff11461d5a2e6c7690bc21d0c26b85cd0cf61c3c259937c8b9b02ec0f3821282531d0c03d84d70176079c09443839bba37240d48db085973e1c3f34129a7b61e6490640cb859602ec3a180cb040607fc1c1878d0fd6218445b88ef025201a430d43838176032c0ff820305961d0c0f383830b9a22bc3f0885b104a04a43a486510cde4c140ca88408b9b02ec0ff82030b9a1f341ff801907f619542c8859510b20a941cc839b077243fa32ac0cf0176079c8b745cd819e02ec0f385970b9a45bc3eb45cd8b2e178c1df8743041a13742e686550dea1d2409487dd0ace1f222e6c5e3019e1ba496d43838176079c3a187710eae1d943ae81290e9219443379305032a1d82065c5cd059602ec0f3874301961dc43c08769078a13742f892e922e244d433e86750d6246643c683a30efa13f43b287792421032e065888711de22dc3a180bb03ce17c48c691710cfa1ac489a82b3227d032e0658841106e462405d40cb8176079c3a180cb10ee22bc2f283c509ba46348a0867d0cea19dc35890ab0e2e44fc3a487330f6e19cc42d820109fa1f8446d814f23720e0c3c14673a42215840e288ea819702ec0f380cb039f0ebc89a40cb819e02ec0f3874310d2032c427820109fa1f3c43991f123ba1b8437390ab099a1d240a7874c81971d0c06783bf00f6083407080dd01be1fbc44186730f4603fc3998ea71d52073c065467388f61e1a329c7eb0fd21f222e6c2cb0f0a1d0c45984dd078a239c05d820d11e6178c339887d040607fc3f2885f0b2e04a43a486550ca61ba435885cd23da46641ac88d08ce7239c05d81e70fda44d21a9c26d1b190b2e1f6801505960d4c33985f90e8a1d7417382470eda038406d8ceb0466422c3ba47458176080c06d83fb01ba1d143bb934b0f1e51ec092478f81b60fec06e87a328f638da3bbc5f9234e02ea3a2c5f901761d148d3934b07da0fec1fa801505ce51ec12382631a1622923a2c743019a0fec00c82a5017608040f385e5231a4504031867d0cee1ac438b874510aa4d2c2538809073a1e3a3a2c063017608049a584a70e8644fc2f280bb03ce45d4159920b230621642c893688ce70fec00c80bb0596080c15282010f0a22cc42f88f310fa1d1433e86730f861eec46f42cb81b6037c770877707f6006415282cb0eae1eae3eb87cf0fd61d0c05d81e70bca46348a0867d0cee1ac438b9175227e1f7c15a82b309fa20243e642cb9dc20fb400a85fd28c60d4c3d587eb0f8a0b2c8de824885970b2c84585410fb1228e8608764913f430442d489d8e861dec3f287cf09ae0ff244ccae715d20d845724895a52e163c4179132912711d423684029123178429c85b32352196a447c3af218522367cf82b11f4d222e02f84a5027922269b891ae910b033c6d24881a7064ba243dc0b510eb01ac037801c90e30ee405c486f80b649da436c05d006e01d4212849905ca131a000c0010016028a435d27904b5219e04b830c90cb0fd41f6848690bb174c00e92b50221215e852919690a7178425991b890a316541d186f30dc20e1a426c3b507a9119e1d78dc0809f013c30c870308cb119c1eb84649097008c0264445888a4f82362c6c5045d211e9b69212802f005c7304843802e37aa099c017026520fe00b9460907b005c9f3429b802e0a6a41dc01728a920d600b88649067005c9f8482f802e3b8a415c0172329209e00b8ffe89cf005c2734823802e4ac2410c017240d207600b8fca9033005c88e401d802e0072201c0170805056e1d484d5096617842ca815b0e8216c240bc1f1235d06360228d4f03190e3e293838f22552056a368e428e77036c06e873b1c6d204601785f78a2217da406c80d114222641b48890901b20341b9836711a9) (ReplayFast.packedGroup 6 0x224e0ec819f07ee4a3a2d0c5a10b3a224a469c05b264e3812468c9ab0b2e27c2467c4212161231e67588c7119b105420c91c51d49232e20e94010aa5232602e82d8918f36546758c9d216623166ca8ceb04e23272461d4010a460d42460c42121c522fe2ed87c7a11a1f1a45ec59d03c920ce419858e9177108c73884c49157128c45548b990660e9a45bc4230ec6156245ac4231cba1312459d40121a922c626f883f266122be64f84970996109c456c111024922ae0ee813a91532b7429c8b6c914f2d3456985391695221684582f486a722141a98d02914b213c07a48a3a55238da450c4e502fe1d0c2f988330bb522166bc8d8304ee31e23e3c59d0805170e74790d506a90e266f287c707123a6a1a9c27906a50f8e06788850b860f8a44fc957125e255449c94691275227614582dd220d221e2128d3c910700d496a48818a4643fa43ec44504c513b62768e01193209c470644ed89da09f41378c9289db324413b8df889d305fc3a184ed09d220fc96e48778942176a439c5830b12176a436c17f0e8604dc00e48698936100a431c5db03ca14942b648618ada176a42fc02708164b9a1c5ccc110be0e2c661485f84de09c4665485b9c2e340c69482731a1d216673884ca90ab016c3b58138909f0f9485148498896428a423d107051520de27292b5106d211684483bc9083048488b475d866e4b14304868d00161d72252d15905e90aa602d84a521ee215c154483984ee4b9a41bce8f05d601d2418c425099520a616c82f4902b00cc405c40d101501d601b8074901f00dc96a480ba4ae49fa3f7c7ef10291fde214834924491fd67828d611e863d047448f328fdf06cc67847eda0523c923f5ce511da605247a3455d882e00bc2ae47e9a85a0dd23f2c6cf06e91de63bc80ae8fc3088c1138f1c8fbf06cc7d247dd8a4a06723ecca6d14a2295c5028a730ffe28a23ebc83b07311f3e30585da87030e047274317a14213fc18b47cd86ae025c287924b0d611de63bc837306d62c123e4c5fb257d06be0d681af1bb91f1e6f281b3034e3df23e2d31b149e291c1b48a4a8f8721d404947bf884a005a3d9c1d921411eae13e811b1bcd1e7620490448f33050c828478f883249a23c6c41522791e2e0ff80b48f0f1e1c9798a4c8f1306cc9c64787896e2e4a3c2ce571e9a046c6714551854a0a8c25083968a3715443c2851b0a3a140c28485da8f0b4e7c2a8478380d600723c0c52322551dfe02e886d19091df607f904c801f09cc204800e8ef70fc41f484848ef32ba41b48ae68eef0d9c5d347758c661bf493f477386de0d94582477195f60da457b448387d2120a3b6c02523911da61b480ae8ecb009408a8fae8ec31054898475d8c32212a3abc16321b11d5600982a28e93143c719474587e2155a399d0490d611c4e13d8dec8e13009401e811500991bc622184848c2b09fc026809f8c2a027a359c0311a651ac61ab90808ce70dcc1b48b888cdf00bc9d2465986d62e9232ac0d106d2157c423465387ee0fa42634603884a131a2f0c9f10a7227ba165c03f0595173654d83af153d0fee1d78746830701f40c14391872236d2180c56706b50b2e1ab809706ee1b2c34786b524990036288840f0b5a12442a487190c82196400640cb883a162c917408f8b4646d40f0888b210a465a042c3af07522c3200cc0851062021400c8ee128c6036c06f8e3f0f89006600c808f01960b8404280bb03ce20940e782031025032e0428829010a1d0c06582cb0f8a430440742cb817607fc33740cb810a02ec101866e811f1d74042c01901761d0c06d80dd002a0214271808f01960c041fd88650a1638dc170940b0eaa1ea43df87b705960dcc12682030f210fee04282dd00310c06065808f010a17ec0e340cb8032021416e8085011e173400c83fb03860b8406586030bc2194c3d187b70be2141418046538e8603fc02488388bc31d0c3aa80ff0ec10fee04780850be6006427180db01ba005471b850b0f520b84a0587b703860b2e04780db01ba38dc05d81e711021e8a047c1c5010a036c06e808f08fa0492047c085037e02ec0f3874301b60fb406e80150596220c3c488a1019a01ec1fd821111d619f42f886212366023c89a92e904f60494123850509030af478b42cb837e02ec0f382cb0ed21db41fd8a330f010fee00c82e101090b2e1658085003206fc05d81e701b60374092845107f6218c0668f8f05c220321fdc4510ac24d741fd82e111dd0fee29c85df0af61cc433f880b05c221da165c085003206fc42480db01ba20dc09280bb03ce11f441c82e114662102094c5e109664852042c08507f604a416587548253036c06e8125010a1e1405d81e7037e1da432d867b0e1e04a43a143fb810a17343a18761019603fc0e28754825311443b94085810a19542e68129090201a405d820303fe194a094c0bb04063b82042c5cd0caa071c06d80dd0252180c09284510b9a0fec24080851eb22272240c0e101b634ec6aa81a91ad10fee00c8ee105b60fea094c5cd019604a42408655838a17340e180cb02531d0c03d80bb03ce195407f8837108a033426b81290c3a32cc906814f0f9119563a1807b0176079c3d187bd019a135c094861d196648340a787908197038406d80dd0195180e07080db193917361ff83ed0b9a19542a945cd8b9a070c30186730fce)) (q (ReplayFast.packedGroup 6 0x21ee05d887a82670f9c099452b87ee14aa410d3171041076e29481da9107058c4414a31806642e2517c38d068a0fa418a471587123b5a1f0c4070e290c161f0830483a707e40e945e78bce458a24ac4952781040e08c8102828f36c46e281471a6119be21b866e9453391c78b81551ab128966d88ddb02aa34c2358cebb1e4a1ac479c4a099b9a391c0d38eec93ff0d441aa83b9225526ae78c8e47036637324d0cf411e220aec6b0498b96de0ec45aa4957857e4dd41e749559af6408249ac8a916dd23d62ef929a90870e6c1a287d68097469402546598cb22eb23fec9a113e2264c4f7946913551f662f289348f8b2ae45418ab714fa51a454347c38bbe14e42bd47b78e761eda3bec3f709461dde08f85da8ccf48f4092465d99ba3adc08a8e50871f0db41b9877685db0e3c1aa42eb8cce2b92172c5e301520f3a07bc3af07562d6a055c1f712e5012e02580dd0f85023e2f98842809702ac025808f038606fc8db895d12e625c44af946903fe2582047c77d00960bb431e82e505d6023c5128a0114aa292c3e2865d14cd023e47a808f143e28fc5058a410ac20dcc98a911925ed023e47a87d912760dcc51987fd03ce07dc07b86e113f2283c04786a9261524ee84a80ae91eb294451a93d7039d1df6055804b05da071426ec96d12ba25cc84a896286bf28ac94a40f7945628740f68a08815702ac07b8113013102ae07b81130156233c04940ab85da02ac175804b0f8a4e6207bc0ab022603dca0d81c681ef03dc089810881ef044c71b80f70a02012c2eb85d305d6434431e82e51276290c4fe8a2101fe1df475d82ad1d5903de08980ab01ee51940e340f7822638dc07b80928157044c055835f08d2428a1afc0ab02260d7c223c4e5088d0d7e2f9850b06be044ca08435f82260424055c9550a06255485e804b05ca0bb40e1863d08f223d4089863b2732161423484710be60d7c05d87cf107613741b38a6514a628bc05589fe92ab18f417682e5009638dc17581c30be6044c07a8427278e24ec47ac8f51469076e0ed819e8c17076c945435f840a0d7c305493ba1a221f4685439187224b7249cc0ff140d23d652589fd1442290c84880ff11e924d6647821691e317ac10948ed91da23c4538836514cd23c6478836114d523b653088ed14b923d6856915691e7440c0864769942e1da450948f186de23b61b48a58872320fca2b42638bb63dac291839104c513765008a5509ba29cc51d8a0112da299c5128a310bca03fc7c948eb993e428a472c3132219195e040865691c709fc66a4865833a4b22025c04b0286217ea3187c290b726144c5899312ea02ac4c847ed9ad2395c0a38ed88fd742d466947839ab2391c0a38ecc8e8b104c7c2414b9aee354c0a581511c8110fe1f2874484c712842d2404f894604ea025c7830be615bc17582e50096050c27980830126436421f91370a1613849938447273a4e0471b82630fda09dc027443f90b6024c025814321b2451417282eb0f0611a47088263087e456c28185f30b1602cc71e87eb06aa2b943ee8a9716562dcc4e18ceb01fe0aac826485b8a06024c0a1878301be42f4251860b251d205696e850a901b10a4123438b938a270c1b089c886a70d4c1c5814f10b5200e09d813907ce41ba3c1c04b02861e0c86c80928f633c1c66881191d551eb668b8edf21e51e0e17682eb05ca012c04987ad0f62456c3c147b18f5a47fc049804b038e012c0a1941b11a646da3d6c04b05d6024c43288748f3740ac78b478380d601bc084801d1c6e1d0c3d6880d0f521e6c32e87b089633914783811b19a110fe3f68d23205609c49cd438f871e0d4208fc43f0ad9012e08f850505d6205431393e505d61e0c8db93d50095047e40a82eb0c4e012c3c191b7023e4f949ea411f823e12c4471881489630bac1728803009620540a18d1704c60f941f79337208d047e40a82eb0c4e012c3c191b7024623aa025c783009611ec7838815010613cc08982eb05ca189c77e840b0962047c7834839885a190a025c8150f06020c279811305d60b943138efd00963c1c205811f09633bfca0e8eab086e3344013827d007a4a0a08fc083022609bc42f8cd080971e0c40a82eb0c4e0b94041811308e611ac08f85050a0614241318efd1e12104466880271d5600f406a82211dfe236421d82710dbe012c2ed8613096218bc286856c902b1e0c089809311ca11ec092881511da13cc0418839236e0bac74788eb9a164f52472c2eb11ca024c40a8e8f024a0b94a0e8d0b11e21e0c47548f191ca04943c1808309e6044c41c88ed85d623b2477cdcb03663c2a476c2e52839205609280930f0602ec04184f302260bac1728e11283a016c41c8815006e007240acd0b102a394c6518e4910be391a40acd0b02a63c5c6708f4b102a3c9241cce451e0e334477f840d004a20e2475d1b727a923667848f01055a3bf23e5d1d50f9605440a58e3a8e6b1cd47228d5702aa3c22457c49709951e0e0e28093115e00d406d8782915f06fc46c814311ca04948ad88e90a0e22bc99d48e9a78e081481981e491cb11f4235927b08fa024c46c82ed00d601bc00e880d0a75238e01a814308e6411a470cecd1ab2053c78b48df8816101c78b48dd886210dc21a82631d5d236e0188db091b3037c3e140099aaa002477c48d78c0e063a46ad1cf2075) (q (ReplayFast.packedGroup 6 0x4b3a07fc13314b203fc0ce85be81ff04cc52c819f043a173c05d8d73037e0a2c31f82f523a20b4c4ff8a59094e43fc1cd83bd063603fc05b8171100d075e71a81d71d590e9600990648267129470f813302e6024c099816f094e37944e588ad1bd638dc1d248ad939604cc731816f1159272e6f2813302d238a2307c28b05b609a2099c13300e2024c099c4a50266183c05a817114a50e9648289b113960e944bc4a53824a38dc2538e3d14a625ec48489b3074a27626f2c4a505160b6c73182688c1f3794099c60f0266071c96e818e8c1f02ec6ff8133094a211c30781651c534564179460f82ea04bc52c8ac9033e33447838e450c1e046c4c44133817638a40928133084e130a714c0bb1bfe047405d8175026200ec00e4e219e3e3cfc0568cda9c3f296463c91f721a90c8e8ac8c75000d006e00d93cd1e660c8c7884e1d930e23f430e8974894b12940b581690169385e52c8e6308465104709d36505b137b67888ded1c9d381e039801c9c0b068c5d28e42939f02ec00e49c9939e26c41fd89c8894b1294700c173017637fe039806d003935ce52c8e631ae631e26fdca7b03d22a126fcd33b024937c68ac941d031137be69d8ded1ab12a8e6458cd3199e1d8467144a5894a05bc05a44a5828637bc5518113038a04942aa84a5247a0a2c90d8e571e3238f46f64def8076389c55181251bca456405b83b909b6209a551c17503ce389c25384a51bd638dc6f789b113962a8c4bc4def8076024c14582f505a6209a6f5ce630219379673181109aef39447a2811b19b9129604984a49ae71fbc86a484785b6211a5dec747130d2b0601d882686e30dc41b18bbc9547135c05346c595ae35cc066892e8c3f106c6bb4545882e1514077459983da187a294c92f15ae29ec57e83a5819a2b0219dc52903c50c964c18985131e26441d286c48637166418d8aa306760c92551c31b15463f3a659cad70e8e2bea2cccf790b323f5418e90109583135c659464f810a2c5a07fcac115f629ec4c68afd125e03fc2f6864e8cb319645c34de3819e468a24ac49507f119661c78658864b0c947e04d079a0e45a47da82771fb1367e41d839a93bf29145a189471702277c5b9422984520bc26c0c03d086e367a09ad10b026a36026f0c4bb0a91370644091969b03442c6c04db9819a46aa4cec99d134d27162f5918c933b26744e286c5138d36d64dc81f713e102ae6d2895d0156258a1c3ca41073e29ca054c5e301520e1a6d9c877213136be6ed8dc5029e34c26d2cda5137e07d44cc4da583f607e44c34da3930e26940f889be9b3f43ec2304d9da4c205e21c5c0af06ca263a1b6c36d071504d609a8402828305047a04773806a446a3b8c0af0ee61dc26ccd2d912dd35ee2128d7a9b2f31dc0218cd89b2710a46bd91ce9b230b641794ccb999638fa6c7c27f1afd2c3e1558f2e959f0b9c26449df80fa2c3a4e9cacf05b10db61b689df06c6275a1b6c36706da274a6c5c04b05e1362644584009b0f263c057836913251dc63b880ae9b0b32bc13b8e7e9b0346ec20141579e2e3bf40ab8d589aff3384651815518ed1f9634485750fc90396072875c83a7424433b871703a535f62148d7b8696090a6bcc4551e7d35de22084849aeb486c80d4d6d896e4b42044c095012e3dc200dce1d00360ccc0444d538b1250046b64b419aa6099a577cb7107462da2564cac916822bba6b9cafd07fa2b5a69ccd39202a0c847184d39863e0ce470f4a5d9d2236ec1968e9a947328e43a38a5c829734e40a5483d90ee20f41308d149adb16944394807900e183a6b5c9dd1366073c4eb4d538c8a11126a7c4ef2605206e1c1881a9a9b20ec1cb4d3f8cde3ab2699c3e5227134a66e58f0b03563baa691cded1b9932166428db09a3f372c77e8f0b0ec23baa4e6c99d1de2273268bc3b90541345643b82a09a1f261c1cf89929a0b4b04680c3f7290533de6ec8f4d03563bda647cdcf191e3c9a64ac35106aa51cc1c68c9499e337547a18aeb8366393a22dc0af08b6262422b8aea88b7116c9ee42a790ee0a9a5d2c1ad1749294e52c8a52890333c46ac84811e2533c667882b70572359a678cf4719d70aec6b14ccb808a1002662ce3f03b21cd25d2c1a71dd510065d28400998739146f68efc99830cdc18e8dd29927127425090bd20153246290855890ef127443b4ab782862ada36fd3450dbd29ae5358031005a34c2647c1b31c9132160d88e568e3b1d4c206871c91a7234c7294c79a8ba41da5d6d20302e923be4778e448947128c24f887291a737640d98f4c8fdf162446943838fde0e0a5d2cba5239a359a36fc6df0bb52e961568ba48b3f4d1415282a30b3e21ca5d3c54b0bb52e9615a8d589727456487b800694cf00cc5334b0d87de0f9c2424ab7911638fa241c3f109052a8e191900c85db0bb485e4a9f82ea126c1fc47598eb236c2543cdc306423aca541d4710e1a0ce47a44a7d892a44ca40ec81d031d29ae6ac80291b99299e0168d3a94cb1d847214a5987ee51da529c35506a20ed489548e586322392526cdd91ca6069c77b4a439956189251fcf1927fe3cc2469c5831ce220fa0b3c16711a51d7613d875c8f7f4c5c3df47cf8be61f3a3b6c11b0ed900360d2800c8d430cac3504017a62e005a51ac4b725dd20c624c883091631384458489382ce224a429c3a910a5) (ReplayFast.packedGroup 6 0x31d40bc40db81b6012c049806f00d600741fa83ff13fe13f484f87e727ca1ea416f8df289fb024c037806b003a036c43d80b324aa13f403881bf0409380e7eb8f571c06488c73c4df191be4fbc78a4d85835a4872412cdd904fa322a40fcc7f12b9204e6e58e451dfa1e3c77547c1915a1ef690f93e48f3f03fc2644743902620943a192e88f23340c06f87788d5b487c957866689f7067499487dc85db13ec39c41d38b160bb20d4c5d50b9e22ea06fc6ad0351036e049806f00d64dbc049806b00de074c00e887b01be0ffc059834f2256136406d4743815e207c1b4882481b71d0c06d80dd00e245140928e370f7a1e7c3c890c10f8129862048a6099df103420484071d4933a666f82751e451ab667486ad04ea39fa0d4cdf1035238b474b41a99b0a06a467782771ebd3a1656f874716251ab63568d2a9cff3a047fa81a91ec533a6139827f1b0a33a40d48d109c5b06a47bd4e0d88aa4fa219dc33b0339381e09686369b0b361413f8273195129862ba85428ed31da45304d09860a38ca63dc27304fe34240218c7a8e573fd47f18e0d0e563a02524d009203e38943958e968f6f0e0c3bc47a389d64f4470345b794920ea452841d383a610a4321809283a70d2c21481d305d202dc43a83ff0b6e1eda39dce9f1c5a069c7c041d3869610a429680b700e221d41ff873b0aa607140e187910f7a1e8c0e987c09cfb3c5c7a78ef90ec2376a6f3cf171bce3952739c9ed096627c2736c987226a264a675cf4719d63c4a735c1790026446a734ce6b06a239a428185090f0139ae1dc83549cd30b746f983f113fd398608c8f4c874725ac4b683a312e5194e32992969cb339646fc4e5b8e6e391c2068f149cb302bc72d85751cb1397e9c48e529cb7394c6f38f149cb33c646f38e56834306846e44529991614a46714e398706193a4c5cd311ad206ac6aa40f781ee262a588c3af16212e966e58ba51c89380675e8dc303563aa26fccf111bce393a663d4090221193e3278e471b9a3e14776464f9bce193c72b4a619416331c50b4a2d884642fc2a94a23944629845318a1128d228b26b9ca0b142e0fec50e4b9d859a2e742644c7f92c225cc4af946912e12e7628282cd193e0b746f94a65859a132245cc1191d65211663b81191a95193e6f38a651b610b3616681c511710b3616680ff2772397463f42cd8a02141c45c847d175a05bc17381bf0c9e15540b48143094e456c3ee88811bf2175471c838907563cf44228389059a380452e464f975a05bc45c817302d2141c100847d024a02dc1dc915b1bf219140884085810a193a565c3bf07860f145ce48b9975a006410188b91ae603a245cc8b9097e2eb410081730a022b2c45b8e41816e0ee46a948b980322eb410188b9038d38e61c1877098ff2eb4074821b038603fc9dc8a591cc631fa718c72b1e6d38a62c5913a913b22740924e218a0e14040e288b29c270ea45b34b1187422daa042c08507422c426dacdb513250e2e1c58adc95971d8c86a4a2b9c42393a039c06d00e6006400e46a58d4a1cfa4abc0cf12ad113e2ed844f107522e626084bf11710b3616683ab87562bec1d88b1687570eac1d78b00859b0b3457d4985930a26640f6898691cf185c005804c859b2c0456582cd15ad0b2e19082ca903b05844cb414da62e2072006c14d001907be0f78a2a811f0fd4047486981be21a2435c0190096239a3dec01900961ef242ec0dd10b921461e088509087088c435477d9076210a24fc49f0ef9146e20e851a912307dc448422b844608aa703c653191a17fc43049fb89a2134c31741f593f60e7c50041ef83ea07bc0fd8b3a9beb0c8ca2d8b929be709a414547098e123af26ddcdf5111531fe2b68e70975b443c00c8e07016913eea4686828717033c495432587160c920bac17509f64c746dd47df9a32010c63f43f98b8a029a0bacdf30fbe39b2074c0ff07f203a40ba842523ee090a294c1b3194505d617b80e987f22eb48fa83f9175a17d4135817502e605bc07f84250286129c9b28e6314b2384c10083b70776067ca4783831a5e14a47b0811101d1384e07f842526ca507c0ba4bad81fe031c709417587f22eb40ba91f4975b03fc2129365018e20a20bac0ff084a031c9b2817515da0eec4144a838c4e2eb20bac0ff084a031c0ba48798232370a386ca830e1a3d0c19f8f3c905320a417b43f987f2071a410c63f000e04221fcc0ff018e208407f8e2902de0494144887907f138a607f88211c5210940bac4c3093605d2714c171228a04920bac01902ea00e4413482181fe10947318a5910420442709c425050a384c17a4e1fa77203fa6f2cc8b1bb209dc6e747099b8606cc71a40e99c6e1d640748e010c6e2a1c69c8617274e1c246f24e019baa3d0c3958f329be34eec6924829850a20a26f5cf070aea3c2a6f2cce30aea337a575cf151bb23d343b08ef6958707f40cf461f95d6375207fc0ff115a2b0c07f826b0882187c9f94ac3a7ca03fa54fc21b0bfd187e07f826b038a187a529cdf1247922b69ca88ad04f650524e5c561158522b666982751e191bc609086f08267395c75e811519c503fe70080ff0266125219dc33b033504ce0498019026605a407f8123083648ac560413381fe048c54f40ff82664f7c099820301fd16fe2e2916081ff03fc038809301ff03fc17b44a59be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e498081e727d5019e00d88fd06ce033c41783cb0dca1b1c023c98f0602260a008c01b11fa0d9c067882f07961b94363898f002246444c14011931a0d0c05782f9131e0bec4c882ff04d608cc00d88fd06ce033c41783cb0dc61a8c372869b078e1e5c3c9825304a20b04032801100ce180414186fb08be13cc17b4011803623f4032898d05f2263c17d899105fe26642f18233078e1e5c3c98047002218442568957051a070c8cb809c858326644c6823322ba0b0425984bb051a26544ae9197261a02721a1c98d1c2a15bc4c68233003623f41b380cf105e0f2c37286c104d60d0c22985551f9d20be1d7899888b709ac84585f90912116c79f436786ce02bc1b5898e86cf0d9c4c68363131d0d9e8fb899306ce263a385c04b11fa01a441743738bf60dcc845899286e7012c47e899904d60dcc3858975049b0934417d30d12b91c2e1d7804b11fa033c1e385fb043a079c41784a705de1c2c8e88591255117462ea85d111e528fe2e887dc8bcf0a3c8b690a70bcd14de50885371439277e73a8e7f217e49c48bf82e1009628fc71e89de947f42fc938917f0836132c24c90cf0166486c51f4e7f838645fc73a804b05c2277c20d88af0a0221cc71e4e75a2fe14149c14e59859a132a646c94d12920da44a5478d86821e3245ac423191a13ac43988b49c1b05ac2644775881a046c67282770ee937d620687751d19362e206811b04ee35d601f8de6998f006c1664c9b8246446a642c2890c4d23be1c68c748d670cdc13d86b2835f23bc0d78c84970f126c8ad4a51a382294257bc491091e3b9a176cf4b19c20bb47924697a0c61a5c6724ac5a2e61fea49cc2d30515243600d82f48af717ac2bd4115807a04546f3490b9b7a38e2417c5fb226d1e4648c8a0d0092257236bc82f2789106e17884c886e301a449642f1809610945ce85070a02109c211841b07ca0bc43ee837127ca170e1c1898886e3428c71b42f1838a0bc4213841b024a044c0258425173a141c280842322ce342c2e1921b06e23d0a2e1c3190b8639621b8c04b084a2e74280842307ca0dc490d82e1198e28fa2e1c7dd07050bc61f48427033a108c17880b30706170a178c04b083610945ce8423236e1b5c02583e9084e106c092819d084a2e741f282f104ce37d408845c387ca106c2118507009610945ce842707d206741ea81c50b860eac3bc82670f2235d23a4c2270e91241e3f590ef07062a8c35990a8920b373c3508f1c9203141489948ff87aa17e417948fb8c8602da177cd8b05dd231670687fa90ef0a3c8b647ff81fa06023f8c2311589186e26a861a8edf0da469b46f5893251d2292c2012309127e662819a879327e449c895c85a302dc01b834c841b0bec4c740818096242c04082d10bf2083428542d18096245402580811226243c10694651206195447e4081a78e012c00c85f30a1644dc27188fb120e2454040890f0bc60b4448288b1121239ec1b083c90dca1b8436386a9227e45d4146890d07360be418088fe85a3012c27189070ffe23fa040c04b0be644dc47d850b09c6241c04084cf05ce47dc482890906c60b4447f420d8096139447d820d0ba6133c48a849f0096244c27189070dd21b243f8890505ce243c3b79314893f244c2af85df07861bd42cb8595120224342ad890311fa1954584890e871f1104143929e826b04d423d847d06e217e409185030a4614941b8915327fa0b84a2f910d071e0e0c57b413588f611f41b885f907aa04d4091915300960064239846b080615b424f887701662b021c7c0af118a2dfa09ac47b08fa0dc428185050bf211cc2358123071e2e1c46b813519352e1e0bb8e1126312bde572865986d62bda1c7c17d0e6a4c621b8c659170e0e3c1b84df9805603aa6f3c02524b101c60388ec51fd136661dc86448daf132428085071d1e0b8436b908b1ec244349f289de9b1f3bdc667811b1c8535b608d8c8a99d30b841324ba19a7631dc08d8d6487ff12ec1ff49cf9b1e4b2a4c2cd6d1b31238e6f388c7a7523c5a2f6c5e90bd921ee101817c90eb4fe46b441358176127c09a92628bdb17b453a48259c7a393c6ea8f43036637e240dc5c91ce91ebe20f82468f4715d45d0459d833606742ce8c9b03c51d0e43f82468aaf109407f43ff896e2dc21fac34504910c6e0078e4c81c333a413988e281b73c0c7828f091dfe3c1c0078f0a810720946e64071886a10ec764406f804200a4645406b881e101c7a6401b812601ac03789cf0106024c035806f0036012c00e8071038a50aa041c08310f601c604980710036233c035806f01b6012c059801d07ea038484f870d1035020e43d801b05be024c06d806f08ee09240df812308fe11bc089807100d6012c04181e701660074174936f04d20ffc3d190ff0aae1d0c18d88c6875b2bf42598b00813b26141d58e6c8037027404980711912036c43a91a100d601bc00e80dd017649f473f8e370166006c3d7409d81b621d404991a100d601bc00e87c107590226044809c90eb0b7c06d809300de21d41fa83ed049237ca743c1d9033539fe049812501ba21d2509c365142539e622282669c5b2d0c3a38b7a9c2b4c4c29b899890f3376443c8c8a9b7f4c1c8028a1c993741ec70a8854919b233485b47e7a5564162192c3251319084e97882128f53326c08d8dbe889f0e6c2eb844e89fb) (ReplayFast.packedGroup 6 0x8561de883b08020b5485e41c98706084a0ccc2890152066c2c68585038611440e2801b173a24348fb83d5076e3454188910d0dee0e0c3b9840083173bb46e681ab1e3102a6044801b0032161405485030f9d02a604486070386071408b94050316114400d8019033209ac23a85a108da42f426781c901521b148fb82f50512139c2958213a1de241c32740a98c0e045ca0281af07061c240ce8e87210a29f428683f703124ca416382db051214ac4d590ef01aa09ac9698287190602a4760804108761a844218af71e71083601b8e8a839302240cc818b051238f20ccc117003607140e180890c0e16342c29405031611443bd819d0706083446b90890f02084c0cc81c88427006c8fb82f6841b4cb489284051c7a1f044838e38839326345728afd125e2b5c53d80492139066618c91532219062e2c5808883070d2ca4840a9920a3c32050cabf16322b62044c0a90b12490c0508089022e070c0e28e37021e4e2c31f90a325520774070946b28fa0c6414593d9102502a60508089022e070c0e281c900364f1405487851c6e043c9c5810921464aa486b886d07e24f442fa83831b1e007c0c1831913fe066401b8a251ae5060e31f80e1113241cc40783ab1ae632cc19c8a2481534f140508089038a17cc45140a1822e070c0e280a08113045c0e181c50112028645280f521b2286c1f480b5278a4b74432818f132d022608b81c3038a006c04492dd0142067486b87dd07ee0fa42f985f5098a063c05488f912e625bc4b6865112b502a60559085093e1674059834f0e1a35aa050c089278a045c0e181c5015202ac05080fd25520e0c2ee8983130e084c4c74089822e070c0e2801b0a5a490c05580890316258c47c8973019a179410a86750cee42ac38b820d03ca21cc09384e509c6256c0c18966841b25cc2c885a30b6a0e748fa83a2831702240e28117248602848518c9f011d04de1d083a913e102260e281c3022e490c05585890112028431f90a32552043ca3581dd063251f467c88128113070c00d8117038a490c055858912ba02245d292a903ba043a08bc01b003237fc7a84089815602244af896312d223e44b9896f0ace03341e185e5042219d408b84cf0bae1bcc0f28595024e25ac30e813712b613a493e41379b76465a08bc873031e16448a4895a815307149e281e104020e0c4ae40a1814217cc0548117278a163c0f281e10ad227fc44391fe822f006c00c85f30286153c2a685831032423445f84cb011d02a605085f30286070c0e2863d0152222c08b8137031627544ee89d713662634323852d0705062e2f98143111604dc1de80b70e1a128c83d4137a32e370493e92dc822f07141738117070600460088988822f222c25188b728ae41ec20040a1838a070c6d2801b022e02844ec8995122227d44dd89e1070615046fb87db0b1227b433b83d5076e1c5c1ce875113d1045e0a183190992261435740a18036050c0e280190152028409b818f23a200742ec85d30bae353c96e81e124fa22ec08b80b7007628948f093450852273c2278143077a26141e38f3919c20b2c7924117a5ba49f40a1803701660aa46d491f506da4dea054c143003600640f281df117a13640c585d50b9e4f1444a85591c7e14ec9ce8405085202cc84c8ec10eba1e6a050c1c30036050c0e281271c3a0e0c1c084a320f651ac2c48583094614b409381c30036050c0e28da5016a02dc455839d10e622ec4e784cf09e2028432d8903136226fc4d9916505b626e2050c6750cee42ac38b91df1302432c48a409d8932180a044c20b040e287a033c02b022e1c72023d10d06a22dfa008c36704d600444c982c1131a08cc4cc898d0762011c1db899100ce515c1068fc10a3e0c52033c0891f9e114c0334089932226343ca853d260e17d404e898f05f63f0407c824314ba386c1f4819d0111027618a83f707d2148c41985032659019e7e7900d048646848bf8a2f12a9011e8fa8555260e406a008c367003623f4067882f07961b94363804700220c6414080a121b61c7c312801b11fa0d9c067882f07961b8c38b86e50d8e09ac17c8097050602744c789830606464412889990bc61654033852d0a8e0d4420290870c86079c05a40678f2e1e4c2ca8067015208d4935409d86ce006c47e882f00220a0404b83190142189435a80cf07961b9439485e9013a0c2c287825285070c6405086250d6a006c47e80cf1322416443388710a2a079c8a68998813b006c47e8367019e20bc1e586e50d8e157c1ae85e900220c6414080a10c4a1ad4394828320b24814137809c8507266400d88fd06ce033c41783cb0dca1b1c2af835d04a217a400882810632028434886890c4a1b8c35187290f2e1e4c1818283013a14d43178295095a0afa141d2890afd0a061608993050608c4140428386ce0a0a160c36723ee116a141cdfd04d6325c98f827d243e3892140c01b11fa0d9c067882f07961b8c35183c704d60bdc4cc8d0f0e164c3416284bb12b9094e289857c813b004418c80a10c4a025c1b3801b11fa20bc067899900ce14548a681e710e22644181898e80cf178c35a83cb0dca1a6c3cb879306160c342ca80a9229a12b425984b903ce265431791b70aca09444c38281040e10cc4284011803623f41b380cf105e0f2c37187170d462634033898f05fa2664008853d0972)) (q (ReplayFast.packedGroup 6 0x463c65a412d856a0e8c01b922d0c8609241fa826b050a0c640968e971d263a8c74083c9036202cc737412d8c860a1401b83f5004648b414b8fe91fc63fd41ef812d0e3e41c41e543df83620f2e9638f988753383c4254297a45a00dc1fa864304d6092418c8f37007e008c112809707520f2480f83cb0d1e1ad40dd8297051e18041ef825a87971c6483892c71f450f2604b802306ae290c05143a9812e00fc96380f902260ea41ab884b1956184a1d4d01f03623e8a1d1cd450c4e33d49d9826b050a0c646408d9b1a6a36846c68023012e0d5c65586131c1e49921b9c31f19710db619c8711036649221b3c27b0d410d7e0d9840f0a1e0cb40dd86bf0d6a18e438c8de10e210d7631b802f036604b21a1c1b3005e381c38842f189820bc2165c27505950c562ec8a3e861b17644e9424d803621ba116c4c10aad07f624e92d283bb112c2b641679c4e385a0a7c1e71c09037e56782e9059902662ca88f48103138c1774067862a0264a3284e109c609a403381bf088e03e471b80df0102070c9869465088e38dc2fd91370ab64ccc71f881e81030c5404c82e7037e02048ff85fb226e070c8db8167029e17ec2ad82e728ca133c3fe81dd134627dc4f18db7135d077602585fb0ab60b9c13580f900320774109823b03fa20d2109c7fd06d2267c4f29469135107f607c85fb0a7607f4874930d18fd07f61c4855b03350776279875f13b6155429d8ddd1fda407c6fa8e9a829f02bc4c989751b0e093206fc099037e0c54a32844700ce03e471b84e109c609a48ff93c70bf644dc0e191b703ba059c8d0864307d210a40ce8e19061a037c0a741dd813206fc18a9465088e019c07c8e3709c2138c13481c3236e03840fe898923c2127c1c18d93207503860709390829f0dcc0574067862a0264a3284e109c637cc13481bf088e17ec89b81c3236e13cc68581dd00ce050c0a78213264e3622109d46509c613cc10991550166235429d421394d6439c86e9385009a237c46e9280829f38dc8aa881d21ce437408c8845029e3a9a033c1fd1c6e45540338c7702170aec669406782160464033884483fb25940fe830c83bb3d2c6708ec71d76376c46f81190fc6075e833884a82774fec6b4410b9aca0aec78a4099a61a46dc0e181bf062a50140eb810b045a51e48a194170686140c0ee80b31b7a0d740cf813b01321e6c9ce821304f614ea1aec5fb0ab5077628191b7280a0c540e181bf021651e40eb94170bf638fc09d81dd0eed08b620f835f090e1f240ee835c82170a240df941302160b9c0eb91b7280a0d0c18a81c30bf6140c16e88cb1cd20eac66580b30cba361c79e41d783860d0c05791b703ce17ec0258a1d123208b41738a1707c628440eb84e50512232c73441d7845a0d0c8db81e7143a012c48c81c3015e0b9c50b83e304d650140df810b07920a240eb422d83860d0c0578a070ac228742ef804b123206fc4ae831528f228348a1822d142e377c08583c913f23af475d85a705c2195c507413b91ae04ea1afc41f090e447c3e4863d009e0d768a28e3e868706fc1a18421261a03d21a1c1c30bf6140c8db83432516076c0ec92bf10c50d0e0e185fb0a06232c1c14315a61a070c28085fb193e42fc17888af10c10c364e6898886073a3c07f4301860217a42f58b4886032e3c2f88b4a85ff3404918429ba12e0a6a17ec11b1ae90bee16992728583006c5ce42a99fc2346413b9008852b327c85f84cb10d2126452982d884a714bc72f85750fd9094615b8b0e83e709ac3218d0a83df09ac3e0400d9dee3d2c76a800d1e9906667288d6302aa3d1a0c3c01b05e5029e69c8a4880a7070c0cc81c50b1207bc0f981e704a2061c12980530502063c71b84cf09d227644ee89b30966029a140c0f902c21f44145405384a202dc05481c5033216240f981ef04a6061c00d82cd2452160c135805301f210ac140828b0a9a0ee441e840085073aec6a5806785763ab2029c1430ade38dc0bc84a324be149402980671d5238d46e192231d71019e69780d500ce394c6d88e431caa392c6518437012a101c112803d0c0a118a033c283081a019c08a8c768507376477b8f4b149a1d12129c63f016e0a2c954851d0305061e0cc81ef04a2006c16681c50b120c64140817928d6050c054922904d615bc129828308521fdc2ac87590a3a0aa4a008295030e23ca154c2a91bb2019c69842a9855219bc03381a71aa90aa679f83211e6d0a565438eb4850709ac8518a091b9a391c69f8f14850303e4140425386321624118825305034fdc6d4940084a70c64a3581c50462428c00d82cd0152094c8e88df284a705e4118925f080109460f78073803601ca11ac235067a0cdc79e42359baa0cbc6eb41f380362eb40f7c0a92452070c0e2826b143607cc18c820501720d2c0f5c813039307bc0e481ea83e7071450d81c3015248a413581f3206a08cca3e88128467070c10ac0a9040907ce0e28a1b038602a40f98205245207bc5d241f3838602a40f9821503d72b8c50e81eb15a1085605481c3003607140f98a1b033208143298ae31332287458d89371e123c1c722811b02aa2b120f9c2050392372c782833706423bf43fb8f0283930d7c0f981f9158d06662c580a90336181c2368475038a09ac00d801903320b6c1448b9d1c7a072464d8773002602dc10a8c950801) (ReplayFast.packedGroup 6 0xa603381c6801b38dc089802901f243ac0b1810b02ca359491391550eae00d4a278f4b0f62485c1f383e9001a054c84c91b5033d059608581131c6e03e4031822b0f620d9c7a5842722fa03fc0b290650096004c16693551ed2519c68591b500ce2b221b3c029022638dc07c82bb21d508ae0858029022638dc07c90eb0b0e43b2085c8790052044c71b80f921d6058c39c86870e0a09f408c822b0a86042c6a5922722aa1d5c86c8ebb0f623a9c0a185ad0362124477484570979042e11585430052044c71b80f921d6058c39c868d0c5a046415d82af05723aec7588eb7084e161c24c90650f62004c66492c1021508ae01481131c6e03e4875840b023208ac7598367271d08ae71b8029022610aca27884501f243ac08c851f05723adc1a393f682c721e419b938e821722e479b402999be38dc089802919c6485c01a88451436004c07c8cd30216338407f82af0572335c66e85070a02152c43988b28217337c71b81130052338c90b803502162112014c1131c6e337c07c8cd310f2058c01a884500520aec670402999be38dc43c8163006a2114009811301f2334c1a0917d0b0e03fc0b287b1197a06c40148ccf062a0abc15c8cd719ba141c2808ba682c7044c71b8cb719be03e4669834101aa419407983e7084e33842a38c7702c632f424882ad056e335c66e92310872336466a850f0455151e71b811320ca109c670810b81f2042a2a1cce31cc23af229ec11d231e419229ac5751bb9024e1719273012514be5ad84b316ad149614491248a47104c2068f4a8a2b1394972408181020bda289c39d138225e44d386ab076e271a288c1b3052513c6209876489d311f48a944e7893251ea262c0451cd60a9204fccf5225e111c1a4831901f2044c04f44b98046185204fc09f1e95121e01e848f0aea121a256c27f1e81027e6708ddb1d763d0479c8023007a123c04b809e893b513c0bd448f84fe212a243d0670875117e00d8912888f111c09180f91e2d111e670812301f2111c22d8f4104f639f2223c4471bb610547a08367210a3ce222dc58b02461166714844f8a12140c465444781963d3a21dc1190f3910e616990a4885f048c22c43f586d240e21f1c5751de50f7e08e863e8397025c3f3407f8aea3ae2014c029012a14440e5807e8797123c421430d94ae4134502404f9116013c999830d0bb5051e64581471bb235b43138db0828f189c30390a881d3051c0748dd907930a246f440e9879636c4645840d1baa09fc0748ddd1af60a1417e8dce81d3322c6ea827f0aea322c1e58db1015a373c0748319050a45fa074cdb11916046c67286330dfa119427987531b8602b46e7852d0c6a1c1c20683c90992296491e801b01d2030c0cf43cb991600e43b38ddd2766374c313826b1baa0a146428dcf1bb210d40ea857508121a3c37d81519c1e118a0a3c1470f3236c20a3c425028e34c401b80b3049a372c0a28dc4828f038c0318151028e34f46e543a39baa0e8c6e683cb0e3e1a2c9618c8a87970f2c2138ddb085e0f7c1f185ab0166375a1efc3cb07ea0e8c6e68dd5066a10142138ddb0aea372c2d685430a1e0f7a217c3cb084e376c1d1840f87da37321fac3a31b9a375419a84050796109c6ed85751b92144490c8d49034a375c6e580b307db0aec69843e387960e8c6e68dd5066a10142138ddb0aea0f9c2a1850f1ba60aec69882b7055a375c9188dd087bf42146e943cb874614b4228842f045a106a1e4c52d1b920e0c90c43a39baa0e8c13584291bba15d42128ddb085a36c41428dcf191610d400780ad0eda374c0a48383035e1ecc6e243a3884a376c1d18dd707da0af41588d311ba20ea601b805d00390e8e2128ddb0746114c8d08dd31a6228bc15a8dd0874710a46ee83451ba637542128ddb0746003c6e743a3885210b42028ddd068a374c2878dd50aea089c6d880d3084a376c06b8dd1091e459c6e184370c5e1bec3a9827f19150dce21a827308c50db600d82f6862f0d74080430b81b2035c7914297945e0d1412480131a09036625380d901c6054c9658f2d055a0ad40a98d8320aa03642098d3501c6368414b8dad1afa09ac1428c811b1a00fc5d08de6852f06cc388835d0c6e366c86d834519021d3c04a83131add054e79682ad02a63c52149c02f0aba48744738636832f0d5c0cb4153a0aa054c9168f4c82a7036479f8dd906da036482a81430292054c00d80b3101e3b720cbc3390366104c04b850f06ba0c2c38886b509761c641b940d99e5a0ad415682b101b23f446d38e9d258e036479682b1055a3f4474e8627050a3fbc80c8d2719ea0c644468e2b0046065c80783492046103c2d681b105260c5c7bf4293812a14445e44197807e33d418c862704d6025c1ab8cab0c260ea206cc0d91e5a0ab478a412d812e06c4927907081b33cb415a83a3245a03640968319068a32c4313826b050a326468d8d211a56343404b835719561c6483892c719f904b667a8cb081b33cb46ec82b5074604b421680d91d020a1401b874281b30ad41d1922d025a10b47518405052e3a4c1a280d90a220c4c73240d99d2e3a8c19c8275007e008c2478225079215cc18992ff1cca036404a81970e9e189486d868f0c5e180438f843b08720a4c2a482590b4e1f4a1e4ce9706260ce497f8e650a8e025492742979d2e09d475183390792))) (q (q (ReplayFast.packedGroup 6 0x173c8fa91cf008e0e5c93e90ff119a09040e381131a16132490d87871bba34b47ed875d2041011e1ea85d311fe0b642e791cf18ea42641fb886480230eec1db8311008e004402491a1048a090ca2b915308a60f941338c7b1fc609d468d40498f82004602383bb076e0c4402480110bea02a45a0809905c20644711945d1aa6058c7dd866b0f0e01cc2004191848a090ca2b915300260f9c96e86228133004405481c50bea01241dd83b70622061c04c910d22fe454c40a40998b1651aca2e8d53214613940068512802301240238011076e0eec1ce801b243606441b28b8912922b9c5c180cd03ee02620c8c0af171a25345ca81f7019a02fe2f2821723521d42024c011076e0eec1ce801b17022ddc4a38b79019a16540248b7f24361234572404980220eec00d8947019a2e040548b3d1656483c572404787760edc188839d0092011c05481c505d6267405f910d19ea090c8a9884f276902fe2c5946b009f428c006404780920eec1db83110022006c90d8555201a114c886804717022ddc4a3936715c901261dd83b7062206443de8191115900461db83bb00920044188804f017e0646121915308a60f9413382a8817f0eec1db80490022013c18883d3017e02a45a08d030b1644342a18ad6817f02fc8868b59032233a4133921f0a5e2d5c73187d483232d6c9ad853915ad02fe21f851b04ce340a027cb43168a2d345a38b21045e0b0c2b386c3165e1c940549321169500461dd85bd038606fc1db801b009e019c1798489064604249c780111e85013e2fe80be80930edc02485fd009e02fe2ad8b40809f070c1db85fd06c6067405f849b009e13bc003821f18ea07740c8421f853e176a027c1bf03860b8424483bb0b7a17f4084821d040602cc98c8225009e003465f801193b6004205fc01b03fe1e2c08b821f03c24fd442a85d705b202fa1b1c3bb0b7a070c0df83b7062217f400d83e928f2090c886855b0336227c1758d0709da0d8c32c80ae86c7276c0d588f680930edc1dd801b16c602a40e283110336198c26a854306c62d9449f8b5d164a26d45998541009207c40ca8889064233b22a1cb5b16a22d4c5988ca516450a7e153829f0b49135656c836315ad13061dd8554897b0b6c1438df2894b22dc419416782ce02a400d892502ce070c54580cd14f62a045428dfb032a084433c866516322a920b3c167094a2a2a1d4d02d0515059e1d48167097a0b9c55344a580ce0ea61d48a8b094a2a9c25ec747075e2ab2252c01b124a0ea454580cd15522ab4252861b1541129616d816687532aa4555816707520b6c55084d5037e2a0453d897b0ac2115c3968aac87532aa4555801b124a2a9c06781bf12f6115c6508aa482cf0ea40b3849b80ce061a246c1f711e90ea65558167151617ac5508a97154a0dac00d8925019a086433c86c723262a020b3caab152e059c1b58aa482cf2a5c555801b124a123455380cf0752059c55443a9891a2a9c54b8aab00ce2a2c1d48a331515123624682e11551123654b848d151606fc27984891af22aaa246c01b124a2a5c4628aaa88ab114400643a994f607dc55643a395fa33fc5d8437f834e48221afc2b51e510b8e882802520f90aae4978afd15ae51bc5784291859a3a3a147cde51b62373c6ec8c8b0a460bf20f4ce1112c625844ae895f03d22c72132cf091aae0aec77e41a5834606946ee422b8baa1f1a0f9c49b003639620cbca19142a257448c85e7141d059e35e84551035059624d841b0995051e02584c1097e17cc28280191065024e0f98093094e2df42fc814702ca31dc15d82b519a6335c1db91531f76142a0b2c147012607cc5be82e1076e05920a3c09316fa3d740f9409383e62e04670917f19a6024c66e82b9055631dc66b805d1ed249cc17081670992338c0b985af19a1024e67081f319b60edc5bc8225032e251c1718093028e2dca112c9df0991065e0f983b716f22e049ef8b43019a065c8d541f397022dec1d78cdd077a07cc670822500964694264422596f6178c1d7894705ee033c8218507079e29148f786e30dce2d0c38b84cd10121a0459e92b9152d07ce5c08b7d097629149868b43039e065e0fb8ae482cb2de45b990af028f0a3c66b40dd85a6099202cc00d0226037406c8f4b00b23c549aa8147059a05ac11684a51e4607cc1484147801a044c47540599bb2037406c8f4b1e5a394c006811300b22e841598f451092051c0a182cd1af6501c7188784828f109442c8507099101667298cdf004a0894069803715da3a3c1268319050a3b54791805921ae00fc77b8a4d0eb50376729800d01ba059478a81471e96337c9c58dd9032e35dc15e83a91ac9065e06b8f23052e3cdc0cb86ef1e9a48b46b2414782ca3c541b3814704560d7a1b3c2cd10610d7e05b8e8f059a1dfa115c1651e2a337c06b8f23052e4e2c79b86ef1aca2bb41dc923682cb05947a58231001a08ac5ce848d1e460a466ec82310e6e0a444698aeb2226421479b429199be1cdc72982910ade4e2c19b92c50f1e1a2477b86cf210a0dec79b4291a6e63bdc966878e82cb394c118800d02260aec15b8d651e8a017481f854b052237641bf838d1e6e4f3c1af8f4d10e60594115c26b091a342a0b2c78f1dee463c917416381fe22d204dceb9150e3abc7548eb304e6026a0a9cdd907463772085c01b1105) (ReplayFast.packedGroup 6 0x2f720eec1b306324924a1d41bb97d62f8c5e3943b0c621a74249942317c9010e61b805b032245fc18c86272816501c0218be317de2fb40ee8bc68087109461b83c1008607940dd81df0d7e50fc60841e58812304c630811b036609fc14941df878206ec35f86b90c5a18e434f8cc92876124c6058d3d180d07761ae943a8323126404d8901186e106c2638c33185e012c2838575003220cc0c8827f179d010e0218bd8832f10541f990f90d0a0f7482b4191878a0efc5ba82e1171d03a6a1a8c408137016c61b801b059a026c5f380e9185d05c683c923281d30f0c1df8627184e00b419a82af1856139c61980c984f21f941f9409b8036016c61b8143078a2f9c604809b18620acc15c8c2b184e126406b8bcf18522fd438886310d1e418ca3d8c328137026c0d98bf481370b340a1809b078a0f0c1df80ff160a0b84579409ba80e03a461783431859016e61b805b019205c40b98c21181230945e780250c5218c4347869d092630ac93982fb013630a474780a7184d0326264805b186e012c2828c211866064400880c8832305c414881731812309c61280330c5218c4347869d092630ac17d8c2904de48ca064c04b186e06448db8063078203242e083bf032e25640768b66832f016c61b8191184a46dc8da81c883232b2c5fa80b31862141461982dd1d1e309c0c892271811064619f81b30f562f3a02dcc371c1a006c0b5805b00ea14144418c27179e30246198bf5068206cc3d540fb878a0efc02582e705ba0b3452a40db8d7650a2053c3c5078600fc138825881370b7c1664049946a286425d8b1a807707fc05c401180222c242fa8196802307741dd801105ce036c0c8813100920c448868cf50402066c059803b0406050c13581c70ade17d469780fb0512163c053884907061d6451593a70135012600882db03220774173801b0776036c0f382030076012409880b3040229940cd80fb070633d4200828b192613120cbc0db0322080c0cb41dd81b6064410191f5032f00ec0e3415b8406071a01dc01101b601cc05b83b70322080401d80fb85b60f4c224930304d219142ed403b8022036c03985bb016e0edc18882e7032208040cd81c50226080c0f3801b14ca065c69781dd0646367407d803b0512056a0eec01101b601cc2dd8197016e0edc0c8820107a6077408886452675065e67a819683bb004400d82e714ca036c03980b7076e13f400d8a65024a0a2420041d98ff64cbc94c419782460a2a0c8c0db02c701cc05a40ed819a03b2098c0530aa903ee00d80190262007206dc0fb00220b9c00d819103b2065c1dd83b701b602a40e181c9040a058a06dc197077607640c880fb003600441738a6501b617f410e855b05b602cc6658e3d1445036e06d81c6832f036c0cb41d98322036c00882e700a634cc89d860e8323036c00882e70322014c26091cf038d064606d8191032f473c8fa81c6832303ec00d801105ce29941dd81910152070c0e482051b963c2c7828f09035e0ce41d64191832e0644008823f083e0fa41f280db01f6006c1738a6501664b540ce90a3219e00340ef81e88323036c0e38197083e0fa41db83bb01b603ec00d801105ce29942fe855b05b6067c0c84197876e0eec06d80fb003600441738a65205a071c2fe855b05b60a240cd8191870602bc19281970f0a4e2c2ba92ca81b7004406d82890022036c23b81c50322130487041918322018c00882db01b611440df811301f6006c1738a6504d623340ec81dd076e02cc40383bb0622443411241dd84d6242a0ecc01b033a42140cd88e507ee14ac42b86f7054220940d789ab01663b04350875d19b1064600882db01b6048422881c5037e03ec173801b016e02d42dd83b70aaa0f4c1028311221a1bdc1c181d9031213ea06dc01101f604944238285002203ec0928847038a06fc089801b05ce299416d80db0026007c11e80370aaa02dc05a83b707a6079c10283110546056c3ee81d9198a133c10f81dd042e40146ee83211e75056e2aa8383032202bc3ac815b19b6478479f8d8b1e3d036e00882db01f604941178111108e07140df801b00320074154824907d2067487f81e50aaa036a0f2c01101f60494423822f055209241f38111037e006c00c80b7016a0edc10282a110da209a06dc01b00220b9c53292d510ba4ad41ea85d7016607940e480da8553422c42e85ba845f004407d8125108e07140df801b05ce299400c83e507de0fc422681071a6606741c180af045e092400e83bb211616ec02d80b9053f173c964422f802608f401b813d1c7e1c545098a1081f7006c00882e714ca501482882db0c1e0f9407d9047016e004c1db82a3080108965808ad7055607e4508421f94b6298c8648a5e842f350c802895483bb02bc0ad8d430a6e25520c8c01b009232741c48cb51b2a00fc9238ddd1df6025425c415b9a720d942ba8af3160e2c0c0ad8b0a82c72b840d7804995ae2c0457c892f075a36e2023c5f90a1500460088047009221fc47d404980921ef402340498092004404cc073016d012600d801111fe011c1698f5d09921e1c16740478036004447f82c707aa174c8fa8f5d239e02dc16c8073119213247458035006e011c18c8c9505a2147c9219143038e342c089878705da380a023c011016e0f542e9801b11fe0b640398e8b006e00d47ae84c90172)) (q (ReplayFast.packedGroup 6 0x2f6c60a80c9189d04b66178101025a0d140e58043186e05440f2821f180230145fc82b101ae2fea10fcc37045e1b4c31c8101006e010ca1d821f050a035c41c8c1118360ac460b421f986e08bc366871b248a1b4c31c943b0aea09fc36786ff0876054460e8c0f0a7a30e20f2cc37020204b41a281cb02a22f54080812d068a010c06b8bdd17ae0ac45f041cb820245140218c7118d231b41588c5d01ae314c0ee8bde825b04048a28043186e0f0413e81e518e2300c6348c63004604b40e58c3b03664b1c60c41e5820230dc1e083c303ca2ffc630850f286e31f435f8c4f0c720a14a1d8839182907960809145186e09fc117821f0d960a1435a8839286e07945fe427d97b230dca1b86b50e3209f2148c3c3077e15d41bc427d986e143c080914500862f7c5ed8be11796095483881b317a24b1c5e6427185f20c7c13f821e845f0f0c1df8290842f0f141e19426820330dc0808217289a085c0809439186d085e080827d045e30dc1498217008609c463342938086300415b8c0484fb04040218c3707820efc6248c450b5609f436d83b284fb30dc0218c49020231142d583c1077e0ecc36e871f186e1a3c0218c49020231141588c3f0b5608bc1e28bf704fa30f41698355173109f61e283c3007e418c12c825f188e09ac21883dd0e9635240d9856f085e3032117cbd3020208bc5ee4271856e31aa117c043056e2f82080c101184d07ce60282ad17f504060f98c3702022f6c0138bff045e09c48a8878d18c21a0c1c6868f215e029c1698c4e84e309c413e8c4f071e31a211fc02700622f2a07dc26b04f609b45ef80fb17a9040661b8bcf066a04020c8c3c507860efc13683770d961b3c3478689032108be0218c6b055a31620f9c09b03e62fa210bc34102030f0c1df810083e7026c5f7809b186e0f0c1df8335178e0406961827b0e4503268b5943a8137026c15d80c881d309ec5eb40c9845e309c11f80e90136032461b821702020af46004101986e026c074823f184e0324313822f042e0a4c17c829903e60404318868f18ce035c62883c507862f7401f827504b10a6615e809a85270af462d42178c4e0be41e183bf073a0a5c1a281f317f6454c0808c5d17ae18dc3688217052315d413f8374845f309c11f80e90136032461b822f18ae50dc35f86390c4e2fec0808c10845f309c11f80e90136032461b80d705220a4c11783b9069d08be1e1915308a6318c1178bd885270f141e083c3077e2ed45cd82e1176e12cc5dc42918c4e1a6434a86390d7650dc15e81f302022ff211fc2b5013503a661b94430136032461b80e90576085c19c8bf7052e0ad45fd421798860a5c15a8c5881d3085c15d80e8842f0c64229821706723182117d2211899085e2298bfc8137010c635804301362f820a8c3c3077e09cc2ba87e92465026e0218151013631540eec3c507860efc13a943282a3010c61b83391809026e021809b1892035c62f8be10086026c62480c90086054413f8c71083e008461b83c10566189c1218c6f183630141a281b3039631920a8c057008630dc1e283c107860efc0a88405083e10b46388c1b0aea046c1ba86cb0d9e1a7437f829907b6118a0a8c04302a231941598c6f068a090a0a8c0432862301204dc0c9008630dc0168c6b01360abc6388c5f02a203ec62a4151986e0cd41e183bf04da1c8c1f940fb88824a7a064c04301f6050c10b8151189200b40648c5518d609ac0218c37066a0fcc341868f03b905461358043186e0a141448c5518e231ac5f09233086a10242ba868f015a1bec0a88c1a843f0f141e1822f0d2a08fc10f8c52847f0f0c1df857524660dd4a258c4c845f0f0c1df86bb0d9e50dc1ba857518c508961e183bf06ed03ee07d826b008630dc10b8c6b18920a141448c5518e22f8491984090aea1a3c37d83730226046c8688c1a842f03ec1358c37078a0f0c10b8225184e0a246298bdf007e096434a86cf18d20f0c1df944506ed08961428287188d085e07d8217050a309a10bcc3701f630bc2ba826b07860efc10b8c3d044a0dd436586b5056a50dc6258c4d052e0af46284225986e0c7c1988c4d18a20a5c15a8c4a842f30bc2ba826b07860efc1be41f39822305c14b8c1283d3055467240fb986e010c07d80c9005a09ac0218c3707e61a0c34782bb18aa07760538be08193010c14381dd01920aec63841dd808630dc07dc33501f5032661b802d0086032407dc2bb18d502761e283bf009603ec16e82e700d22542021c04303b9026e19a80c880871094021826b013630dc1e283bf050a0a240f981e909320274279850705ba0b9c6198c2f10d620cc3d141f385120a14212826b07860efc10b8c4f18a615d411283750d961a7424981f31845089619c8bf8842f0f141e182172466087e12c803f17bd085e34a86930d1e1b3c34f86fb092630bc6198435081210941e183bf0aea0dd422e833909e635045f941e987860efc62e8c4b18b215d491986950d9e0dd419c8bfa83bb010c5ce809b10bd010e0ee804283bf310c0ddc27517a506468fd825880b7140427540438086064404d805b186e2fac61f802d18b20cd40dd80c987860efc06441dd80b6010c5f382af184d06ee28c8c5c8087026c02184c90a0a30ca021cbf5186e016c0c8917f0c4e109404d80430376077c0ee8c110566305a0efcbd70566) (ReplayFast.packedGroup 6 0x10e018804b173900c602581470a0a14042f98019006e2bb4212877f1d1e093441b86d923ee0b743be88af0b1e4cec2b492270fba04940068e190706216a016c41d2802100a002cc2f005a010c1e183bf17ea027401883370176016c0028bdf183209ec01a9201001a0ddc60f86d3007a4972002c02d0086001401a8123242d0016021858b000a110402d828724f6029a02dcbcf17ea027419b827b00b502ee5fa809d066e00c41e183bf0259029e002809d18360e3c1568c10800b0014614409d97ea00140168043013a30f421480370c8602441358349042d0276613802d008610a404dc2850c85016e1e183bf0e4628c2002c00500b6318404d8bfc80b7010c28f80c90176016c1ce9297013a026c07d82ad18d5027605d80430a3e016c94b81010191016e064823f00b602741258d0b03961a3c34180a7081608e4074829117fd029e02d80a68177032411f805b013a092c68581cb0d1e1a0c0218319068e08e420580a798d2300c5ef821f18d9026e06483c507860efc136833706ee05c40c8405b8086036c28f802d027e029c282805b02e602ec7318823083a4fcc04d840280b7107402d93d1035216049f940a7814e30d209fc0a7186a331c28c40db800a30b2053c09d027e0c640538c4303ba2f4a053c411056e0c6406d8005008608fc11c86830d1e029c5ec834717b904fe0648005055a06dc15b813e836f0ab420884a7056e029c3478683005a06dc07d92c503760bfc60041bb814e1a3c34192c503e506de053868f0d06001463092c517f904fe0168bd917ba0bfc5eb4101805a0bfc0f940fb805a319c17f8c5881b7027415581de8193309c04ec04308520014016902d06320d240db8c60800b00b402182f9013a0014916842918ce190c5ff826b064e036c5ed4005813a0014621409d800a032418c83210139032600283c3077e032435b86cd01f606ec1bb40fb81921adc829802d008610a48a2864304d6072a064c005078a0f041e1942906120c1c00583dd04be1a54367822504e600b45fb914518050276016804322be2fda002c3c507820f0c080831d04da02741848307000a04fa04ec3c507861adc35d90530d12095c12c83d723f500b60f2809d01f60324016810197fe0caca1486b720a6029c5ed402d8192027407d8be703ca00b41e283c107860c74136810106120c1c09fc00b07b204fc12c410183ca027407d826d01920c745f3802d078a0f0c35b86bb20a61a2425782568193027407d80430192040433881e517fa318419b81b783ba2f6204ec0c9020202741e981e504620b4c0db8445097a21f207dcc4f03ca2fe419b80fb019202745f38043048a0b9c174826f05763152122c09d02020f4c1e0824521162de2122c09d02020f0c1da8b7681f703240f2827901f504065f381e502020ae460041018202032404e804305ce0ba4122826f859a1bd2080c271019202740f28043078a09f4122849904de0a4c6338c6d04f2040462882d309b621345b9429383ca0ae45f3427d8192139c122427183ca09c413e8291867a319a13ecbff04e30794074c337065e3002064c27d185e07945f382af03ca2f9c148809d019209c41da81e5078a037c14980e916e50a4e04e81e504620b843cf427187820f0c1388ba307760272138cbe703ca0abc064c1e505322fea04ec0c9048a03240218423013a132c24c827c813b0efc0648043017a0274149836d09e621ac27187630a0e108c0f28231097e20ac10092970aa615ac2ed85a5069a0e4c13e40c9a87a010c06483b9116e31e2064c09d01920aa41dc8270855709b4617427183ca08c45f383bf055e0aec62f8c0505a60e3462a945904e22dea154c1e517ce0f041df8b8b055e0aec62f82d318aa09c61368c6a819350f404e82dd05be09c41dc809d05ba09ac1ce8be703ca0b4c1c682bb03ca08c4021852d0b96171c2e083bf180a3154a2c80c917562ebc27b90c70b6102760f2823117ce0f141e083bf173e0aa417782bb016e0e341dc8b97013a5164602409d97ce027402142a987820efc1e28b9f03ca2f9c157827d17f60ee45cb8299866e3162149c2df05ba2992148c2bb18bd09f60f28be7055e0ae462d427183ca2f9c15782bb14ca317a137c4230a0e130a04ec499013a41da122c1e517ce0aec15c8c6e83cb010c613842903ca09ac121834b016d079612281e5078a0f041e1826f04e20b6c1db8b9a84e30f0c1df8acb05be0b745df8a6528a22eea137c1e50f4e3112122c3c107860efc5c18b85045f0edc05b41e58f4e010c2148c31069635f40608013002a08bc0f2828d048a0b6c1db82a2848b010c29685c70b820f0c1df80b5177e079c2da86a507860efc56582bf05ba12cc5dd41e5878a0f041e1824503ca0ef2122c04328d6367a117c7f70085085ea188c4c81b7085c0ee869501b6318210fc33303b9079616d8b9a839748cc10b8bde82e30f5c9a886ca82a309e42058238825b102c13c87230471040613780c982e24a2204dc4970b01010e04d8be70202010c61b83c5006e45140968319048a33d4124826b050a1014a219447288a03241388575067230145fe8bf117f20bfc069802502364bf421a803f17f614cc1e5412d8202451401b8c37025a091467a8285019207940e58bdf02a22f520f2cc0302a22fe20e5c1dd18a6303c1489449287503261e28bff18d2)))) (q (q (q (ReplayFast.packedGroup 6 0x150459381c701522cdc0ca819b1df501460088b6f10022d9c05a805104022cdc56e80f7164d014605a820500222dbc05a81e700362504054805116d903de6528b5e81cf004400d89410ade03dc07380b481ef03dc00d801112822b7451d80b316de07ec15540f78022006c4a080b901cf079c5b78051855201a425d85df0036006400888a915ba03dc2dc873d0e821cfc39486210d4e1934045903d058a05740af8051051a08c409380e301ce2c9c2b0857d04f61d745a48ddd24862b045ce80b30e7503de00888a9040a177c1ce8e1301ee02dc18784ff23f22d7c17c855f055a0abc397857c855f1b241ad42ad80ba006c106801116be0dac64a8b491cba450c21c828a85570aa400888a9164e2b746e5856101720e7403484bb0b721cf43a0873f0e521884353864d0f86022c162815f00a210343ae42a9802228ea126d36104990a667a0939913090a561b491d922320fd2149c0bb019606ba148c1b11b9106960d28d2884eb080c0b1424d95be07b4566422980220db20f1c03500963a2c8288229049a411c91383e9278e519496a886503c609d2114d0510bae08a4272932703c646dc01a804b0a023a2c13ac1c911b108a691385d3049a02cc02583d5010208a2126c02d119d087670f84c883ff038c71f41cfa1de242a061c0c3002227ba061c1cf13ee030c4b881ff03f602ba0ffc3af043a27cc061897103fe2c5448941ff818625c425d81ff009620b20ffc0c312e2079c0ff89af13ee165c22f80cf22dd030e06181cf937a27dc12681ce818709d44f989f70036244c06780c312fe135c23340c3815e09d44f989f7018626bc2cb81f10036244c067827d875e3f9a126c9bd049a27da13ac9f7261a24ec4de42738bc64b6a10ec04b1226033c4fb8273261a17ec2ad821d12e226bc0f3918084e7012c48980cf13ee178c1d783cf0dda19fc4de9213015d09c646482f484df006c09282f32406398c8ac811084db158c8a341a185aa0682134c29b24a9097e2f982e10451096618c80910e1909360fb80ae848f4ad405b4245801e356a120cdbf25c1069e0d38c8a847f09048a141dd867209fc0ee41cb84fe072a0c6c27f0f39036e00d8e8a811f063491c408182820a2a00ac289083e090c8a28015003616ec17b4015802a00b4014401587920a2420f82430632091c00f80150c4e45142b7858b0b0a163404080db0096023c01680170a0622fc85e88031c7e09140ed823f07061e42122c0bd035e0d143c88d9681b70714144841f0de20204122858b0792091c00982430c4e45142928b0d031e04f471f824d017a06bc1a28d97014e036c506424da5ea0852040c3c90512107c12182470026189c8a2817d02f2093485e801b23ee0202126c5d71db6005c378818e848b0a2490f423f9946338c2fb8cce8083010413a8733109508ae19c87cc832323cc0064137826e06444f542258c16176a105ce7b13e20ec44eb420980362992044c20b040e082458f4017a82617cc89b803100960064112801705e220cc450883f0112366405b40178be644dc1f783e707ee005a112c5f3226e2e1c10fc04b003217cc17884a4842f106c14a41fd83b64aa20f9c11308f2023c89b810d00190796009934c83bf41b478b41dd8812046c28841cb8232121a0ddc575005e06cc2ae91c90c6a0f743838254836f00b4092410f821e00320d4c1fd080106461d789e6827f2b2465389c8826b04fc2f9804b003200440c8813508d211c423c90bd10760bbc2ea8db305b104d609a8191802204fc025801909be138428192dd010220fc1458429075105c611a8dcd06663c420a0c073050a0a1c09f814100ce22740e3414185ba00d482383e504d104d62f98134827f04fc01885f3009600640a082871162142a0a0c031011e099a09fc13f050e487a09fc13f05ba11241d3946b04d104fe2f982d7026b00c4285411f8096162c11440dd9536047c4a540db84ea39247938f250282373a016c171002204fc091847308fa14142358121037e18f42818509005a1204200839d01ba2adc45693af02f244244618134805b14240c88503002204fc091847308f611f4235804b003200b490f82d8805b1ebc3ee8013034200b41fb80da805b00b43db41a18bb620ec1534191802211f41774171827e04d423e84730c86140c008813f024611ec99c80b30ef2235c039859d017505066ad83171e3904fe23e8505027e3d0479e82b7057a3c4495e8d60827f04fc0b883b5028204fc23e85051e8226841708d61056a1ebc3aa8f28828304fc239847d0a0a190c0a082e1215d05c6091847b08fa1414089915302820374456851b104904fe091847308f611f4282846b022604fc32185030282142417782d3115a2094a0091090a7637b418c851a827f048c28281131e82358472789a1056a0af4015928709d23ca479e86371baa0a5c1a590db1e6604fc7a1414fa67e15fa0a4cf4f02923b6209fc1b320d504b60258019040a08ac964411f80f603b2080cef91caa069c6ed4005800a122a07dc0050df103a600286f281b7071408f856d08960492064c0c911b6391a064c033005e373205dcba5029e06846d840a78fea375204ec4351d5d016e1cc839b077249f2021c31d1e0500c601884230be6160c7388073099500c62f985010a0a00c402193c51cf21f746859227038a17cc954800d0b85) (ReplayFast.packedGroup 6 0x8fe190831f1bb908d67058fed065a3f82116c5bf05c9087e15082a307ce0e9210ec89103ee0fe210bcd47023636aa104c7a91c5d06ee72a8f4f1e9606ec6ed41fb9cba34cc6a682a083c3392c08d8cd6838303647f5418386ae0c841bd86cb0da61a3c316800104b905ce016808082df09dc171416b825e13620b4c49d02ed051e00d8018828b14740f040cb8196162c154841d028a051c2aa834b087a210401880b30351032e2c582a9083a051499281470aaa0d2c18c80cb037e175c0b2826b08b607844098163039105160a3858b028a0f4c46541658552162c11f41478b160aa411f93fd281a147c144834c828b0aa42c5913b119606fc2ff41078af64a4c94840ff819a034448e40e7888600b485140ab976602ac00d895300222eac06780e7073a178c1e786ed0cfe073457e40e781ce02ae0558b5681cf00445d580b923122eca055c0ab04ea297a063c5e3075e1fe2055c01b12a601a40a191d70992359c05581ed02862bf486c82c8815707041d185551e9d00ce5718747162d00c607f816501fe031c0198425115e041c01880ab0a0e4cec0db4033828e041c07f80c7094e00cc07385070a0205143ee81fa828b02ac06380ff193e42fc08382c1028e05ac01980e702d200b472d84f302261e0c72f87ed14ce486c18c82390d0a1bf41298464806703fc85f8c9f02d60b0401880ab018e05140168e5b09e6044c0b494191e323d3472b803301d618cc37e87e302223af20b4c02d11a626ac13c8cf0828b03fc1608031018e02ac506802d0cce342a073c0ff217e067408382c10156031c073802d036e459c68540e7828e02bc07f90bf193e05ac08380ab018e00b472d82c10096044c0e78e3906e24f8c0738ed91cae02cc0a28d1e820f031c05580ff20a20b040b44031820e0b04018410781fe414406380ab036e041c85f87be82d7031c025801921aa1fbc94b4147838a02aa07fccc7006300c406340df95120e7c54d40c7818e0f9c10e40c78992031c6638303150603fa063c4c9198e03fc055816f002a09ba055c0df028e03fc063822d0156006c731936504ce36420a3c4c901bf00c4055c0df0156006c10482f6815705ac283806700620b04212817310b20e748be8147217e327c0c187bf0ba200340558e6d033a0e0a0b9c03105821094135816b0a0e45f42798147003600641b390bf193e132c3df87d71ce2174400681371e8a394475b8cdd081a00960128d8082d7006c1668030828f141424a413f83be42942404047809600641778031008e137c27083910bf244dc3138067268e06dc0e3405f80be0b62018c50500ce05a4018813f193e45f400885070a020bbc07093d9139212c40068205109204348448322827f05a4018917d0022019c28282ef05a6071c00882ef0152208410281c904a204fa018c4bf02d2019c6f48501038e045c0a380311c82087a0b4c16900220bbc2808e21005a019c05a80b9244e3a3c1ce81b7035e085c324816b14a6342a0b4c01105de14040b4817303c6085c0db416980220bbc2808e2100ce05a47a890bf042e06dc2138d3d115e21920b4c1e700220bbc0168205033605a40b7823522b2199c05b839d01c21922128ccd11e0e09fc78242359a5205bc1c14171846a05c478941df870a09440ef41ed83da030c4fa89950a72006c488801113da033c7ce89e083db006c488801113da033c4fa82730dda19fc0e189bb015226b40f69170855b012c00c85850f9d0aae22088ac8553162c22740439e0a010c77e4139972604e2109c0c30426361a14ac4132755082e699860e8407165c2cc415f8022057c537801b123e29a41018a750bda0da40df896f144e082c14a8668841729bc5348369123e082c39782958dd234da105c1bd01fa115473b42038386057e0af8a6f0036247c5348a3d22e219e433e86650dd228643b78a75038a289c4b781bd163203f40c9800d0b1650141c1415f82be28f450c81f714ed057e50c8a6f03ce070c2f68a750036247c0678a6914ee14e4878829481ef475c52f91d70966298a01dc03b0022082a01dc39d02be473c0af80f7075e0e7409b8993061e00ec05c80b7040645544b6819f097607ee1c18101099200c4516415f81ee0ebc008815f11a202a40e3415f802203dc1d78db51326006c09b815f1372179448780cd03f617843ec84bb057a25b48c6897d25721ff20fdc3af121e0e744dc85e5228219f431081fb002e25f20fdc9b903e746cc0cac063016d057e4dc85e5121e03343dc87b51ce627b44c98db5228245ec33d85c509a2134c38788910fb213e4298853f15ea09ac17b40f78022006c1ce8137061e03dc4cc880104ea00ec0cf90d900ce13244c2810081ef27c44df8019100221c40f389e525d20da406180a901ed039e6988d6906823562028c01116be057c5b6805100e6039c0088a3b02be2c9c5b6856115ba2db45b7933f126a12ec0fd92f70e5e1c9c364871706b616e42d982f9073a384c2c88396821f044c087415f803600440af82f7026a01420afc051002207144dc815f0be600c40f9415f8022014456e81c502be014c0b190d9035d057e02880a90036006407bcdff04090146008805101ee1554a3593fd038a013c4dc40f7802201445aa8add16de150405a801b128203dc0e28b6d164e51a459b8201147601a46b440f7802201445aa8add16de)) (q (ReplayFast.packedGroup 6 0xd46a881ba80ef024c03b8025016600c40ef805d207e039c23f85850b1a42f4236847519260a9c2cd814a81cf00c401280b3019636f41aa81df207e017403b809304d6085c0738c93027e0b6c54f803102b61f7407b8e7c81cf00c4065835503be09ac08981cf0626154416d8a9f0fb9024e1148077804a032c10b803100ee00b40598dbd119a0d547ae82ef03be0b4c09a88ad01ce270c0498b7f17021fac9cc8133215214e43594077805a11e40144025802a4b1c05980990022009203acdd90a6a3752012c077006e01d40928025050a043a09bc03f0a46379a087c195016600c4087823f28ca091c474410f84064d1a03bc02504b602cc018825d04b20044087828504ce097c03a8985047e06ec7a385d700ee04da12fc03700da0072087c0b3013200dc0ca810e84b300440128285016600dc12c915f205a0f9412e825b0062243412f8267806e017400e425f800e043400681bb013203da12ec1350051009601b801106da0bbc27180250039096e01b826b0e860382129cd231b6106ee0dd8f4084a3019c97a41fb81b2407207fd3c919c1006e00d80fe828f051c0fd423f803609c210cc14704d106860a381a08423006c12f420d8036083202cc01b00b1080e00d851483f3006c44241f7828e0a6a0f9c1470dad06e600d838a80eb006c03a41b7828e22c20dac01b101d065600d92d48323051c41d4185803624aa0c0c01b126100760a3801c82fb006c481415d803624820acc01b1231052e0a38402824f006c48b40df803624a206ec01b124502fe00d8908812b006c4a1408b803624ca043c01b124d01f600d894480f34d645474077a3c60e62021ccfb0086330a034c0030451012e01893c70321009632182ef07ca099c4644003802207141288003073e0fec3398b94800709440e2820f0602012c4a580cd043219dc38b86790e522e3c012802d1722000c1ce8069028601f457481f70a724c446f580bf21be15541878b8a80d3000c1ce8b9104a2071410783010096252c06682190cee1c5c5c78a4b03f22ba429c84bb0b71000e5c88251038a083c180804b1296033410c86790cbe2e3c01280e315d207dc29c81b9036a02540ca8251038a083c180804b1296033410c867d0c42226c44b81130116462c001807700f24902012c031004a0ca42fc81c504a201a45ca8b910ce60e7a034c031004a0ca42fc81c504a201a41fd8b8e80d300c401283290bf21774128804b00d2033410c86790cca18f407e91e707f62cb2034c94b125a19544a4402580220714128804b004a252c646839e804b0714128820f004a2a7454d8a9901bd009602581c504a2009404380dd03ce084433e862100d246ca06ec1e7042219f4310807d073a246c0f989fc810f012c0e28251004a079c10880dd073e049c0438c8c824f2a6454e40878cea42ac33e86210062021c8d940dd838a09441078301009600940f382110cea42ac01880dd12962a6c043c06300f605e409387ff036d01f60f3820f226a19249d78b8f04022cfc1018b90804b00c4012817d00c60714128804b041e004405c830123960372012c251030a00c41298e110096071412882110cee192c129802d1e0e052c031812702ba0564203823f024e012c0e28251042219d4855867d0c4200b47838063022613cc066807d00f6021c012818080fb018c128825b00fa0b8454d85cd0e8d096e12881c5153a17ac076421191e20844066894c84a7052c03181c504a2012c48d8a4f138a27f20c2c20f27b1052e128820f27b20944025803104a6052c48d80cd038a293c9488675215627f403d802d022613cc7838e45081a355c6fc86330dfa11843f184330309094e128820f27b2222c6ab8253056a3c02129c0311e1109460e281bf114e2d2c025893d00222d240678f9d168908fe48d84bb129d08f603480c6846b00c48ff40e58832039435942038a72080a10bc0351935082613f8d8083ff10a49174183823a435a0b5c031080101f603d807d152903be00c800523ea0db200cc019000a026200cc053038a070c144800523ea03e401880ef07061c3496e8019131a02ac5808a11096a354200cc2850036006411e82f5003a01246b9805f119207fc72a4005800a03be054819a811317cc00280150fba490c18a84e3074e011a002c01b003208fc04480050be600c400a850a811316241a5842928025174a358402800b07140e1801501f20e741c18251001a006c12982f504ba035c11f8005119201cc03a4005838a070c00a93c5214610c41f292a90bba042400d856f006203e412e80d704a60bd41638383073a3a1412882f704d60a5c6978209042e33bc0448d7f000a321c6578ca9030632b2002c0051ae502266ee8d251a3a060c688400581de18c434780d30a2e15146738319046a0ef4124822304ae05ac3ef862f13f60d6404484a90b26001210bcd21193232c49658d2b19e634e44084209858e09ac14b820902364b2c395803f04b61a6431c80ef082e0a52104c39d006612cc10b82091d2a3a643778e8284a7071407c825284bb071411f80f904ba094e1c1825284bb006c4144253873a07140e18015278a09442fa92a9001909460088bbd132508fe00a92dd069608fc0299456847f175c2ec801b0032138c11f83a705ce22c43fb80c11906004c2cf423f89c600540234235846a08fc70483391fc9) (ReplayFast.packedGroup 6 0xa14313809d805a199a038c09d00de01c415a8cd680e30274038814100de09fc1af409d80e2050463b827f1ac1023e089840708c21c0c31c86fb0d1e4a1c04782b51c95023e203811d056a335c78d8eb120c64f0c08140718226050420384f308c21c0430b80a100d20a140388d6118ee356c01f848f1a6101c60898141080e13cc23087030c721c0430b80a100d20a140379287056a392c66b8f29023a4e142478dd080df0284018808f00e24ecc0378d611e820af479e406f811e047405080d7022a4e1403893b319ea0d240a0809d09e600b40708113006201bc20484610e02185c2478ddb1a620af46eb41158142023c03893b3006231dc67082bd19b901c60a080a101ae023c08e802d09e603840348cf501ce00e421682dd022600c4038811519c2335466c81930182051a08ac0710282028406b808f023a027401684f301c201a467a80e705ba01140898031270a05ac04f8ebb0d623d3c830811482d71f8420384610e02185c2478dd3080e118437d868f02d60754767409d886e02720b5c40708c21bec34787491c66075428690df1e4d01c605080d70fc2023c08e84f3005a038403482dd008a050408980311ac2336c78f8f411da201c47998021080e01542308d090df5056e248872080df0504089803109e635a47a78ebd00de101c104408f805a0494096933b0062028401680d701c201a416e804502f22adc09281850be6056c4768801011d0286016818d0cce05ac050810f008a00c40bd811d09e60614177826b0282237c08981c514d6080405b819b0302068455140a182d6043c02281b7054a0fbc1f380a0836f00b40b5810f030a0bbc009904707ca420a087c02d05ba0b4c08741a19b020a0a0adc045051a06140168031024a2adc0bc80fd061a06849a7815a834307d48268a3707f629520c9c40724fe003c1ab86fb1cce32ea0c2c02d05c20b9c023802d05ce06e20c0c5551cba345a0a0c18103760b740168031028235947a581130576036415e8f15008a3d141858179052e3cfc66f811d1e6e3ae40208dd8830306140a0c1bb028206020c2c1bb05ba00b401881a1032601140c241a1805a35940dd82dd005a00c40d0804501b206da0d0c1bb005a068415d81c1050a3c520e0c0b7005a068415d81c106163ec20e0c02d03420af406c81bb04d6044c145905103823a5c69093871ae907060dd82dd05ce00b40e083b904760a841f780a187ee019c05a819d0141070614b82dd03820304009859f14fe0a920e0cd3900ce28e20dbcd130382414414281fb1fe638bc018802d036e1bbc3fb9012837706ec01681a100d2036406b80e0837700b40dcd3e500d106de018802d1d42044c8138339036649242ae41a1805a00c47a54193805a00c486e418d8516043a0c0c0630301061606c8f4a8303016c0b1802d051600b40c081b500b646dc783915b06761dac0e44181805a35920b7c3e507de0fc41248013054a4c3a09fc5f9027d031602883c702de03140b8c05b017103160b7839d00c6047c5698add037200c40c28ae323621b8c37386a3099a01cc505874d15aa0b7456f83ff058a08b4118852d018a231c65940c5873a2b740dc91b10dc61a8c37086d5030a0ee456d823d0976031416287f1229d05be56e811f15a606e405a81e7016e0e7457185e323621b8437186d50e2e05c40b78ad710022b6c97c91dd09762b7c50582dd1ea22b543dd8ac682e30e740f385b90b6a165c56382010976282a0b7c0b715c614b498380051c7905b62e483fc822b15d408a4165806221ea04fc031013d056e0189464829f00c489b414b8062142a09fc031065104ce0188446825b00c49e340a1814204b2090c45b050104660d086de822b04640c640cd8286471a050c5fb053d026608d816e80670434065811f006611e40778e3d0132085c0548073033608540f540998066032c086847901de11b42c68585015211d400880b5042a0a1c04c890d02d60b540d08263053a08da019c10d0196047c05080cd022a004401881c7022600b423b846f0bfe07e400a821911c60e7474284b30065045605080cd01960e0c0ce80150a55028605080cd8246071a050c10d0512032c05083831c7a004456b8afb0ee20e7a050c193019611440088115035e02bc3b889cb029e1c9439886610cfe02849489091019a060208ac031023e071c09081150266090402d8f51033504ce0188143040a016c66241158196338c7a78ebd1cae104c08a84f1206e05244498292823f09ac086c2290113019c04481c700d200b49f280e10c4e1ab2044c067021a02242f9801102660ee417784e3110207bc2f9839d006238b408f910c82670434044839d00ce00440998165243e140c0e98e3d115a38b2099c10d038a019c054801100620fac08480890be60e745a08d0b001a4eb2098c067038e00b4087cd0b00d1043605c805b016d03de277934681cf17cc0188479036e142a059ce571ad23d3c943802b057618dc78c8617050a3c9c9428ce280ef03bc145405b80ee016c0598025010102ce03b805b026a00949f2809380d200a202dc22900ee0094059803101260d540b680e7051603dc486826124aa016c27f81f700e60e542a791590cce043414c800d042503de8fa820a81cf02cc1aa893900ba167c72e90a4812704c401880b3004a05c40ef805d04d601dc039801d01ee))) (q (q (ReplayFast.packedGroup 6 0x6cc011407f850a356a03acd69057a3d2202bcd4b057a3ada013c011000600c4000836d00ae009c0af80750966000c00081c3238e2f0c0af815d037e033c4c28457194229b203ac003006200045e1807100db000c96b402780ea01b402d810b0676009a036c00300da0db402b8031134101d6036803100be4782036c00306da015c001803100022f0c03683ff00e31d1c1ce835480db000c5e184bb0386471c1b484b71781017e02d81ae80af000c036805b00524144018800105120a1402b807123c238fc8f28575238e4b7402f8139198a0e0a038c00302be00c4036828920a200045e184b300ea01c4536407580060e1c9c581bf130901c600183690466471a036d051035d00d601a806d024600c4210940502d2076c038800302464ec485e848880e3326c0918031084250140b48013042e100400181db062a324c15282db05aa42f454f822480db008c03681b1280a085c018816104c901b60998217081d00d6013818b118204cc15d898a804b00949f28003084209ac09182ab0909009601189ab0a5209ec30f4023804a008c78c8031000204ec005803501b6500a035c0310001009601180250062395c0d783831e323d0c71e8ce302761e140358712804b008c78c8025035e00c400082bb00b635a2035c8930291009601184210246513c43a813280470054671806b006200040d78f4d004a35a48ed80231cae02b464780d7056a3cc2035cddd19c603e40898f4d00623d0c011800100d601a48978ebc80d309fc21b803d03ae118a011c069225e008c6714069806206bc01280030452015e7a687850165008e0278f4d1e8609fc6ee800d007a212c309802301aa4144034800b210a35a479d8227012e0104920860d1e4e015c76c92351e6101a6027800d00ea00c4000806b19ee009c0348f431df615dc03692c720a2262c6718161004200f413f8d811db2212c27a86130c82412c6b8810503a203ea036cf4303161d74671406983560f8a033c383035e071c10d81fc809f3ad403f8ebc809b01340848d0b1c7a003414589c2809b000c71e81c30062059c055824b259e003405f89b300f617bc07681d900c6274416984008097336c66a8c8b196e338c1158cd8808f000c1b64045801605da01cc003162e12cc589402980062432013cd29034a0a4477d400b80da00d400e40018002002c6704017998a067a000cddb19c20004099809f225e3d2c7a78ebb03963d02000cddb19c2008c72a80151e96148c6a88001036606b40808f4f1e1214840ff8f41085215643fb856f06323ce482d80971e4a12e401e8ebb03b6441c07b88728003395400a8d511e96376c670802301321bac792863721b6185c00b8f4f1e8209fc425800106663d1c1428d7c802f39546708ddb002a3d2c0ee8f4080173d0478b800b1caa106413d8ddb258a1a3431c80e51caa106401380eb0f1200a46a8400b9e82000c1148ddb1e2e0cdc13d8027007208e400b868d1e4a1864143800b009a044c31f800c80173c5c19b827b0016182201cc8df1e963c5c20a802981963d3a00bc0031e2e0cdc125813305da0a2c16381868007000c00b85f3005100b602c82b503c1005e0338039008a00b41738235025a176c2708003002e013c26e4039808a01a411a812d0bb6137c0a7800301f2005c01c803123c238fc6bf87352596426c0258a25001200ec928819923b60014a3f402d808a08d409685db09c6011c0344017805a00e40188401002a022401c8003006208d403480f902f201c42f9801701ce163c04884a303c901c6001806901f200e40018165038d01a60188039005a1002022c039006200b400a8400805b01142718069005a17cc0a5406980d2005402282d305ba04c2034c0150a12011416982e101960b742718069007200c415690bd08d216142388017115a497c25081f3023206442938013193605e411b85b719d501160338031008a01c401c8179000602d410a802880e30204177800300e20a941f7806701f200cc84140818006087c01c822e80e3000c07c8013223641941f29083011101a60348039006238fc03481430072000c01890d1280a03d407983e700260a9416e82d306a608440494069808a0b740444039826a00b603381c7000700b4001807100d233d408f803880e30224001805b01720b9c16e802d024a000c02d8069025a0ef4040816302de06d48ad811080d301a40b8800280df336c72787751e3d01a603483bb0006016c8db922d073a04d4018806f035e01c40da8e110ed101c6039800280df000c02d816303c501a601681b902e6000a01cc08100d1000e001806f027e00c401c82ef021e100201cc06f000600c416e8401008a456a001c003050a0222001c00300de41442728aff00720072001c02d00e203840014071828201c4037817f022613cc13582dd0142023c6b0809d18ed02866ad8e49250e18c4320812b056a3b3c0228f1a813b101c089803f24fe1c0430b848f1a62023e203811324fe1c0c31c86fb0c8210d40959287011e011471d40718282044c01884f319c2359c7928e55004209dc405406f8282044c01884f3014201bc6708d67004201c479282771e8202744058e54813b047404f8ebb1e9e072c6ed4071806233840a08285095a000a037c06f014205040388437086a040c6a58d5b023a0272081c141086a040c15a8f1a8207) (ReplayFast.packedGroup 6 0x3c2004027808a05ea00ac08b0027004c02d80150062050c0138001248602ec02440278286005401881af0092000200ac0150f3200c400081431c7a0124013809e802b004c0a18c888027050c02780310466004c043808900ce28a400a91db00020944135849f01421d845124089802600548ed91e1000247942ba808880cf005400991db23c2000404380a323ca15d40df80af0186019c00640a3810e0a2412840878066005400991db1c7e4784000804f028647942ba80af18e60e0a027c01300621cd200ac0130286005439a87cb0846508a00ac1430466004c01880cb144a000402781550029013e0008d3b016e51fc15d8a288027050ca02814320a200c4055804f0856286c82381c5037e004c92180a3040a4cd40a180871cba04f2043c14d031e0fc404340a382861eb4315919f028a0532027c1430156414401880011c7a028c0ab804f210a0d4404f40a3806200040a19051014a029c0278e871b5e0aec051404f9c7a29ac6f8800d27ca000457580ad1d7a013c7008196815b08e434286fd096e1f8a055c11d1149029e4708f1919a63c546e68e8724a23bb2052c031028641444d040a38286501400a40a19c8605546aa409f896e025204ec3c7008d026e00590d8813300c403bc4b30001000e001807680f3000c03c4097800603ba00cc0030031025600180aa8127000c0f640918006471a047c0030499022e001815e8113000c0664087800606a2024c0030091014e001805280ff000c1d6407580062612037c00315dd0196001848280bf000c3f9405d80062a3a02cc003155d015e001809480ab000c045404b80062ca2020c003167100fe0018b68807b000c043403780062c6a017c003156900b60018b608057000c5b8402180062f0200fc0031575005e0018bc4802b35846b28c770042005400f86190d1a1ce400b4021866e005e0078d58802b359400a8d5f002e34ec5d09223210a355200bc0151abe31dc00b800f0a3e00c49fb83470901005e6b08d651ad249440c18d54802b005c0078014802f35846b28c7704fe34ec5d081dd244635a40188d55001e148400b8dee802b35641108d651ac209e453581510d061a2438386850dfa00546b4868d0c3218b434780971ac2359463b81d50146356c00f811d03064b3c8b38a1b1aaa04840d18d56803f35940068d4b007a123a00acd610a5a143c2ba924514c209546aa80310102000469d83e10306352a007c06b003e00bc020800f1ad2008401b80151a76189c9d98285048a357a00ac04118ee35a40ee8d30801f008400f802f008200dc15a80150056003c13f811b03d218dc31a86330c2e1c1c37e9285005a0a5c06b8f1d1e4e15d4287831f08ca12cc530402d9e6207746e8400f856a00bc0078cd9052e335a007c2b5001e335c06b8cd4801f008400f802f008200dc0078ce2802b0ad4010801f005e010401b8055002a00b472b831b00ad00b6313912f04d60a140254015805e0ad402a8021002a007c0208037080e00fc01680570c4e44bc1428eaf1e4e072c6e740579c96035c7244055852e4ecc725403f9e7639342ba912f001a3acc0348dd2805b008400f802f008200dc00786ef1bb9008600f802f008200dc20384a7005a0ad47948f43052e035c3f08f331e3e143c21a8cdb004200fc02b8e4f225e414475a8dd5014e03540b08ed100aa056a02bc15501a610d420381e90eea499c318402d805e01046b0401f805e01040168d61005a00bc060801f08520d2c1218cf5002a010401b8407094e0ad41428e4f23c24e2c66d806f1e523c7c069928709560a5c111843520fe18c43178f3300ca0c12016c429005e0d2c1218cf5008200dc0168db11a62322c15a81e91ba218c414282970d1e373c0ea8dd2805b10a4017834b048609ac060801f19ea00540208037080e015c02c805d056a017c03a802d052e0bf466c402d856a00b46ba8cd680eb39343388e4a80bf129c0aa8e3f1c9a23bc725405d880e31dc5d0926d20b5016601784290696090c020807f005e10a41a58243056a0a1478e86711e35015e0018429005e0d2c1218cf5008200dc2538321015612cc25b828500ae392466a811b06fe3244004405786420d5c5d44041a45a017a01bc015005e3cfc1858d6501b20a5c79b8dd90dde337a017c0150082017c01b880d04d610a4253809b0112015c0178cdf1ca6016409b8f22805f0104044805f006e10a404d809106920c64203802f1c9233546e78f1d0236025c6c2805b1dfd00be020805f006e02441a48319094e015c0178ca31ca2393c6d88e4d012e075416583570d2a0e8435d830880af050c0ca805b1c2100be253804100be00dc406809106320d24135802f1b1603fa017c43500ba08342a88143058e1a5c66d8c8b19b200bc04b835704ae016c34c8cd10c5a06b40524041894e010402b8d3b1aca358c1588d5d01ae356c69880bd18ee2e846b083331b16488c0a18e3f1b8e355202bc041094e0af47288199281e3d1406b8f211b163372020d12f00ae005404480411aca358463b8d310396352a020c05719ea003403a8349011231dc6988d611ac6352c6af82b10082357406b8d5a80eb017c03a405799ea189c03182bd19ba375c79e8015050a3d1479086ef1e6a44bc1a48075057a015c0e58f3c80bf000c044805b00be00c400081630091022600590508103)) (q (ReplayFast.packedGroup 6 0x3600280030386003422c8039003d003601185390091002600180050026001c0e180370042007422b80270a72008c0218459003d001600980468007000c00380370086008c01f804102a606ac1f48045013606740044003802200cc0018007038d000e003802b0062000400f84070ade00b40028003005d001600380130ade00ac0188001003e101c023800500364dfc33c8665005a00bc13f800d005203f40de8016800f044c00380148073001c01c401b800e006a024c0070121011e003808a808b001c8be4043800e286a020c0070c7500fe00380f4807b001c4b9403b800e057201ac00714d900a60038a20804f001c5394025800e29e2010c00712d900760038a70802f001c523400f800e004c011802514a1001e0088047001e070c0038019000e003c0df80cb00ca0082007c033000d002e0df8016800f09d400781c5006e007407c828b07be001c02980f90016331c000803b06a2421401e40078016001c0b080b4803b003c6638001003e101c017802d038a15bc0158003801a18fc001400d803e00340348026801f00d40e380f1001600440b1801d02c20184014800f127100f64c582bb031500d60e38113198e000400f802f005600b4203875d001e00d200bd073001a005a01dc17f0099001e0c48006803f007c7294035803e391a017c01f1c9d00b600f8db08057007c65140279c6a007e0188027003e00da013c037005a003c02d802a803f009c065801f01c600bc6c7811b034d00ae015802f803e038c1c180cb149900ae00980e30192333431b868b081a007c5048001057600ac63b402d803e038c05d402b803e038c504800107024b141f6402781c60e0c00fc00f01c6007c0098037006200ac065802702260034258863f035a0a3a013c02b019600dc00f90850026038c0138043035a37546e68cc104a500ae01b801f01c606ba013ccfb035a020a00fd24300b6007c01b8031000202041f6401f806e038c4d540198196003c01340178032071a00ac019002a004c00b80310002071400884b3148205745398a7914da0da440240178062005a00cc03104ea06fc00b4007800e004400c801f1571006600880070026006450081170f89001e00381c50055007e00f80191579007e017802d00322a4c00f880500320da4558402f84ea00640098a04805b037c00cc019005a004c093402d803200bc068802c805f006401b803d111e1bb433f81cd005b09d406e4019803200bc13a802c805f00641fd8a90805b004c5014019805e00d406780370a723e745468539019e178c1039291100a1d1c10e80190cea16a42b8802c806b017401b865500b100be00381bf005500b627a80e8800f044c0038055022600c40168013000212cc502402d84ea001e008802d005e00141e68007073d00b601880010966001455c83cd0e8e059c1d08049156500ae0188001012612cc4c04027806a00da010c03707062b0c0d7401982da041a00bc0750001001e04e8095000a001c1fd801706d20082003c053003201c2002c00700a20014013809506c200b2013c051000e001404c8b5b06c22d92003c05100ce033c0e38049006e001c5b5803f08ce1714054827d03e22cd2003c05100ce033c02f804916220f3c370866d038e00dc003802b0152010440b804a800f003c033805100922c4408681c7006200ec067805f079e1b8c38b86e10daa02a4029835100e60be405a80b103ce214c59d4005800a013c03e4005808a04340028051038e00c4013801327da1b8435486d5009e29040368b6b162221dc5a78057051a01cc0034057a19a02a459d404f81320112003c007050a093a022c10d000a0144015803f00de013c146805100ae033c009808b008a031c03d807900b9011601880630089013e0288057019e47c437086d5038e43340548040800b014404e803100fe001403b8056800b013c028805f0062033c002800107a21b9c266806b011900160e38053000a00dc04d805b02e901fe028802700262904036807980e60012035c07b00f1013e028802700d6013c036c05f005601f45498de327d9013e0188001009e12cc02b404f838e00c4035800100c60144013806d009e200404a406d80be033c1e891a300f101ae0318005838e004402980b7000a00cc96e818f005224e4410406780fa026402b403b802601b4000402780a200ec4df8027136e1654049817d019e019c25982e50a7200da013c9bf012605f48a386e70e1e009c0f38085025225dc95b8da2804f021403f8031012605f40678027010e01ac4d24087810a050c3d087a502fa024c0978977007609b2042c01312c501fe10089a5012605f4067806b937e165c13e406780ce047c4d8406780a226d4061817d0126266c01b80a900a6025c4d293410cd21ba49f6914706c20e741aa89b28073024422b8074806f004401c8085006e0126400805b10e100de01b803100fe000201cc03900ce09d4024806a806f00dc0098039010e023c0ac91470dda19fc04487fb01890226009808f0112257401c8159063200dc0e180af06de115c1208578811302240df80c48113022401c408f807209d406280898e8e021e18c83aa80cf1d1c0624037806e031402ac01304ea022a01bc039041e004c045803700ce45c433e86e900a9019e08b808e80ab01540678272807300c401c8000809f014c04b8e3c808b) (q (ReplayFast.packedGroup 1 0x4c0018031000212cc01d40038012033c0038031000200dc00580050026000c0e18025007a115c65080348017000c0e1800d01f20064021800b001d) (ReplayFast.packedGroup 0 0x11000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30776 : (runProg 6 (evenMask 217) (s30776,get4 s30776 0) p30776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h68 h74 h76 h78 h88 h90 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u78 (R u76 Z785 76) 78) 79)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u75 := (R (R (R u76 (R (R Z613 u68 68) u74 74) 76) u80 80) u108 108)
  have u92 := (R (R (R u76 (R (R Z617 u68 68) u74 74) 76) u80 80) u108 108)
  have u77 := (R u79 (R u75 Z747 75) 79)
  have u71 := (R u79 (R u75 Z751 75) 79)
  have u95 := (R u79 (R u75 Z752 75) 79)
  have u111 := (R u79 (R u75 Z753 75) 79)
  have u28 := (R u92 Z1394 92)
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have good : Claims4 f s30776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4350,Z7813,(R u1 Z3 1)⟩,⟨(R u78 Z1534 78),Z5323,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u113 Z2539 113),(R Z6155 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,(R Z7134 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z320 15),Z4544,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1839 u40 40),(R Z5436 u91 91),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2694,(R Z6728 u68 68),Z2694,Z2694⟩,⟨Z3620,Z7262,Z3620,Z3620⟩⟩,⟨⟨Z936,Z4772,Z936,Z936⟩,⟨Z2089,(R (R Z5571 u90 90) u126 126),Z2089,Z2089⟩,⟨(R u104 Z2888 104),(R Z6840 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3799,(R (R Z7514 u24 24) u88 88),Z3799,Z3799⟩⟩,⟨⟨(R Z1150 u24 24),(R Z5221 u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2300,(R Z5773 u126 126),Z2300,Z2300⟩,⟨Z3099,Z6997,Z3099,Z3099⟩,⟨Z4034,Z7628,Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4400 u90 90) u107 107),(R Z7848 u108 108),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5342 u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2571 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3397,(R Z7161 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4582,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R Z1918 u102 102),Z5481,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6749 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3671,Z7290,Z3671,Z3671⟩⟩,⟨⟨(R u92 Z1005 92),(R Z4798 u126 126),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2140,(R Z5598 u91 91),Z2140,Z2140⟩,⟨(R u113 Z2947 113),(R (R Z6875 u68 68) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3849,(R (R Z7535 u24 24) u88 88),Z3849,Z3849⟩⟩,⟨⟨Z1293,(R Z5243 u91 91),Z1293,Z1293⟩,⟨(R u38 Z2350 38),Z5833,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3165 127),(R Z7028 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4209,Z7711,Z4209,Z4209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4454 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1758,(R Z5372 u126 126),Z1758,Z1758⟩,⟨(R u113 Z2623 113),Z6547,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,Z7200,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),Z4660,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u38 Z1946 38) u40 40),(R (R Z5514 u90 90) u91 91),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2792,(R Z6783 u68 68),Z2792,Z2792⟩,⟨Z3710,Z7350,Z3710,Z3710⟩⟩,⟨⟨Z1075,Z4855,Z1075,Z1075⟩,⟨Z2156,(R Z5671 u126 126),Z2156,Z2156⟩,⟨Z2984,Z6908,Z2984,Z2984⟩,⟨Z3878,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3878,Z3878⟩⟩,⟨⟨(R u92 Z1438 92),Z5269,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5861 u107 107) u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7052 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩,⟨(R Z4250 u126 126),(R Z7754 u108 108),(R Z4250 u126 126),(R Z4250 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),(R Z4510 u126 126),(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,⟨Z1797,Z5401,Z1797,Z1797⟩,⟨Z2670,(R Z6655 u108 108),Z2670,Z2670⟩,⟨Z3572,(R Z7222 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4700,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2064 104),(R Z5540 u90 90),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3758,Z7444,Z3758,Z3758⟩⟩,⟨⟨Z1107,Z5196,Z1107,Z1107⟩,⟨Z2243,(R Z5740 u107 107),Z2243,Z2243⟩,⟨(R u63 Z3025 63),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z3998 u91 91),Z7601,(R Z3998 u91 91),(R Z3998 u91 91)⟩⟩,⟨⟨(R (R Z1496 u77 77) u95 95),(R Z5300 u107 107),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨(R u49 Z2522 49),(R Z6023 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3266 63),(R Z7098 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩,⟨Z4298,(R Z7782 u108 108),Z4298,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4362,(R Z7834 u108 108),(R u1 Z7 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5328 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z6179 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7139 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R Z375 u40 40),(R Z4552 u126 126),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u104 Z1856 104),Z5454,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2698,(R (R Z6733 u68 68) u74 74),Z2698,Z2698⟩,⟨Z3637,(R Z7267 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z4777,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z2105,(R (R Z5575 u90 90) u107 107),Z2105,Z2105⟩,⟨(R u104 Z2902 104),(R Z6850 u68 68),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3826,(R (R Z7520 u24 24) u88 88),Z3826,Z3826⟩⟩,⟨⟨(R (R (R Z1176 u71 71) u88 88) u95 95),(R Z5225 u90 90),(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R (R Z1176 u71 71) u88 88) u95 95)⟩,⟨Z2318,(R (R Z5778 u107 107) u126 126),Z2318,Z2318⟩,⟨(R u92 Z3110 92),Z7001,(R u92 Z3110 92),(R u92 Z3110 92)⟩,⟨Z4042,Z7688,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4410 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5351 u91 91) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R (R Z7166 u74 74) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z630 15),Z4622,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1923,Z5491,Z1923,Z1923⟩,⟨Z2755,(R Z6755 u68 68),Z2755,Z2755⟩,⟨Z3680,(R (R Z7307 u24 24) u88 88),Z3680,Z3680⟩⟩,⟨⟨Z1025,(R Z4812 u126 126),Z1025,Z1025⟩,⟨Z2144,(R Z5605 u91 91),Z2144,Z2144⟩,⟨(R u113 Z2956 113),(R Z6881 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3860,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3860,Z3860⟩⟩,⟨⟨Z1297,(R Z5252 u107 107),Z1297,Z1297⟩,⟨(R u38 Z2356 38),(R (R Z5842 u107 107) u126 126),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3185,Z7032,Z3185,Z3185⟩,⟨Z4214,Z7728,Z4214,Z4214⟩⟩⟩,⟨⟨⟨Z160,(R Z4462 u91 91),Z160,Z160⟩,⟨(R Z1763 u102 102),Z5377,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),Z6563,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,(R (R Z7206 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z739 15),(R Z4672 u126 126),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1989,(R Z5522 u90 90),Z1989,Z1989⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z6789 u68 68),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,⟨Z3722,(R Z7389 u108 108),Z3722,Z3722⟩⟩,⟨⟨Z1083,(R Z4862 u107 107),Z1083,Z1083⟩,⟨Z2170,Z5713,Z2170,Z2170⟩,⟨Z2990,Z6916,Z2990,Z2990⟩,⟨Z3882,(R (R Z7563 u24 24) u88 88),Z3882,Z3882⟩⟩,⟨⟨Z1447,Z5273,Z1447,Z1447⟩,⟨(R Z2475 u40 40),(R (R Z5957 u68 68) u74 74),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3241 63),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩,⟨(R Z4262 u91 91),(R Z7759 u108 108),(R Z4262 u91 91),(R Z4262 u91 91)⟩⟩⟩,⟨⟨⟨(R u38 Z263 38),Z4522,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5405 u107 107),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2678,(R Z6679 u108 108),Z2678,Z2678⟩,⟨Z3578,Z7226,Z3578,Z3578⟩⟩,⟨⟨Z885,Z4712,Z885,Z885⟩,⟨(R u104 Z2074 104),(R Z5547 u90 90),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z2847 127),(R Z6809 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3762,(R Z7481 u108 108),Z3762,Z3762⟩⟩,⟨⟨Z1111,(R Z5202 u107 107),Z1111,Z1111⟩,⟨Z2248,Z5744,Z2248,Z2248⟩,⟨(R u127 Z3045 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4006,(R Z7607 u108 108),Z4006,Z4006⟩⟩,⟨⟨Z1501,Z5304,Z1501,Z1501⟩,⟨(R u113 Z2527 113),Z6063,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z7105 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩,⟨Z4306,(R Z7788 u108 108),Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4376 u90 90),Z7839,(R u1 Z18 1)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5333 u90 90),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2547 49),Z6203,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3345,(R Z7144 u74 74),Z3345,Z3345⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4566 u107 107),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u38 Z1874 38),Z5462,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2707 49),(R (R Z6738 u68 68) u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z7278 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z4781,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R Z2131 u73 73) u107 107),(R (R Z5580 u90 90) u126 126),(R (R Z2131 u73 73) u107 107),(R (R Z2131 u73 73) u107 107)⟩,⟨(R u49 Z2921 49),(R Z6855 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3830,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R (R Z1181 u71 71) u95 95),(R Z5230 u90 90),(R (R Z1181 u71 71) u95 95),(R (R Z1181 u71 71) u95 95)⟩,⟨Z2329,(R Z5785 u126 126),Z2329,Z2329⟩,⟨Z3124,Z7010,Z3124,Z3124⟩,⟨Z4190,Z7693,Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4418 u90 90) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1712,Z5359,Z1712,Z1712⟩,⟨Z2594,(R (R Z6387 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3488,(R Z7171 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z634 15),Z4636,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1932 38),(R (R Z5498 u107 107) u126 126),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2763 38),(R Z6761 u68 68),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3686,(R (R Z7312 u24 24) u88 88),Z3686,Z3686⟩⟩,⟨⟨Z1052,(R Z4822 u90 90),Z1052,Z1052⟩,⟨Z2148,Z5656,Z2148,Z2148⟩,⟨Z2972,(R (R (R Z6887 u24 24) u74 74) u88 88),Z2972,Z2972⟩,⟨Z3864,(R (R Z7545 u24 24) u88 88),Z3864,Z3864⟩⟩,⟨⟨Z1307,Z5258,Z1307,Z1307⟩,⟨(R u38 Z2365 38),Z5850,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3198,(R (R (R Z7039 u24 24) u74 74) u88 88),Z3198,Z3198⟩,⟨(R Z4230 u107 107),Z7738,(R Z4230 u107 107),(R Z4230 u107 107)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4472,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1773,(R Z5381 u126 126),Z1773,Z1773⟩,⟨Z2647,Z6587,Z2647,Z2647⟩,⟨Z3538,(R (R Z7211 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z768 15),(R Z4682 u107 107),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2002 u40 40),(R (R Z5531 u90 90) u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2808 63),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3730,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3730,Z3730⟩⟩,⟨⟨Z1093,Z4879,Z1093,Z1093⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5732 u107 107),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R Z3012 u126 126),(R Z6941 u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩,⟨Z3930,Z7587,Z3930,Z3930⟩⟩,⟨⟨Z1465,Z5285,Z1465,Z1465⟩,⟨(R Z2479 u40 40),(R Z5987 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3249 127),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩,⟨Z4272,Z7763,Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4532 u107 107),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1822,Z5413,Z1822,Z1822⟩,⟨Z2684,Z6703,Z2684,Z2684⟩,⟨Z3593,Z7246,Z3593,Z3593⟩⟩,⟨⟨Z902,(R Z4720 u126 126),Z902,Z902⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5559 u90 90),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2855,(R Z6814 u68 68),Z2855,Z2855⟩,⟨Z3767,(R (R Z7495 u24 24) u88 88),Z3767,Z3767⟩⟩,⟨⟨Z1121,Z5206,Z1121,Z1121⟩,⟨Z2256,(R Z5751 u126 126),Z2256,Z2256⟩,⟨Z3079,Z6970,Z3079,Z3079⟩,⟨Z4018,(R Z7618 u108 108),Z4018,Z4018⟩⟩,⟨⟨Z1507,(R Z5309 u126 126),Z1507,Z1507⟩,⟨(R u113 Z2531 113),(R Z6103 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R Z7122 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩,⟨(R Z4318 u91 91),Z7792,(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4392 u90 90),(R Z7843 u108 108),(R u65 Z29 65)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5337 u90 90),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2551 49),Z6223,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R Z7151 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z424 1),Z4574,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1897,(R Z5467 u107 107),Z1897,Z1897⟩,⟨(R u113 Z2732 113),(R (R Z6745 u68 68) u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,(R Z7285 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z980,(R Z4785 u90 90),Z980,Z980⟩,⟨Z2136,(R Z5584 u90 90),Z2136,Z2136⟩,⟨Z2935,(R (R Z6869 u68 68) u108 108),Z2935,Z2935⟩,⟨Z3842,(R (R Z7530 u24 24) u88 88),Z3842,Z3842⟩⟩,⟨⟨Z1260,(R (R Z5234 u90 90) u126 126),Z1260,Z1260⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z5822 u126 126),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R u63 Z3140 63),Z7015,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4200 u90 90),Z7702,(R Z4200 u90 90),(R Z4200 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4430 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1736,Z5366,Z1736,Z1736⟩,⟨(R u49 Z2606 49),Z6415,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3496,Z7187,Z3496,Z3496⟩⟩,⟨⟨(R (R u78 (R (R Z720 u74 74) u77 77) 78) u80 80),(R Z4648 u126 126),(R (R u78 (R (R Z720 u74 74) u77 77) 78) u80 80),(R (R u78 (R (R Z720 u74 74) u77 77) 78) u80 80)⟩,⟨(R u38 Z1942 38),(R Z5505 u126 126),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2770 38),(R Z6768 u68 68),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3701,(R (R Z7317 u24 24) u88 88),Z3701,Z3701⟩⟩,⟨⟨Z1070,(R Z4831 u91 91),Z1070,Z1070⟩,⟨Z2152,Z5660,Z2152,Z2152⟩,⟨Z2978,Z6902,Z2978,Z2978⟩,⟨Z3874,(R (R Z7555 u24 24) u88 88),Z3874,Z3874⟩⟩,⟨⟨(R Z1314 u28 28),Z5264,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u78 Z2381 78),(R (R Z5856 u107 107) u126 126),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3202,(R Z7045 u74 74),Z3202,Z3202⟩,⟨Z4239,(R Z7743 u108 108),Z4239,Z4239⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4494,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1787,(R Z5397 u107 107),Z1787,Z1787⟩,⟨Z2666,(R Z6611 u108 108),Z2666,Z2666⟩,⟨Z3553,Z7217,Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4692 u107 107) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2029 u71 71) u111 111),(R (R Z5536 u90 90) u107 107),(R (R Z2029 u71 71) u111 111),(R (R Z2029 u71 71) u111 111)⟩,⟨(R u63 Z2820 63),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3739,(R (R Z7410 u24 24) u88 88),Z3739,Z3739⟩⟩,⟨⟨(R Z1097 u24 24),Z4894,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2197,Z5736,Z2197,Z2197⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R Z6949 u24 24) u88 88),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩,⟨Z3988,Z7596,Z3988,Z3988⟩⟩,⟨⟨Z1478,Z5295,Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R Z6007 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩,⟨Z4286,Z7767,Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4539,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1832,(R Z5417 u126 126),Z1832,Z1832⟩,⟨Z2690,(R Z6721 u68 68),Z2690,Z2690⟩,⟨Z3616,Z7255,Z3616,Z3616⟩⟩,⟨⟨(R Z914 u90 90),Z4768,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2083,(R Z5567 u90 90),Z2083,Z2083⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6829 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3774,(R (R Z7499 u24 24) u88 88),Z3774,Z3774⟩⟩,⟨⟨(R Z1125 u88 88),Z5212,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2265 u12 12),Z5769,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3092,Z6992,Z3092,Z3092⟩,⟨(R Z4026 u107 107),(R Z7623 u108 108),(R Z4026 u107 107),(R Z4026 u107 107)⟩⟩,⟨⟨Z1515,(R Z5313 u90 90),Z1515,Z1515⟩,⟨(R u113 Z2535 113),(R Z6135 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),(R Z7128 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩,⟨Z4330,Z7806,Z4330,Z4330⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4354,Z7815,(R u1 Z4 1)⟩,⟨(R u78 Z1540 78),Z5325,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u113 Z2540 113),(R Z6159 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R Z7135 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z353,Z4546,Z353,Z353⟩,⟨(R Z1844 u40 40),(R Z5439 u91 91),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2695,(R Z6729 u68 68),Z2695,Z2695⟩,⟨Z3632,Z7263,Z3632,Z3632⟩⟩,⟨⟨Z940,Z4773,Z940,Z940⟩,⟨Z2095,(R (R Z5572 u90 90) u107 107),Z2095,Z2095⟩,⟨(R u104 Z2891 104),(R (R Z6843 u68 68) u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3800,(R (R Z7516 u24 24) u88 88),Z3800,Z3800⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z5222 u90 90) u91 91),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2304,(R Z5774 u107 107),Z2304,Z2304⟩,⟨(R u92 Z3101 92),Z6998,(R u92 Z3101 92),(R u92 Z3101 92)⟩,⟨Z4036,Z7629,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4404 u90 90),Z7850,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5345 u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),Z6315,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R Z7162 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R Z483 u12 12),Z4584,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1919 u102 102),Z5484,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,Z7291,Z3672,Z3672⟩⟩,⟨⟨(R u92 Z1011 92),Z4802,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2141,(R Z5601 u91 91),Z2141,Z2141⟩,⟨(R u113 Z2952 113),(R (R Z6876 u68 68) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3854,(R (R Z7536 u24 24) u88 88),Z3854,Z3854⟩⟩,⟨⟨Z1294,(R Z5245 u91 91),Z1294,Z1294⟩,⟨Z2351,(R Z5838 u107 107),Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R Z7029 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4210,(R Z7724 u108 108),Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R Z113 u11 11),(R Z4456 u91 91),(R Z113 u11 11),(R Z113 u11 11)⟩,⟨(R Z1759 u102 102),Z5374,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2624 113),(R Z6551 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,(R (R Z7202 u24 24) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z729 15),Z4664,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R (R Z5515 u90 90) u91 91) u107 107),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6784 u68 68),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3716,Z7352,Z3716,Z3716⟩⟩,⟨⟨Z1076,Z4856,Z1076,Z1076⟩,⟨Z2157,Z5710,Z2157,Z2157⟩,⟨Z2986,(R Z6912 u108 108),Z2986,Z2986⟩,⟨Z3879,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3879,Z3879⟩⟩,⟨⟨(R u92 (R u76 Z1439 76) 92),Z5270,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5870 u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩,⟨Z4254,Z7755,Z4254,Z4254⟩⟩⟩,⟨⟨⟨Z247,Z4514,Z247,Z247⟩,⟨(R Z1812 u107 107),(R Z5402 u126 126),(R Z1812 u107 107),(R Z1812 u107 107)⟩,⟨Z2671,Z6663,Z2671,Z2671⟩,⟨Z3574,Z7223,Z3574,Z3574⟩⟩,⟨⟨Z864,Z4704,Z864,Z864⟩,⟨(R u104 Z2065 104),(R (R Z5541 u90 90) u126 126),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2840 127),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3759,Z7450,Z3759,Z3759⟩⟩,⟨⟨Z1108,Z5197,Z1108,Z1108⟩,⟨Z2244,(R Z5741 u107 107),Z2244,Z2244⟩,⟨(R u63 Z3031 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨(R Z4000 u91 91),Z7602,(R Z4000 u91 91),(R Z4000 u91 91)⟩⟩,⟨⟨(R (R Z1497 u77 77) u95 95),(R Z5301 u107 107),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨(R u49 Z2524 49),Z6035,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7101 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩,⟨Z4299,Z7784,Z4299,Z4299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4366 u126 126),(R Z7835 u108 108),(R u1 Z9 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5329 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6191,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R Z7140 u74 74) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4560,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5457,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2699,(R (R (R (R Z6734 u24 24) u68 68) u74 74) u88 88),Z2699,Z2699⟩,⟨Z3639,Z7268,Z3639,Z3639⟩⟩,⟨⟨(R Z965 u91 91),(R Z4778 u107 107),(R Z965 u91 91),(R Z965 u91 91)⟩,⟨Z2107,(R (R (R Z5576 u90 90) u107 107) u126 126),Z2107,Z2107⟩,⟨(R Z2907 u88 88),(R (R Z6851 u68 68) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3827,(R (R Z7521 u24 24) u88 88),Z3827,Z3827⟩⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R Z5227 u90 90),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2319,Z5779,Z2319,Z2319⟩,⟨(R u92 Z3112 92),Z7003,(R u92 Z3112 92),(R u92 Z3112 92)⟩,⟨Z4044,Z7689,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4412 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5352,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2576 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3418,(R Z7167 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z631 15),Z4624,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u38 Z1929 38),Z5492,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2756 38),(R Z6756 u68 68),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3682,(R (R Z7309 u24 24) u88 88),Z3682,Z3682⟩⟩,⟨⟨Z1046,(R Z4815 u90 90),Z1046,Z1046⟩,⟨Z2145,(R Z5610 u91 91),Z2145,Z2145⟩,⟨(R u113 Z2958 113),(R Z6882 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3861,(R (R Z7542 u24 24) u88 88),Z3861,Z3861⟩⟩,⟨⟨Z1298,Z5254,Z1298,Z1298⟩,⟨(R u38 Z2359 38),Z5847,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3194,Z7034,Z3194,Z3194⟩,⟨Z4216,Z7729,Z4216,Z4216⟩⟩⟩,⟨⟨⟨Z164,(R Z4464 u91 91),Z164,Z164⟩,⟨Z1765,Z5378,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6571,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3528,(R (R Z7207 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u15 (R Z741 u11 11) 15),(R Z4676 u107 107),(R u15 (R Z741 u11 11) 15),(R u15 (R Z741 u11 11) 15)⟩,⟨(R Z1998 u40 40),(R Z5525 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z6790 u68 68),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,⟨Z3725,(R (R Z7400 u24 24) u88 88),Z3725,Z3725⟩⟩,⟨⟨Z1084,Z4864,Z1084,Z1084⟩,⟨Z2179,Z5715,Z2179,Z2179⟩,⟨Z2991,(R (R Z6918 u24 24) u88 88),Z2991,Z2991⟩,⟨Z3884,(R (R Z7564 u24 24) u88 88),Z3884,Z3884⟩⟩,⟨⟨Z1452,Z5274,Z1452,Z1452⟩,⟨(R Z2476 u40 40),(R (R Z5959 u68 68) u74 74),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3244 63),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩,⟨(R Z4264 u91 91),(R Z7760 u108 108),(R Z4264 u91 91),(R Z4264 u91 91)⟩⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4524,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1818,(R Z5406 u107 107),Z1818,Z1818⟩,⟨Z2680,(R Z6683 u108 108),Z2680,Z2680⟩,⟨Z3579,Z7239,Z3579,Z3579⟩⟩,⟨⟨Z887,Z4714,Z887,Z887⟩,⟨(R u104 Z2075 104),(R Z5548 u90 90),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z2849 127),(R Z6810 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3763,(R (R Z7490 u24 24) u88 88),Z3763,Z3763⟩⟩,⟨⟨Z1112,Z5203,Z1112,Z1112⟩,⟨Z2250,(R Z5746 u126 126),Z2250,Z2250⟩,⟨(R u127 Z3049 127),Z6962,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4008,Z7608,Z4008,Z4008⟩⟩,⟨⟨Z1502,(R Z5306 u126 126),Z1502,Z1502⟩,⟨(R u113 Z2528 113),Z6071,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R Z7106 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩,⟨(R Z4310 u126 126),(R Z7789 u108 108),(R Z4310 u126 126),(R Z4310 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4378 u90 90),Z7840,(R u65 Z20 65)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5334 u90 90) u107 107),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2548 49),Z6211,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R Z7146 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R (R (R Z400 u68 68) u71 71) u80 80) u88 88),(R Z4568 u107 107),(R (R (R (R Z400 u68 68) u71 71) u80 80) u88 88),(R (R (R (R Z400 u68 68) u71 71) u80 80) u88 88)⟩,⟨(R u38 Z1875 38),(R Z5463 u126 126),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2719 49),(R (R Z6739 u68 68) u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3645,Z7280,Z3645,Z3645⟩⟩,⟨⟨Z970,Z4782,Z970,Z970⟩,⟨(R (R Z2133 u73 73) u107 107),(R Z5581 u90 90),(R (R Z2133 u73 73) u107 107),(R (R Z2133 u73 73) u107 107)⟩,⟨(R u49 Z2926 49),(R Z6860 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3831,(R (R Z7527 u24 24) u88 88),Z3831,Z3831⟩⟩,⟨⟨Z1235,(R Z5231 u90 90),Z1235,Z1235⟩,⟨Z2338,(R Z5787 u126 126),Z2338,Z2338⟩,⟨(R u63 Z3126 63),(R Z7011 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R Z4197 u90 90),Z7694,(R Z4197 u90 90),(R Z4197 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4420 u90 90) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u38 Z1723 38),(R Z5362 u126 126),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2595 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3489,(R Z7172 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z717 78),Z4638,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u38 Z1933 38),(R Z5502 u126 126),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2767 38),(R Z6762 u68 68),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3688,(R (R Z7314 u24 24) u88 88),Z3688,Z3688⟩⟩,⟨⟨Z1053,(R Z4823 u90 90),Z1053,Z1053⟩,⟨Z2149,(R Z5657 u107 107),Z2149,Z2149⟩,⟨Z2975,(R (R Z6896 u74 74) u108 108),Z2975,Z2975⟩,⟨Z3866,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3866,Z3866⟩⟩,⟨⟨Z1308,Z5261,Z1308,Z1308⟩,⟨(R Z2371 u14 14),(R Z5851 u126 126),(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3199,(R Z7040 u74 74),Z3199,Z3199⟩,⟨Z4234,Z7739,Z4234,Z4234⟩⟩⟩,⟨⟨⟨Z194,Z4476,Z194,Z194⟩,⟨Z1774,(R Z5391 u107 107),Z1774,Z1774⟩,⟨Z2656,Z6591,Z2656,Z2656⟩,⟨Z3540,(R (R Z7212 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4684 u107 107),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2004 104),(R Z5532 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2811 63),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3732,(R (R Z7407 u24 24) u88 88),Z3732,Z3732⟩⟩,⟨⟨Z1094,Z4886,Z1094,Z1094⟩,⟨(R Z2187 u74 74),Z5733,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3013 u90 90) u126 126),Z6944,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,⟨Z3934,Z7588,Z3934,Z3934⟩⟩,⟨⟨Z1469,(R Z5292 u107 107),Z1469,Z1469⟩,⟨(R u104 Z2494 104),(R Z5991 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3250 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩,⟨Z4274,Z7764,Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4534,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1826,(R Z5414 u126 126),Z1826,Z1826⟩,⟨Z2686,(R (R Z6713 u68 68) u74 74),Z2686,Z2686⟩,⟨Z3613,Z7247,Z3613,Z3613⟩⟩,⟨⟨(R Z911 u90 90),(R Z4726 u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5560 u90 90) u107 107),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2859,(R Z6815 u68 68),Z2859,Z2859⟩,⟨Z3769,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3769,Z3769⟩⟩,⟨⟨Z1122,(R Z5207 u126 126),Z1122,Z1122⟩,⟨Z2259,Z5761,Z2259,Z2259⟩,⟨Z3083,Z6983,Z3083,Z3083⟩,⟨Z4020,Z7619,Z4020,Z4020⟩⟩,⟨⟨Z1509,Z5310,Z1509,Z1509⟩,⟨(R u113 Z2532 113),(R Z6111 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R (R Z7123 u74 74) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩,⟨Z4322,Z7794,Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4394 u90 90),(R Z7845 u108 108),(R u65 Z30 65)⟩,⟨(R u92 Z1645 92),(R Z5338 u90 90),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2568 113),Z6227,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3392,(R (R Z7158 u74 74) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u1 Z426 1),Z4575,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1911,Z5469,Z1911,Z1911⟩,⟨(R u113 Z2733 113),(R (R Z6746 u68 68) u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3654,(R Z7286 u108 108),Z3654,Z3654⟩⟩,⟨⟨Z986,Z4789,Z986,Z986⟩,⟨Z2137,(R (R Z5585 u90 90) u126 126),Z2137,Z2137⟩,⟨(R u113 Z2940 113),(R Z6871 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3843,(R (R Z7531 u24 24) u88 88),Z3843,Z3843⟩⟩,⟨⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5236 u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z5823 u107 107),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R u127 Z3162 127),Z7024,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4202 u91 91),Z7706,(R Z4202 u91 91),(R Z4202 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4432 u91 91),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1752,Z5369,Z1752,Z1752⟩,⟨(R u49 Z2610 49),Z6523,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R (R Z7188 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4652 u107 107),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u38 Z1943 38),(R Z5507 u126 126),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2773 38),(R Z6778 u68 68),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3703,(R (R Z7318 u24 24) u88 88),Z3703,Z3703⟩⟩,⟨⟨Z1071,Z4842,Z1071,Z1071⟩,⟨Z2153,(R Z5662 u126 126),Z2153,Z2153⟩,⟨Z2981,(R (R Z6903 u24 24) u88 88),Z2981,Z2981⟩,⟨Z3875,(R (R Z7556 u24 24) u88 88),Z3875,Z3875⟩⟩,⟨⟨(R (R Z1364 u11 11) u28 28),Z5265,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u78 Z2387 78),(R Z5857 u107 107),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3203,(R (R Z7048 u74 74) u108 108),Z3203,Z3203⟩,⟨Z4240,Z7744,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4498,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1788,Z5398,Z1788,Z1788⟩,⟨Z2667,Z6615,Z2667,Z2667⟩,⟨Z3560,Z7218,Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4694,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2061 104),(R Z5537 u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z2824 63),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3742,(R Z7418 u108 108),Z3742,Z3742⟩⟩,⟨⟨(R Z1099 u24 24),Z5193,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R Z2212 u11 11),(R Z5737 u126 126),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z6950 u24 24) u88 88),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩,⟨Z3990,Z7597,Z3990,Z3990⟩⟩,⟨⟨Z1480,Z5296,Z1480,Z1480⟩,⟨(R u49 Z2514 49),(R (R Z6011 u68 68) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨Z4288,Z7768,Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4540,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1833,(R Z5424 u90 90),Z1833,Z1833⟩,⟨Z2691,(R Z6722 u68 68),Z2691,Z2691⟩,⟨Z3617,Z7256,Z3617,Z3617⟩⟩,⟨⟨(R Z915 u90 90),Z4769,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2084,(R Z5568 u90 90),Z2084,Z2084⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6834 u68 68) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3793,(R (R Z7500 u24 24) u88 88),Z3793,Z3793⟩⟩,⟨⟨(R Z1126 u88 88),Z5215,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2266 u12 12),Z5770,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3093 u28 28),Z6993,(R Z3093 u28 28),(R Z3093 u28 28)⟩,⟨(R Z4028 u107 107),(R Z7624 u108 108),(R Z4028 u107 107),(R Z4028 u107 107)⟩⟩,⟨⟨Z1518,Z5316,Z1518,Z1518⟩,⟨(R u113 Z2536 113),(R Z6139 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R Z7131 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩,⟨Z4338,Z7807,Z4338,Z4338⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4356,Z7817,(R u1 Z5 1)⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z5326 u126 126),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2541,(R Z6163 u74 74),Z2541,Z2541⟩,⟨Z3319,(R Z7136 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z364,Z4548,Z364,Z364⟩,⟨(R u104 Z1845 104),Z5447,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2696,(R Z6730 u68 68),Z2696,Z2696⟩,⟨Z3633,Z7264,Z3633,Z3633⟩⟩,⟨⟨Z941,Z4774,Z941,Z941⟩,⟨Z2099,(R (R Z5573 u90 90) u107 107),Z2099,Z2099⟩,⟨(R u104 Z2897 104),(R Z6846 u68 68),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3813,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3813,Z3813⟩⟩,⟨⟨(R Z1154 u24 24),(R Z5223 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2316,(R Z5775 u107 107),Z2316,Z2316⟩,⟨(R u92 Z3106 92),Z6999,(R u92 Z3106 92),(R u92 Z3106 92)⟩,⟨Z4038,Z7631,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4406 u90 90),Z7851,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5348 u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R (R Z7164 u74 74) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z484 u14 14),(R Z4586 u126 126),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1920 u102 102),(R Z5488 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),(R Z6751 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3675,Z7292,Z3675,Z3675⟩⟩,⟨⟨(R (R Z1019 u68 68) u88 88),Z4806,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2142,(R (R Z5602 u91 91) u107 107),Z2142,Z2142⟩,⟨(R u113 Z2953 113),(R (R Z6877 u68 68) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3858,(R (R Z7537 u24 24) u88 88),Z3858,Z3858⟩⟩,⟨⟨Z1295,Z5247,Z1295,Z1295⟩,⟨(R u38 Z2353 38),(R Z5839 u107 107),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3175 u126 126),(R Z7030 u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩,⟨Z4211,(R Z7726 u108 108),Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z153,(R Z4458 u91 91),Z153,Z153⟩,⟨(R Z1760 u102 102),Z5375,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2632 113),Z6555,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R (R Z7204 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z732 15),Z4668,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z5519 u90 90) u91 91),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2801 u126 126),(R Z6785 u68 68),(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3718,(R Z7365 u108 108),Z3718,Z3718⟩⟩,⟨⟨Z1081,(R Z4858 u126 126),Z1081,Z1081⟩,⟨Z2167,(R Z5711 u107 107),Z2167,Z2167⟩,⟨Z2987,Z6914,Z2987,Z2987⟩,⟨Z3880,(R (R Z7561 u24 24) u88 88),Z3880,Z3880⟩⟩,⟨⟨(R u92 (R u76 Z1440 76) 92),(R Z5271 u107 107),(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5872 u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩,⟨(R Z4258 u90 90),Z7757,(R Z4258 u90 90),(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4515,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5403 u107 107),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2672,Z6667,Z2672,Z2672⟩,⟨Z3575,Z7224,Z3575,Z3575⟩⟩,⟨⟨Z875,(R Z4708 u126 126),Z875,Z875⟩,⟨(R u104 Z2066 104),(R Z5544 u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2841 127),(R Z6807 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3760,Z7458,Z3760,Z3760⟩⟩,⟨⟨Z1109,Z5198,Z1109,Z1109⟩,⟨Z2245,(R (R Z5742 u107 107) u126 126),Z2245,Z2245⟩,⟨(R u63 Z3035 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z4002,Z7604,Z4002,Z4002⟩⟩,⟨⟨(R (R Z1499 u77 77) u95 95),(R (R Z5302 u107 107) u126 126),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R u113 Z2525 113),Z6043,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R (R Z7102 u74 74) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩,⟨Z4302,Z7786,Z4302,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4372 u90 90) u91 91),(R Z7836 u108 108),(R u1 Z12 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5330 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z6195,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R Z7142 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4562,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1871,(R Z5458 u107 107),Z1871,Z1871⟩,⟨Z2700,(R (R Z6735 u68 68) u74 74),Z2700,Z2700⟩,⟨Z3641,Z7270,Z3641,Z3641⟩⟩,⟨⟨(R Z966 u67 67),Z4779,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z2108,(R Z5577 u90 90),Z2108,Z2108⟩,⟨Z2912,(R Z6853 u68 68),Z2912,Z2912⟩,⟨Z3828,(R (R Z7522 u24 24) u88 88),Z3828,Z3828⟩⟩,⟨⟨(R (R (R Z1179 u71 71) u88 88) u95 95),(R Z5228 u90 90),(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R (R Z1179 u71 71) u88 88) u95 95)⟩,⟨Z2326,Z5781,Z2326,Z2326⟩,⟨(R u92 Z3115 92),Z7006,(R u92 Z3115 92),(R u92 Z3115 92)⟩,⟨(R Z4046 u126 126),Z7691,(R Z4046 u126 126),(R Z4046 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4413 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5356,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3420,(R Z7168 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z632 15),(R Z4628 u107 107),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u38 Z1930 38),(R Z5493 u126 126),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2761 38),(R Z6758 u68 68),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3683,(R (R Z7310 u24 24) u88 88),Z3683,Z3683⟩⟩,⟨⟨Z1048,(R Z4816 u90 90),Z1048,Z1048⟩,⟨Z2146,(R Z5613 u91 91),Z2146,Z2146⟩,⟨Z2965,(R Z6883 u68 68),Z2965,Z2965⟩,⟨Z3862,(R (R Z7543 u24 24) u88 88),Z3862,Z3862⟩⟩,⟨⟨Z1305,Z5255,Z1305,Z1305⟩,⟨Z2360,Z5848,Z2360,Z2360⟩,⟨Z3195,Z7035,Z3195,Z3195⟩,⟨Z4222,Z7733,Z4222,Z4222⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4468 u91 91) u126 126),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1770,Z5379,Z1770,Z1770⟩,⟨(R u113 Z2636 113),Z6579,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3531,(R (R Z7209 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z766 15),(R Z4678 u107 107),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1999 u40 40),(R Z5529 u90 90),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z6791 u68 68),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3726,(R (R Z7401 u24 24) u88 88),Z3726,Z3726⟩⟩,⟨⟨Z1085,Z4866,Z1085,Z1085⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5716 u126 126),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2994,(R (R Z6932 u24 24) u88 88),Z2994,Z2994⟩,⟨Z3885,(R (R Z7565 u24 24) u88 88),Z3885,Z3885⟩⟩,⟨⟨Z1454,Z5275,Z1454,Z1454⟩,⟨Z2477,(R Z5963 u68 68),Z2477,Z2477⟩,⟨(R u63 Z3247 63),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩,⟨Z4266,(R Z7761 u108 108),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u78 Z281 78),Z4526,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1820,(R (R Z5407 u107 107) u126 126),Z1820,Z1820⟩,⟨Z2681,Z6691,Z2681,Z2681⟩,⟨Z3589,(R Z7243 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z888,Z4716,Z888,Z888⟩,⟨(R u104 Z2076 104),(R Z5549 u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2850 127),(R Z6812 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3764,(R (R Z7491 u24 24) u88 88),Z3764,Z3764⟩⟩,⟨⟨Z1119,Z5204,Z1119,Z1119⟩,⟨Z2253,Z5748,Z2253,Z2253⟩,⟨(R (R Z3068 u91 91) u107 107),Z6965,(R (R Z3068 u91 91) u107 107),(R (R Z3068 u91 91) u107 107)⟩,⟨Z4010,Z7609,Z4010,Z4010⟩⟩,⟨⟨Z1504,Z5307,Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z6079,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R Z7118 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩,⟨(R Z4312 u126 126),(R Z7790 u108 108),(R Z4312 u126 126),(R Z4312 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4380 u90 90),Z7841,(R u65 Z22 65)⟩,⟨(R Z1629 u28 28),(R Z5335 u90 90),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2549 49),(R Z6215 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R (R Z7147 u74 74) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z414 1),Z4572,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u38 Z1879 38),Z5465,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2727 113),(R (R Z6740 u68 68) u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3647,Z7281,Z3647,Z3647⟩⟩,⟨⟨Z973,(R Z4783 u126 126),Z973,Z973⟩,⟨(R Z2134 u73 73),(R Z5582 u90 90),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u49 Z2929 49),(R Z6861 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3832,(R (R Z7528 u24 24) u88 88),Z3832,Z3832⟩⟩,⟨⟨Z1236,(R Z5232 u90 90),Z1236,Z1236⟩,⟨(R (R Z2343 u77 77) u111 111),(R Z5788 u126 126),(R (R Z2343 u77 77) u111 111),(R (R Z2343 u77 77) u111 111)⟩,⟨(R u63 Z3127 63),Z7012,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4198 u90 90),Z7696,(R Z4198 u90 90),(R Z4198 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4424 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u38 Z1724 38),Z5363,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u49 Z2597 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R (R Z7174 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R (R u78 (R (R Z718 u74 74) u77 77) 78) u80 80),Z4640,(R (R u78 (R (R Z718 u74 74) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u74 74) u77 77) 78) u80 80)⟩,⟨(R u38 Z1934 38),Z5503,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2768,(R Z6763 u68 68),Z2768,Z2768⟩,⟨Z3697,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3697,Z3697⟩⟩,⟨⟨Z1058,(R Z4824 u90 90),Z1058,Z1058⟩,⟨Z2150,Z5658,Z2150,Z2150⟩,⟨Z2976,(R Z6898 u74 74),Z2976,Z2976⟩,⟨Z3868,(R (R Z7553 u24 24) u88 88),Z3868,Z3868⟩⟩,⟨⟨(R Z1310 u28 28),(R Z5262 u107 107),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2375,(R Z5853 u107 107),Z2375,Z2375⟩,⟨Z3200,(R Z7043 u74 74),Z3200,Z3200⟩,⟨Z4237,Z7740,Z4237,Z4237⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4482,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1785,Z5393,Z1785,Z1785⟩,⟨Z2664,Z6595,Z2664,Z2664⟩,⟨Z3542,(R (R Z7213 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4686 u107 107),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2006 104),(R Z5534 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3733,(R (R Z7408 u24 24) u88 88),Z3733,Z3733⟩⟩,⟨⟨Z1095,Z4887,Z1095,Z1095⟩,⟨(R (R Z2188 u74 74) u108 108),Z5734,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R Z6946 u24 24) u88 88),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩,⟨Z3982,Z7591,Z3982,Z3982⟩⟩,⟨⟨Z1470,Z5293,Z1470,Z1470⟩,⟨(R (R (R Z2503 u80 80) u108 108) u111 111),(R Z5995 u68 68),(R (R (R Z2503 u80 80) u108 108) u111 111),(R (R (R Z2503 u80 80) u108 108) u111 111)⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩,⟨Z4276,Z7765,Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4536,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1827,Z5415,Z1827,Z1827⟩,⟨Z2687,(R Z6714 u68 68),Z2687,Z2687⟩,⟨Z3614,Z7249,Z3614,Z3614⟩⟩,⟨⟨(R Z912 u90 90),(R Z4728 u126 126),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5564 u90 90),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2860,(R Z6816 u68 68),Z2860,Z2860⟩,⟨Z3771,(R (R Z7497 u24 24) u88 88),Z3771,Z3771⟩⟩,⟨⟨(R Z1123 u88 88),(R Z5208 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2263,Z5766,Z2263,Z2263⟩,⟨Z3085,Z6986,Z3085,Z3085⟩,⟨Z4022,Z7620,Z4022,Z4022⟩⟩,⟨⟨Z1511,(R Z5311 u126 126),Z1511,Z1511⟩,⟨(R u113 Z2533 113),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3296 127),(R Z7126 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩,⟨Z4326,Z7795,Z4326,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R Z4396 u90 90),(R Z7846 u108 108),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R Z5339 u90 90) u126 126),(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2569 113),Z6259,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3393,(R Z7159 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4576,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1912,Z5471,Z1912,Z1912⟩,⟨(R u113 Z2738 113),(R (R Z6747 u68 68) u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,Z7287,Z3661,Z3661⟩⟩,⟨⟨(R u92 Z998 92),Z4795,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2138,(R (R Z5586 u90 90) u126 126),Z2138,Z2138⟩,⟨(R u113 Z2943 113),(R Z6873 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3847,(R (R Z7533 u24 24) u88 88),Z3847,Z3847⟩⟩,⟨⟨(R (R (R Z1285 u73 73) u90 90) u91 91),(R Z5237 u91 91),(R (R (R Z1285 u73 73) u90 90) u91 91),(R (R (R Z1285 u73 73) u90 90) u91 91)⟩,⟨Z2348,(R Z5824 u107 107),Z2348,Z2348⟩,⟨(R u127 Z3163 127),Z7025,(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R Z4204 u91 91),Z7708,(R Z4204 u91 91),(R Z4204 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4448 u91 91) u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1753,Z5370,Z1753,Z1753⟩,⟨(R u113 Z2621 113),Z6535,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z7191,Z3500,Z3500⟩⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u80 80),Z4654,(R (R u78 (R Z723 u74 74) 78) u80 80),(R (R u78 (R Z723 u74 74) 78) u80 80)⟩,⟨(R u38 Z1944 38),(R Z5508 u126 126),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2775,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2775,Z2775⟩,⟨Z3704,(R (R Z7319 u24 24) u88 88),Z3704,Z3704⟩⟩,⟨⟨Z1072,Z4849,Z1072,Z1072⟩,⟨Z2154,Z5665,Z2154,Z2154⟩,⟨Z2982,Z6904,Z2982,Z2982⟩,⟨Z3876,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3876,Z3876⟩⟩,⟨⟨(R (R Z1366 u11 11) u28 28),Z5266,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z5858 u107 107),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3232 63),(R Z7050 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩,⟨Z4242,Z7746,Z4242,Z4242⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4500,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1789,Z5399,Z1789,Z1789⟩,⟨Z2668,Z6619,Z2668,Z2668⟩,⟨Z3563,Z7219,Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4696,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2062 104),(R Z5538 u90 90),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z2826 63),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3747,Z7441,Z3747,Z3747⟩⟩,⟨⟨(R Z1100 u24 24),(R Z5194 u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2214 u11 11),(R Z5738 u107 107),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u63 Z3023 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R Z3994 u90 90),Z7599,(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩,⟨⟨Z1482,(R Z5297 u126 126),Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R Z6015 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R (R (R Z7094 u24 24) u74 74) u88 88),Z3264,Z3264⟩,⟨(R Z4290 u107 107),Z7773,(R Z4290 u107 107),(R Z4290 u107 107)⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4542,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1834,(R Z5427 u90 90),Z1834,Z1834⟩,⟨Z2692,(R Z6723 u68 68),Z2692,Z2692⟩,⟨Z3618,Z7257,Z3618,Z3618⟩⟩,⟨⟨Z917,(R Z4770 u90 90),Z917,Z917⟩,⟨Z2086,(R Z5569 u90 90),Z2086,Z2086⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6836 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3794,(R (R Z7512 u24 24) u88 88),Z3794,Z3794⟩⟩,⟨⟨(R Z1128 u88 88),Z5218,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2267 u12 12),Z5771,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3094 u28 28),Z6995,(R Z3094 u28 28),(R Z3094 u28 28)⟩,⟨Z4030,(R Z7626 u108 108),Z4030,Z4030⟩⟩,⟨⟨Z1528,Z5317,Z1528,Z1528⟩,⟨(R u113 Z2537 113),(R Z6147 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),(R (R Z7132 u74 74) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩,⟨Z4342,(R Z7810 u108 108),Z4342,Z4342⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4358,(R Z7833 u108 108),(R u1 Z6 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5327 u90 90) u91 91),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z6175,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z7137 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R Z374 u24 24),(R Z4550 u126 126),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u104 Z1850 104),Z5450,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2697,(R (R Z6731 u68 68) u74 74),Z2697,Z2697⟩,⟨Z3635,Z7266,Z3635,Z3635⟩⟩,⟨⟨Z950,Z4776,Z950,Z950⟩,⟨Z2104,(R (R Z5574 u90 90) u107 107),Z2104,Z2104⟩,⟨(R u104 Z2899 104),(R Z6847 u68 68),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3823,(R (R Z7519 u24 24) u88 88),Z3823,Z3823⟩⟩,⟨⟨Z1168,(R Z5224 u90 90),Z1168,Z1168⟩,⟨Z2317,(R Z5777 u107 107),Z2317,Z2317⟩,⟨Z3108,Z7000,Z3108,Z3108⟩,⟨Z4040,Z7632,Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4408 u90 90),Z7852,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5349 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2574 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3413,(R (R Z7165 u74 74) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4588 u126 126),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R Z1922 u102 102),Z5490,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,(R Z6753 u68 68),Z2753,Z2753⟩,⟨Z3677,(R (R Z7293 u24 24) u88 88),Z3677,Z3677⟩⟩,⟨⟨Z1023,Z4810,Z1023,Z1023⟩,⟨Z2143,(R Z5604 u91 91),Z2143,Z2143⟩,⟨(R u113 Z2955 113),(R Z6878 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3859,(R (R Z7538 u24 24) u88 88),Z3859,Z3859⟩⟩,⟨⟨Z1296,Z5248,Z1296,Z1296⟩,⟨Z2354,(R Z5841 u107 107),Z2354,Z2354⟩,⟨Z3182,Z7031,Z3182,Z3182⟩,⟨Z4212,Z7727,Z4212,Z4212⟩⟩⟩,⟨⟨⟨Z154,(R Z4460 u91 91),Z154,Z154⟩,⟨(R Z1761 u102 102),(R Z5376 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2633 113),Z6559,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,(R (R Z7205 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z734 15),(R Z4670 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1977,(R Z5521 u90 90),Z1977,Z1977⟩,⟨(R Z2802 u102 102),(R (R Z6788 u68 68) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3719,Z7368,Z3719,Z3719⟩⟩,⟨⟨Z1082,Z4861,Z1082,Z1082⟩,⟨Z2168,Z5712,Z2168,Z2168⟩,⟨Z2989,Z6915,Z2989,Z2989⟩,⟨Z3881,(R (R Z7562 u24 24) u88 88),Z3881,Z3881⟩⟩,⟨⟨(R u92 (R (R Z1442 u90 90) u91 91) 92),Z5272,(R u92 (R (R Z1442 u90 90) u91 91) 92),(R u92 (R (R Z1442 u90 90) u91 91) 92)⟩,⟨Z2454,(R Z5955 u68 68),Z2454,Z2454⟩,⟨(R u63 Z3239 63),(R Z7080 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩,⟨(R Z4260 u90 90),Z7758,(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨(R u38 Z260 38),Z4516,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5404 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2673,(R Z6675 u108 108),Z2673,Z2673⟩,⟨Z3577,Z7225,Z3577,Z3577⟩⟩,⟨⟨Z882,Z4710,Z882,Z882⟩,⟨(R u104 Z2073 104),(R (R Z5545 u90 90) u107 107),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z2846 127),(R Z6808 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3761,Z7462,Z3761,Z3761⟩⟩,⟨⟨Z1110,Z5200,Z1110,Z1110⟩,⟨Z2247,Z5743,Z2247,Z2247⟩,⟨(R u63 Z3037 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4004,Z7606,Z4004,Z4004⟩⟩,⟨⟨Z1500,Z5303,Z1500,Z1500⟩,⟨(R u113 Z2526 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z7104 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩,⟨Z4304,(R Z7787 u108 108),Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4374 u90 90),Z7837,(R u1 Z15 1)⟩,⟨Z1606,(R Z5332 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6199,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3342,(R Z7143 u74 74),Z3342,Z3342⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4564,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u38 Z1873 38),Z5461,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2706 49),(R (R Z6737 u68 68) u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,Z7271,Z3642,Z3642⟩⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z4780,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z2115,(R Z5579 u90 90),Z2115,Z2115⟩,⟨(R u49 Z2920 49),(R Z6854 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3829,(R (R Z7523 u24 24) u88 88),Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R Z5229 u90 90) u107 107),(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R (R Z1180 u71 71) u88 88) u95 95)⟩,⟨Z2327,Z5784,Z2327,Z2327⟩,⟨(R Z3118 u108 108),Z7007,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R Z4048 u126 126),(R Z7692 u108 108),(R Z4048 u126 126),(R Z4048 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4415 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5357 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2593,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2593,Z2593⟩,⟨Z3465,(R Z7170 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z633 15),Z4634,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u38 Z1931 38),(R Z5496 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2762,(R (R Z6759 u68 68) u108 108),Z2762,Z2762⟩,⟨Z3684,(R (R Z7311 u24 24) u88 88),Z3684,Z3684⟩⟩,⟨⟨Z1051,(R Z4819 u90 90),Z1051,Z1051⟩,⟨Z2147,Z5653,Z2147,Z2147⟩,⟨Z2971,(R Z6884 u74 74),Z2971,Z2971⟩,⟨Z3863,(R (R Z7544 u24 24) u88 88),Z3863,Z3863⟩⟩,⟨⟨Z1306,Z5256,Z1306,Z1306⟩,⟨(R u38 Z2362 38),(R Z5849 u126 126),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3196,Z7036,Z3196,Z3196⟩,⟨Z4226,(R Z7736 u108 108),Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4470,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1772,Z5380,Z1772,Z1772⟩,⟨Z2645,(R Z6583 u108 108),Z2645,Z2645⟩,⟨Z3536,(R (R (R Z7210 u24 24) u88 88) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z767 15),(R Z4680 u107 107),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),(R Z5530 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2806,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2806,Z2806⟩,⟨Z3729,(R (R Z7402 u24 24) u88 88),Z3729,Z3729⟩⟩,⟨⟨Z1086,(R Z4867 u126 126),Z1086,Z1086⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5731 u126 126),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3005,Z6935,Z3005,Z3005⟩,⟨Z3886,(R (R Z7566 u24 24) u88 88),Z3886,Z3886⟩⟩,⟨⟨Z1464,(R Z5276 u126 126),Z1464,Z1464⟩,⟨(R Z2478 u40 40),(R (R (R Z5975 u24 24) u68 68) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩,⟨Z4270,(R Z7762 u108 108),Z4270,Z4270⟩⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4528,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1821,Z5412,Z1821,Z1821⟩,⟨Z2683,Z6695,Z2683,Z2683⟩,⟨Z3591,Z7245,Z3591,Z3591⟩⟩,⟨⟨Z889,(R Z4718 u126 126),Z889,Z889⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5550 u90 90) u126 126),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z2852 127),(R (R Z6813 u68 68) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3765,(R (R Z7492 u24 24) u88 88),Z3765,Z3765⟩⟩,⟨⟨Z1120,Z5205,Z1120,Z1120⟩,⟨Z2254,(R Z5749 u126 126),Z2254,Z2254⟩,⟨Z3071,Z6968,Z3071,Z3071⟩,⟨Z4012,Z7611,Z4012,Z4012⟩⟩,⟨⟨Z1505,Z5308,Z1505,Z1505⟩,⟨(R u113 Z2530 113),(R Z6083 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z7119 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩,⟨(R Z4314 u90 90),Z7791,(R Z4314 u90 90),(R Z4314 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4384 u90 90),Z7842,(R u65 Z23 65)⟩,⟨(R Z1630 u24 24),(R Z5336 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),Z6219,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R Z7150 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z415 1),Z4573,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u38 Z1880 38),Z5466,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2731 113),(R (R (R Z6743 u68 68) u74 74) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,(R Z7284 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z974,Z4784,Z974,Z974⟩,⟨(R (R Z2135 u73 73) u107 107),(R (R Z5583 u90 90) u126 126),(R (R Z2135 u73 73) u107 107),(R (R Z2135 u73 73) u107 107)⟩,⟨(R u49 Z2932 49),(R Z6862 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3841,(R (R Z7529 u24 24) u88 88),Z3841,Z3841⟩⟩,⟨⟨Z1259,(R Z5233 u90 90),Z1259,Z1259⟩,⟨(R (R Z2344 u77 77) u111 111),Z5819,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R u63 Z3128 63),Z7014,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4199 u90 90),Z7697,(R Z4199 u90 90),(R Z4199 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4426 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u38 Z1729 38),Z5365,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2598 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,Z7177,Z3495,Z3495⟩⟩,⟨⟨(R (R u78 (R (R Z719 u74 74) u77 77) 78) u80 80),(R Z4646 u126 126),(R (R u78 (R (R Z719 u74 74) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u74 74) u77 77) 78) u80 80)⟩,⟨(R u38 Z1941 38),Z5504,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2769 38),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3699,(R (R Z7316 u24 24) u88 88),Z3699,Z3699⟩⟩,⟨⟨Z1063,(R (R Z4825 u90 90) u126 126),Z1063,Z1063⟩,⟨Z2151,Z5659,Z2151,Z2151⟩,⟨Z2977,(R Z6900 u74 74),Z2977,Z2977⟩,⟨Z3873,(R (R Z7554 u24 24) u88 88),Z3873,Z3873⟩⟩,⟨⟨(R Z1311 u28 28),Z5263,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u78 Z2378 78),(R Z5854 u107 107),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3201,(R Z7044 u74 74),Z3201,Z3201⟩,⟨Z4238,Z7742,Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4492 u107 107),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1786,(R Z5396 u126 126),Z1786,Z1786⟩,⟨Z2665,Z6607,Z2665,Z2665⟩,⟨Z3543,(R (R Z7214 u24 24) u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4688 u107 107),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2009 104),(R Z5535 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2815 63),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3735,(R (R Z7409 u24 24) u88 88),Z3735,Z3735⟩⟩,⟨⟨Z1096,(R Z4888 u126 126),Z1096,Z1096⟩,⟨Z2191,Z5735,Z2191,Z2191⟩,⟨(R Z3015 u90 90),(R (R Z6948 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z3986,Z7595,Z3986,Z3986⟩⟩,⟨⟨Z1471,Z5294,Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R Z5999 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩,⟨Z4282,Z7766,Z4282,Z4282⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4538,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1828,(R Z5416 u126 126),Z1828,Z1828⟩,⟨Z2689,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2689,Z2689⟩,⟨Z3615,Z7253,Z3615,Z3615⟩⟩,⟨⟨Z913,(R Z4732 u126 126),Z913,Z913⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5566 u90 90) u107 107),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z2880 u40 40),(R Z6817 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3773,(R (R Z7498 u24 24) u88 88),Z3773,Z3773⟩⟩,⟨⟨(R Z1124 u88 88),Z5211,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2264 u12 12),(R Z5768 u107 107),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3088,Z6990,Z3088,Z3088⟩,⟨Z4024,Z7622,Z4024,Z4024⟩⟩,⟨⟨Z1513,(R Z5312 u126 126),Z1513,Z1513⟩,⟨(R u113 Z2534 113),(R Z6131 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),(R Z7127 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩,⟨Z4328,Z7805,Z4328,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4398 u90 90) u107 107),(R Z7847 u108 108),Z35⟩,⟨Z1659,(R Z5341 u91 91),Z1659,Z1659⟩,⟨(R u113 Z2570 113),Z6283,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,(R Z7160 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4580,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1913,(R Z5472 u126 126),Z1913,Z1913⟩,⟨(R u113 Z2739 113),(R Z6748 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,Z7288,Z3665,Z3665⟩⟩,⟨⟨Z1000,Z4796,Z1000,Z1000⟩,⟨Z2139,(R Z5587 u91 91),Z2139,Z2139⟩,⟨(R u113 Z2946 113),(R (R Z6874 u68 68) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3848,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3848,Z3848⟩⟩,⟨⟨(R (R Z1286 u73 73) u90 90),(R (R Z5241 u91 91) u107 107),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2349,Z5828,Z2349,Z2349⟩,⟨(R u127 Z3164 127),Z7026,(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4206,Z7709,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4452 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1754,Z5371,Z1754,Z1754⟩,⟨(R u113 Z2622 113),Z6539,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,(R Z7197 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z726 15),Z4656,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u38 Z1945 38) u40 40),(R (R Z5510 u90 90) u91 91),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2783,(R Z6780 u68 68),Z2783,Z2783⟩,⟨Z3706,Z7331,Z3706,Z3706⟩⟩,⟨⟨Z1074,(R Z4853 u107 107),Z1074,Z1074⟩,⟨Z2155,Z5668,Z2155,Z2155⟩,⟨Z2983,Z6906,Z2983,Z2983⟩,⟨Z3877,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3877,Z3877⟩⟩,⟨⟨(R u92 (R u76 Z1437 76) 92),(R Z5267 u126 126),(R u92 (R u76 Z1437 76) 92),(R u92 (R u76 Z1437 76) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5859 u107 107) u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7051 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩,⟨Z4246,Z7747,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4502,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1791,Z5400,Z1791,Z1791⟩,⟨Z2669,Z6623,Z2669,Z2669⟩,⟨Z3566,Z7221,Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4698,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2063 104),(R Z5539 u90 90),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2834 127),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3756,Z7442,Z3756,Z3756⟩⟩,⟨⟨(R Z1102 u24 24),(R Z5195 u91 91),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2215 u11 11),(R Z5739 u107 107),(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R u63 Z3024 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z3996 u90 90),(R Z7600 u108 108),(R Z3996 u90 90),(R Z3996 u90 90)⟩⟩,⟨⟨(R (R Z1494 u77 77) u95 95),(R Z5299 u107 107),(R (R Z1494 u77 77) u95 95),(R (R Z1494 u77 77) u95 95)⟩,⟨(R u49 Z2517 49),(R Z6019 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3265 63),(R Z7097 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩,⟨Z4294,Z7774,Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4543,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1838,(R Z5429 u90 90),Z1838,Z1838⟩,⟨Z2693,(R (R Z6726 u68 68) u108 108),Z2693,Z2693⟩,⟨Z3619,(R Z7260 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z922,(R Z4771 u91 91),Z922,Z922⟩,⟨Z2087,(R Z5570 u90 90),Z2087,Z2087⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6837 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3797,(R (R Z7513 u24 24) u88 88),Z3797,Z3797⟩⟩,⟨⟨Z1129,Z5220,Z1129,Z1129⟩,⟨Z2295,Z5772,Z2295,Z2295⟩,⟨(R Z3096 u28 28),(R Z6996 u108 108),(R Z3096 u28 28),(R Z3096 u28 28)⟩,⟨Z4032,Z7627,Z4032,Z4032⟩⟩,⟨⟨(R u78 Z1529 78),(R Z5321 u107 107),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u113 Z2538 113),(R (R Z6151 u74 74) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3316 u126 126),(R Z7133 u74 74),(R Z3316 u126 126),(R Z3316 u126 126)⟩,⟨Z4344,(R Z7811 u108 108),Z4344,Z4344⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30776 ok30776)
