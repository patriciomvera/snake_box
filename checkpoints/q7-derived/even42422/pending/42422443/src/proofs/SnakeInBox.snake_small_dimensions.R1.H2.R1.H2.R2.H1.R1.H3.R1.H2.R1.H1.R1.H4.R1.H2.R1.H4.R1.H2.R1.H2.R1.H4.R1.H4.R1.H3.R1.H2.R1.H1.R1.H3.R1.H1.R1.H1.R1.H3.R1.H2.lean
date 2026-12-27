import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s41631 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490065) (lf 8707755023276515573828) (lf 90117)) (node (lf 1564823) (lf 123157516910646) (lf 1564823) (lf 1564823)) (node (lf 128657491869899) (lf 990896933328093234) (lf 128657491869899) (lf 128657491869899)) (node (lf 1117024664621465828) (lf 7748380189865518874644) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1006739467) (lf 3244363) (lf 1006739467) (lf 1006739467)) (node (lf 15637881001) (lf 131956025983066) (lf 15637881001) (lf 15637881001)) (node (lf 1089988771796639890) (lf 1004413780866187334) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419347177) (lf 6789167522324991524902) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114909770817673) (lf 3539321) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825623061) (lf 122604942131212) (lf 3825623061) (lf 3825623061)) (node (lf 104576584825608357357895706) (lf 747672308155727880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259515496) (lf 891813885987192880) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85232590957988797898440714) (lf 119857237147676) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 7010609527555859234970) (lf 1004417077253636134) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101206689) (lf 8560181037701221892104) (lf 15101206689) (lf 15101206689)) (node (lf 9445872513900345131196) (lf 7453331383668640809016) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 9002947965552190685254) (lf 1409392645)) (node (lf 1384581) (lf 123157785346106) (lf 1384581) (lf 1384581)) (node (lf 131405532717199) (lf 891813887665029176) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 1062930883168043028) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548459) (lf 105015709261880) (lf 1548459) (lf 1548459)) (node (lf 12544308434414017740820) (lf 1099000918181838922) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16846332147) (lf 8707691956389057855526) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 6715371526736136437776) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 1044957718492545036) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 8560054936911655288840) (lf 1810525) (lf 1810525)) (node (lf 16712114361) (lf 891820483057057840) (lf 16712114361) (lf 16712114361))) (node (node (lf 51129237020685) (lf 8855419025868775440412) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 882810541734133802) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 666609713886167052) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 8560181064089500958776) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 2617368583) (lf 2617368583)) (node (lf 127005338443943) (lf 138552290541646) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965201) (lf 1004411581171810364) (lf 7583965201) (lf 7583965201)) (node (lf 16980517101) (lf 7305757411287486660628) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 1004400582565707784) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206597) (lf 1062977068226936936) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028083) (lf 828755793683021866) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771907383428) (lf 113259361976336) (lf 85771907383428) (lf 85771907383428)) (node (lf 466999) (lf 860290892853379092) (lf 466999) (lf 466999)) (node (lf 139103053766869) (lf 8707664918298619166728) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250171) (lf 990906273405468720) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 136350717116456) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023109831) (lf 105015977410608) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 891789696731316236) (lf 7449944167) (lf 7449944167)) (node (lf 8658067577) (lf 8560280143281303289912) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1140924421) (lf 3391803) (lf 1140924421) (lf 1140924421)) (node (lf 31338833174537) (lf 138554572243056) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512453668972429395) (lf 1004413780731969604) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16040714415) (lf 8117459186528457113620) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175854093) (lf 3285391) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124826914795094032) (lf 1004423672310235144) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118211661586583) (lf 8117197971152999383048) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 8560136020396645777450) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 9298113855443775946768) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 1098983322371915796) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 7748479262460251439112) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 8117396152626348228658) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778273) (lf 123156980039726) (lf 778273) (lf 778273)) (node (lf 5436383241) (lf 129755190755376) (lf 5436383241) (lf 5436383241)) (node (lf 1908841) (lf 8560136003903971360780) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 7748569363040101335100) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1161938600137375748) (lf 3424537) (lf 8707800059272789360708) (lf 1161938600137375748)) (node (lf 8191210140627507527822) (lf 116560447045686) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212746) (lf 1044957721042681906) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1117024664621465768) (lf 6936741465019331723284) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5033287691) (lf 3359055) (lf 5033287691) (lf 5033287691)) (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 1044943978019749958) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445818464107210014928) (lf 882796790993518630) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 936836693155233932) (lf 3391869) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7852154901) (lf 1004403881369075724) (lf 7852154901) (lf 7852154901)) (node (lf 138003542139083) (lf 7453232278088559411208) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710125199416) (lf 990893079265738800) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698127515) (lf 138548935098396) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1044957720237375526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 9002920909869565952008) (lf 876647) (lf 876647)) (node (lf 9445872510601273245884) (lf 8560136028093227171896) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 9003056051943247773766) (lf 10000343173)) (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 1004418177973239864) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 7674647256766074994708) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206973497100812292) (lf 3424599) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15906201741) (lf 127556167467103) (lf 15906201741) (lf 15906201741)) (node (lf 14295916693) (lf 1004423677276291154) (lf 14295916693) (lf 14295916693)) (node (lf 16577880243) (lf 8560136018197622521894) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 9150341744470226436112) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 1099000914021089292) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 882780298319101960) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 1044942872669356080) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127537679366701088780) (lf 100066832859176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 1004423674591936554) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 7674512144379207122956) (lf 7852564549) (lf 7852564549)) (node (lf 2056439) (lf 7748542339243313807416) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 138552693194836) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085573265) (lf 1004423675799896124) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584211051) (lf 8117414150532183326740) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956875) (lf 3260771) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 1004406080123928584) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 1099005860212703327) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 990885382684278826) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954848892909928580) (lf 123154966773776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639543) (lf 1004410478975811604) (lf 8120639543) (lf 8120639543)) (node (lf 123709890928797) (lf 7305739390291907379208) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727732084829) (lf 990907372917112880) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 103914386137229) (lf 100067235512366) (lf 103914386137229) (lf 103914386137229)) (node (lf 126458200178887) (lf 108864469516336) (lf 126458200178887) (lf 126458200178887)) (node (lf 7986798631) (lf 1062926485121531916) (lf 7986798631) (lf 7986798631)) (node (lf 8658034785) (lf 9003056044246666379320) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 139273) (lf 3350935) (lf 139273) (lf 139273)) (node (lf 57728186064937) (lf 123159127523406) (lf 57728186064937) (lf 57728186064937)) (node (lf 12470512453668972421138) (lf 1004418178778546244) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 62129722695729) (lf 9002920916466635718676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361882121) (lf 3482023) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691405331) (lf 1062954524547579912) (lf 3691405331) (lf 3691405331)) (node (lf 16711950551) (lf 666607514862911496) (lf 16711950551) (lf 16711950551)) (node (lf 16712130791) (lf 8560181056392919564330) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450144256008) (lf 8855193845887406506012) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 94905178124558541550665770) (lf 105014500917286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 9002857859474782650376) (lf 1827031) (lf 1827031)) (node (lf 139105067049149) (lf 9002857882564526833714) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778255) (lf 138550143057966) (lf 778255) (lf 778255)) (node (lf 1477237857751449608) (lf 134155384815664) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 8121098345) (lf 8117450174931155845132) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 9002947960054632546364) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3244315) (lf 9002956971651933814852) (lf 1138823)) (node (lf 6509830173) (lf 8043708257722201391158) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300615) (lf 1098983324385181746) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255283307) (lf 846758097833033748) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403029131) (lf 3490127) (lf 10403029131) (lf 10403029131)) (node (lf 12550791339) (lf 138555109113976) (lf 12550791339) (lf 12550791339)) (node (lf 46734814781461) (lf 1098987168514957382) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731804368) (lf 8560090982201348735014) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 7852236821) (lf 1004410478438940684) (lf 7852236821) (lf 7852236821)) (node (lf 120410684874907) (lf 8707610875103090622472) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130793) (lf 882808885621522480) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698111115) (lf 119857237147676) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 1099000915765919782) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 8117513223126915891208) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 7674728341350577111096) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1155205) (lf 3424553) (lf 9003002015344788996178) (lf 1155205)) (node (lf 56628540203047) (lf 1785946) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223439) (lf 1044957721445335096) (lf 6510223439) (lf 6510223439)) (node (lf 1639371844329750628) (lf 7305739396888977145876) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 86321394720907) (lf 3391835) (lf 86321394720907) (lf 86321394720907)) (node (lf 15906349197) (lf 860268901815189512) (lf 15906349197) (lf 15906349197)) (node (lf 117112149942421) (lf 1098993765584724050) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 8560172046994641551398) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946329107) (lf 9297942718657935556624) (lf 1946329107) (lf 1946329107)) (node (lf 100617327796375) (lf 1004396185324437524) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 990866690986606600) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255135803) (lf 990900775847247920) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 123156577386536) (lf 86322065875085) (lf 86322065875085)) (node (lf 15302557893) (lf 1062954526829281322) (lf 15302557893) (lf 15302557893)) (node (lf 1908965) (lf 747674507178983436) (lf 1908965) (lf 1908965)) (node (lf 2023663) (lf 7748569360841078079544) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531660455) (lf 138552827412566) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 123159329751184) (lf 1062972120223285308) (lf 123159329751184) (lf 123159329751184)) (node (lf 16175194347) (lf 7305793440084505690132) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3211625) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 891817738707189768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 5460866824533992112136) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982863588) (lf 7231952432688632627242) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 188423) (lf 113259361976336) (lf 188423) (lf 188423)) (node (lf 8120639529) (lf 1004418175557320724) (lf 8120639529) (lf 8120639529)) (node (lf 1008927827197329564) (lf 8117396129536604045320) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727329366109) (lf 1062970465587003440) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6936696433977169445004) (lf 102266258800686) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575865442438) (lf 114362027737136) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15638257863) (lf 7305739392490930634764) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 7748515319844572790844) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 92918464454789) (lf 3260741) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920940896786848227336) (lf 123159530176596) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 133605361361107) (lf 1044942872669577284) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991999184976) (lf 8117513229723985657876) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82209907356971112272592904) (lf 3228021) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133602945163411) (lf 1098953083654496264) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354475983060) (lf 7305577260705321746440) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577880247) (lf 846774590507466800) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261038684136980488) (lf 100066027552796) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 103916399648939) (lf 1004403883113906214) (lf 103916399648939) (lf 103916399648939)) (node (lf 12986944728738600452128) (lf 7748515291257270468616) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141304224653533) (lf 8560181060790966075442) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319055) (lf 8855446057362144362542) (lf 1319055) (lf 1319055)) (node (lf 1486237360290619402) (lf 860290894866645042) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 108807751488355205487820840) (lf 8560226075896518934540) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195149) (lf 8707854098070271393852) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1089541) (lf 3490077) (lf 9003056050843736145988) (lf 1089541)) (node (lf 10805813393) (lf 1523770) (lf 10805813393) (lf 10805813393)) (node (lf 114912858267791) (lf 1004406083345154104) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040960235) (lf 936830091722620948) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3195219) (lf 13624270987) (lf 13624270987)) (node (lf 15772115115) (lf 9150593986731289870426) (lf 15772115115) (lf 15772115115)) (node (lf 64327672045589) (lf 1044946177043005514) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679219) (lf 7453313359374526644262) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 1004418175020449804) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 6936741458422261956616) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018101) (lf 990895278289027120) (lf 17249018101) (lf 17249018101))) (node (node (lf 15944730714125) (lf 138548935098396) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021021) (lf 860288695306485802) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 9003001974662858768392) (lf 1990891) (lf 1990891)) (node (lf 974943) (lf 8707746009480191049784) (lf 974943) (lf 974943)))) (node (node (node (lf 1613957) (lf 3244331) (lf 1613957) (lf 1613957)) (node (lf 10847144912192706764806) (lf 2064508) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 53331750412305) (lf 1099000916973879352) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091627) (lf 8560117993903508357140) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940485) (lf 3408225) (lf 9731940485) (lf 9731940485)) (node (lf 26941189316623) (lf 860280996443275272) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832803989) (lf 1044957723861254236) (lf 14832803989) (lf 14832803989)) (node (lf 8121131109) (lf 9002956955159259398182) (lf 8121131109) (lf 8121131109))) (node (node (lf 696341) (lf 9297978747454954586128) (lf 696341) (lf 696341)) (node (lf 9076653869361651925142) (lf 1004400583371014164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788973043740) (lf 6789203534629336137736) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980598971) (lf 936859778536783920) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 113260972589096) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358554259588) (lf 105015306240048) (lf 125358554259588) (lf 125358554259588)) (node (lf 16443547845) (lf 6789167508031340363788) (lf 16443547845) (lf 16443547845)) (node (lf 1958079) (lf 9002947957855609290808) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (node (lf 131956429430928) (lf 891820484734795844) (lf 131956429430928) (lf 131956429430928)) (node (lf 16040943823) (lf 8560172037099036901396) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3195245) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688721) (lf 1004413776705437704) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577650887) (lf 6936606350433440595976) (lf 16577650887) (lf 16577650887)) (node (lf 1135043461982748884) (lf 8560118005998136262698) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5838921751) (lf 123154966773776) (lf 5838921751) (lf 5838921751)) (node (lf 16644513974) (lf 1044957719029415956) (lf 16644513974) (lf 16644513974)) (node (lf 1135030266232471708) (lf 7231970428395444469768) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672658419772) (lf 1099008059235991600) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414155484147122316) (lf 9297996778346138517550) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047094343) (lf 122610311200816) (lf 7047094343) (lf 7047094343)) (node (lf 16577781959) (lf 8560117989505461846028) (lf 16577781959) (lf 16577781959)) (node (lf 1157563659344281824) (lf 7674737350748855124028) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 92368171745412) (lf 3375433) (lf 92368171745412) (lf 92368171745412)) (node (lf 101716168335497) (lf 119861129461846) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092909203) (lf 1062972120760156228) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279994892218925104) (lf 9003001981259928535060) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114908697059465) (lf 3375481) (lf 114908697059465) (lf 114908697059465)) (node (lf 133053122240658) (lf 860278797688422412) (lf 133053122240658) (lf 133053122240658)) (node (lf 1794139) (lf 8559955857719852957704) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 1044932977064558640) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959660571) (lf 1277980) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 1004410480183771174) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305041) (lf 9002893888271801679880) (lf 15101305041) (lf 15101305041)) (node (lf 139104664527037) (lf 9003056040948131495986) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269903) (lf 1490998) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 882803389875388466) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 9003056020057410568204) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375377) (lf 7674737355146901635140) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 9002902928456405270596) (lf 155653)) (node (lf 1826967) (lf 131953610063926) (lf 1826967) (lf 1826967)) (node (lf 119860593516682) (lf 1004423675128807474) (lf 119860593516682) (lf 119860593516682)) (node (lf 9150666052579048063144) (lf 8560036929110215540756) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812045835) (lf 3260747) (lf 1812045835) (lf 1812045835)) (node (lf 15637749897) (lf 136354072559706) (lf 15637749897) (lf 15637749897)) (node (lf 1089990970819895442) (lf 1004417079401119814) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 132507057856721) (lf 8560054953404329705510) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 720655664502898824) (lf 3187075) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204083) (lf 860285394758287372) (lf 7852204083) (lf 7852204083)) (node (lf 121510733439179) (lf 6789149491433807593480) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515448) (lf 909828284765110320) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361555) (lf 123155772080156) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 990896932522786854) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9445746397716005126304) (lf 8707754990291166740488) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445872513900345000124) (lf 7674692312553558081592) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 8560280150977884684358) (lf 4630618117)) (node (lf 1876137) (lf 131953878499386) (lf 1876137) (lf 1876137)) (node (lf 131405532684431) (lf 1004411580903374904) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 1098959680723877908) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (node (lf 1400973) (lf 122608700391487) (lf 1400973) (lf 1400973)) (node (lf 14832804051) (lf 990906280049344592) (lf 14832804051) (lf 14832804051)) (node (lf 16443662547) (lf 9002839861568947552294) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 92368640737296) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 1062972117002059788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555817045) (lf 801715503818473480) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018089) (lf 936856480001851440) (lf 17249018089) (lf 17249018089))) (node (node (lf 51131384569877) (lf 6862972514117985091624) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 882798991828877354) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 6789068428839538032652) (lf 7047258181) (lf 7047258181)) (node (lf 2105583) (lf 8707755016679445807160) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617434119) (lf 3178801) (lf 2617434119) (lf 2617434119)) (node (lf 100616656707719) (lf 123159530176596) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192721) (lf 1004413780195098684) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484325) (lf 7453331363877431509012) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154255887) (lf 3539297) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943849737030778894) (lf 860288693024784392) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330671253) (lf 1062977062656868447) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320661) (lf 882798990016774186) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954848892909928580) (lf 116557896908816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639543) (lf 1004406080929234964) (lf 8120639543) (lf 8120639543)) (node (lf 121510733455517) (lf 9002812823478508863496) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846119099) (lf 1044949469739221040) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 138549740404776) (lf 103914654638221) (lf 103914654638221)) (node (lf 118211393151111) (lf 122608163455024) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986815079) (lf 936825693676109836) (lf 7986815079) (lf 7986815079)) (node (lf 8658067569) (lf 8707854095871248138296) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 73733) (lf 3440955) (lf 73733) (lf 73733)) (node (lf 57728185999399) (lf 138555109113976) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470404365078758055954) (lf 1004417079266902084) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8855513644349823500462) (lf 8560181044298291658772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361898509) (lf 3375473) (lf 44531361898509) (lf 44531361898509)) (node (lf 1369155862660448272) (lf 1044940126038065160) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9076798001593970114710) (lf 8559919828922833928200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 7305793452179133595690) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 9298239956233342550032) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 1098959680724262932) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 8117414143935113560072) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 8560118010396182773810) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221207) (lf 131953073193006) (lf 221207) (lf 221207)) (node (lf 7046995977) (lf 129749620613168) (lf 7046995977) (lf 7046995977)) (node (lf 8121032807) (lf 7305793435686459179020) (lf 8121032807) (lf 8121032807)) (node (lf 3260675) (lf 8117504244514963456060) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3473689) (lf 9002947964452679057476) (lf 1106053)) (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 1062954527366152242) (lf 1695823) (lf 1695823)) (node (lf 1117024664621449384) (lf 7674611227969055965204) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 5033385995) (lf 3408207) (lf 5033385995) (lf 5033385995)) (node (lf 1342104577880973322) (lf 138553498501216) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 64327672045651) (lf 1044943972181205062) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731837160) (lf 945847186716229670) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 936836693155233928) (lf 3416479) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4094107669) (lf 1004406080392364044) (lf 4094107669) (lf 4094107669)) (node (lf 121510733373595) (lf 7748380183268449107976) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 1044936275599491120) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627475) (lf 113260167282716) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 1062954526560845862) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 8560226073697495678984) (lf 942187) (lf 942187)) (node (lf 1056891) (lf 8707709980683172020280) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1122437) (lf 3227943) (lf 9003056054142271029322) (lf 1122437)) (node (lf 30239724216359) (lf 1687630) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 990896933730746424) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 9002812830075578630164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1206980094371930122) (lf 3473751) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1548429) (lf 129757338239039) (lf 1548429) (lf 1548429)) (node (lf 134705007206611) (lf 1044950569250971730) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315731) (lf 8707709970787567370278) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 95667175669776) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 860278798225293332) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 891787497708060680) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 1062957271447273520) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 102265856147496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 1044940128319766570) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 7748299120674179547148) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 8117477220718175928376) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208302727) (lf 3326257) (lf 11208302727) (lf 11208302727)) (node (lf 127005338427527) (lf 123159664394326) (lf 127005338427527) (lf 127005338427527)) (node (lf 132505178595473) (lf 1044940129527726140) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211023) (lf 8560136008302017871892) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 855780147877691534) (lf 882810539452432392) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 1099005867393450088) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 1044928579018031146) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 116558702747780) (lf 131951059927056) (lf 116558702747780) (lf 116558702747780)) (node (lf 466985) (lf 1004411578487455764) (lf 466985) (lf 466985)) (node (lf 139103322218653) (lf 7453313342881852227592) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889558125) (lf 1044950569250865200) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572181645) (lf 8855256906177794457646) (lf 121506572181645) (lf 121506572181645)) (node (lf 117661570228358) (lf 108858027065392) (lf 117661570228358) (lf 117661570228358)) (node (lf 6912794663) (lf 9002812825677532119052) (lf 6912794663) (lf 6912794663)) (node (lf 8657969249) (lf 9003074058645175894072) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2751602697) (lf 3547567) (lf 2751602697) (lf 2751602697)) (node (lf 57727649128457) (lf 138552290541646) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410953392339) (lf 990899676537126980) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722499121) (lf 8560226080294565445652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398541) (lf 3506545) (lf 44533509398541) (lf 44533509398541)) (node (lf 3959840787) (lf 1062924286098661384) (lf 3959840787) (lf 3959840787)) (node (lf 16711950549) (lf 6789068426640514777096) (lf 16711950549) (lf 16711950549)) (node (lf 16712130775) (lf 8560226092389193351210) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261025489326342152) (lf 6862972507520915324956) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 94905178124558541550665754) (lf 860285396503117862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 7305793433487435923464) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 7305793456577180106802) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86441664369572614215221262) (lf 8265069182209072152622) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857751433224) (lf 860288695843356722) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 66528037642281) (lf 8560172032700990390284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326211) (lf 8117513251714218213436) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 8560280149878373056580) (lf 1204359)) (node (lf 270353) (lf 8265123229802647207990) (lf 270353) (lf 270353)) (node (lf 131405666967755) (lf 1098976173398679602) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742795) (lf 882786895388868628) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3539279) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 8265123246295321624660) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158293) (lf 1099000917913403462) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011597586640) (lf 9002812839971183280166) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 1387141674337452052) (lf 891789698409218060) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 138003407855771) (lf 9002758780282980319240) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 909830483788398640) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698373275) (lf 123155772080156) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 105014769352746) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 8560235080896750436360) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 7748515317645549535288) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221601413) (lf 3522857) (lf 9003056058540317540434) (lf 13221601413)) (node (lf 10846928735012546469894) (lf 1835104) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 7583965263) (lf 1062954527768805432) (lf 7583965263) (lf 7583965263)) (node (lf 1639378441600868458) (lf 7674674278363839266836) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731940491) (lf 3277149) (lf 9731940491) (lf 9731940491)) (node (lf 129754989936780) (lf 1004384089891045384) (lf 129754989936780) (lf 129754989936780)) (node (lf 134704470319253) (lf 1099000918718709842) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 9002893904764476096550) (lf 2007157) (lf 2007157))) (node (node (lf 237589) (lf 100065222246416) (lf 237589) (lf 237589)) (node (lf 135801968418983) (lf 105013292957716) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 1044909887320358920) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599027) (lf 1044943972181000240) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186389) (lf 131952670539816) (lf 103914386186389) (lf 103914386186389)) (node (lf 14228693124) (lf 1062972119015325738) (lf 14228693124) (lf 14228693124)) (node (lf 16443613413) (lf 6789149493632830849036) (lf 16443613413) (lf 16443613413)) (node (lf 2023647) (lf 8117504242315940200504) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208417415) (lf 3506485) (lf 11208417415) (lf 11208417415)) (node (lf 1035923583082487942) (lf 131956025983066) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131955422773392) (lf 1098983325056270396) (lf 131955422773392) (lf 131955422773392)) (node (lf 16175194343) (lf 7674728321559367811092) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3228009) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 891787499385962504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134471) (lf 6124949611188743929864) (lf 14430134471) (lf 14430134471)) (node (lf 1135043461982863572) (lf 7453313361573549899818) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 450583) (lf 116557896908816) (lf 450583) (lf 450583)) (node (lf 136901614297257) (lf 1004423673115541524) (lf 136901614297257) (lf 136901614297257)) (node (lf 9298167940976811344028) (lf 8560117987306438590472) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329366077) (lf 1098999263142838320) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117288054694580748428) (lf 8043618181331607306286) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436399685) (lf 122609505796144) (lf 5436399685) (lf 5436399685)) (node (lf 15638257831) (lf 7453313345080875483148) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 8117450201319434911804) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 756683911430455428) (lf 3293509) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12416524455) (lf 131955623329876) (lf 12416524455) (lf 12416524455)) (node (lf 120410819158163) (lf 1044957722250641476) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225344864161882050265136) (lf 8560235087493820203028) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 82209907429036952849072136) (lf 3277173) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133603213598867) (lf 1099000913752653832) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644751572) (lf 7674512142180183867400) (lf 16644751572) (lf 16644751572)) (node (lf 16577781975) (lf 882803388063301680) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261038684136964104) (lf 9297978754052024352796) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 103916399648923) (lf 860290894061338662) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 8117450172732132589576) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653501) (lf 9002902918560800620594) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564833) (lf 9298239972726016966702) (lf 1564833) (lf 1564833)) (node (lf 1486246156383641610) (lf 846774592856358962) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 136905372803303) (lf 9002947933666353479692) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244301) (lf 9003002003250161090620) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 872488965) (lf 3522845) (lf 9003074065242245660740) (lf 872488965)) (node (lf 15100813469) (lf 113262180548666) (lf 15100813469) (lf 15100813469)) (node (lf 131405666967695) (lf 882810542673657912) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846266603) (lf 945837291111579668) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3227987) (lf 11476885643) (lf 11476885643)) (node (lf 15771984011) (lf 9150666044325327929434) (lf 15771984011) (lf 15771984011)) (node (lf 64327135043605) (lf 1044946171204460618) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896947) (lf 7674674288259443916838) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 85771570872336) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 1004423672578670604) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 7231889363602151653384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 1044938474622779440) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537051025421) (lf 8043708243428550230044) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091037) (lf 1004403883382341674) (lf 16980091037) (lf 16980091037)) (node (lf 133056612319460) (lf 8707908112678497615880) (lf 133056612319460) (lf 133056612319460)) (node (lf 909407) (lf 9002893914660080746552) (lf 909407) (lf 909407)))) (node (node (node (lf 1105927) (lf 3309867) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 123159127523406) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62127843434513) (lf 882810542942093372) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177963) (lf 8707691946493453205524) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537279629) (lf 3440993) (lf 10537279629) (lf 10537279629)) (node (lf 61026184060967) (lf 1004396184519131144) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443416773) (lf 1062972122370768988) (lf 16443416773) (lf 16443416773)) (node (lf 8121131093) (lf 8560280133385698639910) (lf 8121131093) (lf 8121131093))) (node (node (lf 5704491029) (lf 102264245534736) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 860288693830090772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890978005) (lf 7231925392399170682888) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846315739) (lf 990902974870536240) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730843) (lf 116559507521576) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630279) (lf 122607492284464) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 828739301008605196) (lf 2007269) (lf 2007269)) (node (lf 1827007) (lf 8117513249515194957880) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (node (lf 31339370061863) (lf 136354475212896) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 8707745989688981749780) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695639569) (lf 1004417075240370184) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430036119) (lf 7231754255613330292744) (lf 14430036119) (lf 14430036119)) (node (lf 2023543) (lf 8707691958588081111082) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 131951059927056) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475176) (lf 1062954525352886292) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 7305757404690416893960) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 6936804531906789441586) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 1425454) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5436399625) (lf 127550328660016) (lf 5436399625) (lf 5436399625)) (node (lf 16577781927) (lf 8707691942095406694412) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 8560181066288524214332) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92368641532038) (lf 3424585) (lf 92368641532038) (lf 92368641532038)) (node (lf 128105521160359) (lf 123159664394326) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361344659) (lf 1098986074036666436) (lf 133605361344659) (lf 133605361344659)) (node (lf 132507192107241) (lf 8707908119275567382548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520417976457) (lf 3424633) (lf 88520417976457) (lf 88520417976457)) (node (lf 133053390676114) (lf 1004393985764278284) (lf 133053390676114) (lf 133053390676114)) (node (lf 51133398278219) (lf 8707529810309797806088) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 1098976173398310960) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 113260167282716) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 1004411579695415334) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304993) (lf 7453376393276635529224) (lf 15101304993) (lf 15101304993)) (node (lf 139104664395965) (lf 9003074055346641010738) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564827) (lf 113261912113206) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 1004410480989077554) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789388457) (lf 747678905225494548) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408145) (lf 7748524331441874059332) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 7748569367438147846212) (lf 90119)) (node (lf 1564815) (lf 136351656640566) (lf 1564815) (lf 1564815)) (node (lf 128656686538890) (lf 1044940128856637490) (lf 128656686538890) (lf 128656686538890)) (node (lf 1080992019110461608) (lf 9002758786880050085908) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2885787659) (lf 3293515) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160329) (lf 138553095848026) (lf 128105521160329) (lf 128105521160329)) (node (lf 1089990970954113170) (lf 1004418178912763974) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 141303419347153) (lf 828753594659766310) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094058517) (lf 1004400582834143244) (lf 4094058517) (lf 4094058517)) (node (lf 138003542139091) (lf 6936723444023752441864) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872496543863466164280) (lf 936849882931986480) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537361547) (lf 131951865233436) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 1004423674323501094) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 9002902895471056437256) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 7748479288848530505784) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 9003002008747719229510) (lf 4630683653)) (node (lf 1876101) (lf 136351925076026) (lf 1876101) (lf 1876101)) (node (lf 8781650092566125297862) (lf 1004413779926663224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250187) (lf 6789203541226405904404) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887580933094851559428) (lf 3359063) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1941675) (lf 107764958093380) (lf 1941675) (lf 1941675)) (node (lf 14295916741) (lf 1004423677142073424) (lf 14295916741) (lf 14295916741)) (node (lf 16443662515) (lf 7231970444888118886438) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 92368640737296) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1098983321835044876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 828737101985349640) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018041) (lf 945863679390810160) (lf 17249018041) (lf 17249018041))) (node (node (lf 51131384569869) (lf 95668786282536) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 1004410480452206634) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 6936642381429482881036) (lf 7852630117) (lf 7852630117)) (node (lf 2105567) (lf 9002902921859335503928) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 4765048839) (lf 4765048839)) (node (lf 127005875314855) (lf 131955623329876) (lf 127005875314855) (lf 127005875314855)) (node (lf 12396716473473078771728) (lf 1004418178241675324) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1135039063399416036) (lf 7674692292762348781588) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301739535) (lf 3162467) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 1004403881100640264) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206549) (lf 1062977070374420584) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576213) (lf 936842186350526506) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116558702747794) (lf 117657408552976) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825655849) (lf 882810540257738772) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766813) (lf 6936804508817045258248) (lf 139103053766813) (lf 139103053766813)) (node (lf 9298289549712696230074) (lf 1062963868517138480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682637) (lf 8855419032465845207080) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486173319) (lf 107764957872176) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274567) (lf 990868890009862156) (lf 7047274567) (lf 7047274567)) (node (lf 8658067553) (lf 9003002001051137835064) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2751537157) (lf 3506491) (lf 2751537157) (lf 2751537157)) (node (lf 57727112241161) (lf 116562057658446) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512451469814947858) (lf 945863686705791044) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1974385) (lf 9002902902068126203924) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854089) (lf 3441009) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 1044909887320743944) (lf 1466419) (lf 1466419)) (node (lf 15101255893) (lf 9002641686692668473352) (lf 15101255893) (lf 15101255893)) (node (lf 7986667575) (lf 7674728333653995716650) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 92369446043676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 67623924949035) (lf 1099000914557960212) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843423) (lf 8560136001704948105224) (lf 1843423) (lf 1843423)) (node (lf 139105067180253) (lf 9002839868166017318962) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 188431) (lf 136351119769646) (lf 188431) (lf 188431)) (node (lf 7047094281) (lf 129757338239024) (lf 7047094281) (lf 7047094281)) (node (lf 8121032805) (lf 7674728317161321299980) (lf 8121032805) (lf 8121032805)) (node (lf 3285391) (lf 8560226102284798001212) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 8117513256112264724548) (lf 1138821)) (node (lf 270365) (lf 123157516910646) (lf 270365) (lf 270365)) (node (lf 100949364644900102929465358) (lf 1062972119552196658) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 9002776801278559600660) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3440975) (lf 5033517067) (lf 5033517067)) (node (lf 1342130966160039946) (lf 136355548954736) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 51132995624981) (lf 1044957722384859206) (lf 51132995624981) (lf 51132995624981)) (node (lf 1085498367919587536) (lf 1044926379994775590) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 936836693155217544) (lf 3539325) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7852236857) (lf 882810539720867852) (lf 7852236857) (lf 7852236857)) (node (lf 138003542139035) (lf 8117315064743311228936) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130805) (lf 1062950674377408560) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698111123) (lf 116558702215196) (lf 14698111123) (lf 14698111123)) (node (lf 4094124061) (lf 1062972118746890278) (lf 4094124061) (lf 4094124061)) (node (lf 1594336947366314084) (lf 8707800026287440527368) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 1056887) (lf 9002857885863061717048) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 9003056057440805912656) (lf 13221568645)) (node (lf 56628003282983) (lf 1736788) (lf 56628003282983) (lf 56628003282983)) (node (lf 8781650092016033906830) (lf 1044940129259290680) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 6936804515414115024916) (lf 1941613) (lf 1941613))) (node (node (lf 1206980094170578948) (lf 3539287) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1941693) (lf 860264503768612872) (lf 1941693) (lf 1941693)) (node (lf 121510330785941) (lf 1044957723190165586) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315699) (lf 7748515307749944885286) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 7895990169053459496976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 1004393986301149204) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 936823494652854280) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 1098986069003108400) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 1376296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 1044928579018416170) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 8559955859918876213260) (lf 16443580645) (lf 16443580645)) (node (lf 2056415) (lf 8560199078488010473528) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355786375) (lf 3375413) (lf 13355786375) (lf 13355786375)) (node (lf 127005875298439) (lf 131955757547606) (lf 127005875298439) (lf 127005875298439)) (node (lf 132506252353681) (lf 1044957721713770556) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584210991) (lf 8707709960891962720276) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 3342691) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260774) (lf 882780300131205128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12617996332616565440534) (lf 1099008064269221996) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461525) (lf 9002812842170206535722) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 136349106503696) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 1004413777510744084) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 7674674271766769500168) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889558109) (lf 1098993765584617520) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 121508719730837) (lf 9150404811357684154414) (lf 121508719730837) (lf 121508719730837)) (node (lf 126457663250566) (lf 122608834625584) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040927463) (lf 6936804511016068513804) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 7305793462074738245692) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 335881) (lf 3178821) (lf 335881) (lf 335881)) (node (lf 57728185999369) (lf 117661971955796) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092925651) (lf 1004423676336767044) (lf 133605092925651) (lf 133605092925651)) (node (lf 70926084153393) (lf 8707800032884510294036) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 44533509398537) (lf 3539313) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619585683) (lf 1062972116733624328) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354475983060) (lf 6936642379230459625480) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130743) (lf 9002947950159027896362) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261038684136980500) (lf 95667980976156) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 94905178124558541550600218) (lf 1004400584578973734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 7453367386077380771848) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 8560172053591711318066) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319067) (lf 9150512897748741242926) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 828760194346844210) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 9002893890470824935436) (lf 7584161833) (lf 7584161833)) (node (lf 3350935) (lf 8560235109484052758588) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 9003002007648207601732) (lf 1204363)) (node (lf 794657) (lf 8855419040162426601526) (lf 794657) (lf 794657)) (node (lf 114912858300559) (lf 1099000916571226162) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 891794094777827348) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3211601) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 9298239993616737894484) (lf 15772016811) (lf 15772016811)) (node (lf 64327672045637) (lf 1004418179181199434) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990771) (lf 6936804525309719674918) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 3441023) (lf 5570207763) (lf 5570207763)) (node (lf 1387172460931514418) (lf 1004411577950584844) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 138003407790235) (lf 765686706665242632) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130745) (lf 936852081955274800) (lf 16712130745) (lf 16712130745))) (node (node (lf 8043618171440365453450) (lf 131951865233436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 122606955397162) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 9002956938666584981512) (lf 1925351) (lf 1925351)) (node (lf 1007711) (lf 8117450199120411656248) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1220741) (lf 3162411) (lf 9003056064037875679324) (lf 1220741)) (node (lf 10847144912193109426215) (lf 1966192) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5436465169) (lf 1062972119954849848) (lf 5436465169) (lf 5436465169)) (node (lf 1639378441399517284) (lf 7748461254658811691028) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537246859) (lf 3318163) (lf 10537246859) (lf 10537246859)) (node (lf 1433647) (lf 860278797419986952) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 1044956072647655516) (lf 14832804037) (lf 14832804037)) (node (lf 68727597867093) (lf 9002947947960004640806) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704491029) (lf 100065222246416) (lf 5704491029) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 122605479002132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 1062924286098276360) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 1062958370958917680) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 136350717116456) (lf 121506572230805) (lf 121506572230805)) (node (lf 15302434948) (lf 1098983323848310826) (lf 15302434948) (lf 15302434948)) (node (lf 15906676933) (lf 8560036924712169029644) (lf 15906676933) (lf 15906676933)) (node (lf 2023615) (lf 8560226100085774745656) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981128999046) (lf 136354072559706) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1080987069898670224) (lf 1099000917242314812) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194319) (lf 7748515297854340235284) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3342697) (lf 11745222791) (lf 11745222791)) (node (lf 26941189333009) (lf 1004411577682149384) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650899) (lf 630578717843881992) (lf 16577650899) (lf 16577650899)) (node (lf 1117027414004498644) (lf 7674674290458467172394) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 712727) (lf 117657408552976) (lf 712727) (lf 712727)) (node (lf 12416630952) (lf 1044940126843371540) (lf 12416630952) (lf 12416630952)) (node (lf 1135030266232520860) (lf 8707691939896383438856) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329235005) (lf 1062977062656868400) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939732) (lf 8264979110216524578862) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047012421) (lf 122609640030256) (lf 7047012421) (lf 7047012421)) (node (lf 16040911047) (lf 7674674273965792755724) (lf 16040911047) (lf 16040911047)) (node (lf 17249018081) (lf 8560172059089269456956) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 79174032212100) (lf 3342661) (lf 79174032212100) (lf 79174032212100)) (node (lf 11342766217) (lf 136353669906516) (lf 11342766217) (lf 11342766217)) (node (lf 133604958691475) (lf 1062957277017636932) (lf 133604958691475) (lf 133604958691475)) (node (lf 111225898279995991998988336) (lf 9002956945263654748180) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 79724190736521) (lf 3309941) (lf 79724190736521) (lf 79724190736521)) (node (lf 102266796662930) (lf 860268902083624972) (lf 102266796662930) (lf 102266796662930)) (node (lf 16644833494) (lf 7748299118475156291592) (lf 16644833494) (lf 16644833494)) (node (lf 16577781943) (lf 891810587452260400) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 1004406082137194534) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 8560172030501967134728) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224522429) (lf 9002947954557074407474) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826977) (lf 102266795671606) (lf 1826977) (lf 1826977)) (node (lf 1486246157188947978) (lf 1004406082942500914) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 132506789404841) (lf 9002956940865608237068) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293453) (lf 8707908141265799938108) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1409359877) (lf 3359007) (lf 8560226107782356140102) (lf 1409359877)) (node (lf 15100813457) (lf 116560715481146) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 1004410481391730744) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726091) (lf 990873288056373268) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 3277139) (lf 13624369291) (lf 13624369291)) (node (lf 102816082649227) (lf 9298239996915272777818) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262509879364) (lf 1044957722653294666) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7718199347) (lf 8117396146029278461990) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 8855139796094808195088) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 1044940126306500620) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 7305676339897124077576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114409) (lf 1062952873400696880) (lf 16712114409) (lf 16712114409))) (node (node (lf 33537319477261) (lf 8855392004271011168284) (lf 33537319477261) (lf 33537319477261)) (node (lf 138551150198940) (lf 860290894329774122) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876069) (lf 9003056017858387312648) (lf 1876069) (lf 1876069)) (node (lf 115457138689183988937637950) (lf 7674737348549831868472) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 131955220676686) (lf 100617059377319) (lf 100617059377319)) (node (lf 7584096337) (lf 1004410481660166204) (lf 7584096337) (lf 7584096337)) (node (lf 16980484331) (lf 9002839851673342902292) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246853) (lf 3473761) (lf 10537246853) (lf 10537246853)) (node (lf 61026049810471) (lf 105012487651336) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295802005) (lf 1098999268176199772) (lf 14295802005) (lf 14295802005)) (node (lf 8389566549) (lf 8707908129171172032550) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108525670547) (lf 102264245534736) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 828743701672427540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 7305712368694143107080) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315707) (lf 1044946171204288560) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 117659019165736) (lf 88521223348365) (lf 88521223348365)) (node (lf 5839118407) (lf 105015708942384) (lf 5839118407) (lf 5839118407)) (node (lf 1876165) (lf 846753699786522636) (lf 1876165) (lf 1876165)) (node (lf 9445859000902036996286) (lf 8560235107285029503032) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1140924423) (lf 3522871) (lf 1140924423) (lf 1140924423)) (node (lf 26940786663433) (lf 138553498501216) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033618231379) (lf 909834889686761540) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 9002893894868871446548) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (node (lf 1369121227842846736) (lf 1004418174752014344) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16577650839) (lf 7305541231908302716936) (lf 16577650839) (lf 16577650839)) (node (lf 8121147507) (lf 9002839863767970807850) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642899) (lf 136349106503696) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475176) (lf 1062972117538930708) (lf 136351858475176) (lf 136351858475176)) (node (lf 794719) (lf 7453331357280361742344) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 7231952437086679138354) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270359) (lf 116559910174766) (lf 270359) (lf 270359)) (node (lf 7047012361) (lf 127556167467056) (lf 7047012361) (lf 7047012361)) (node (lf 15503777959) (lf 9002839847275296391180) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 8117477222917199183932) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92368641532036) (lf 3457353) (lf 92368641532036) (lf 92368641532036)) (node (lf 128104447402121) (lf 138552827412566) (lf 128104447402121) (lf 128104447402121)) (node (lf 1089990970954121427) (lf 1098986069003329604) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 132507192107217) (lf 9003056024455457079316) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697043081) (lf 3449251) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089973376620322962) (lf 1004396184787566604) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 50033349713947) (lf 9002677715489687502856) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077753) (lf 846777889042399280) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107127819) (lf 116558702215196) (lf 6107127819) (lf 6107127819)) (node (lf 138001260109979) (lf 909832139229970470) (lf 138001260109979) (lf 138001260109979)) (node (lf 141302345474257) (lf 7674737322161552801800) (lf 141302345474257) (lf 141302345474257)) (node (lf 139104127525053) (lf 7231970454783723536440) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826971) (lf 116560447045686) (lf 1826971) (lf 1826971)) (node (lf 129206509461643) (lf 1004411580500721714) (lf 129206509461643) (lf 129206509461643)) (node (lf 136904835899561) (lf 6936723450620822208532) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440913) (lf 8117459212916736180292) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155659) (lf 3408153) (lf 8560226106682844512324) (lf 155659)) (node (lf 1826959) (lf 138550679928886) (lf 1826959) (lf 1826959)) (node (lf 128657491845258) (lf 1044932977064927282) (lf 128657491845258) (lf 128657491845258)) (node (lf 1117020816129425576) (lf 765693303735009300) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5033271307) (lf 3342667) (lf 5033271307) (lf 5033271307)) (node (lf 1044936279962468488) (lf 131956428636256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1744981) (lf 1004423676470984774) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 846767993437683750) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 936828446616682632) (lf 3375485) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7852236851) (lf 860288693293219852) (lf 7852236851) (lf 7852236851)) (node (lf 121510733439131) (lf 7231871349203642138632) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259417144) (lf 945857082320945200) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12550643867) (lf 136349911810076) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 1044940128051331110) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 8560199052099731406856) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 8117414170323392626744) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 8707908146763358076998) (lf 9463472261)) (node (lf 15302197380) (lf 138550948364346) (lf 15302197380) (lf 15302197380)) (node (lf 8191291231262545068174) (lf 936853738202202168) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 6936777493816350752788) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3408215) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15906349227) (lf 127558314950719) (lf 15906349227) (lf 15906349227)) (node (lf 16443416787) (lf 1044957723055947856) (lf 16443416787) (lf 16443416787)) (node (lf 16577880275) (lf 8117414160427787976742) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 8264898028930557345808) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1098955282677751820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 846751500763267080) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712016057) (lf 990899676335603760) (lf 16712016057) (lf 16712016057))) (node (node (lf 85835946946058649289785356) (lf 100066832859176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 1004411579963850794) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 7231790286609372577804) (lf 7315693637) (lf 7315693637)) (node (lf 2105535) (lf 7674755362948341383224) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 136353669906516) (lf 100617059360903) (lf 100617059360903)) (node (lf 132506252353743) (lf 990896933999181884) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 7748479269057321205780) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3228003) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 860290892048072712) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 1099005865245966440) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028069) (lf 945849385739485226) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 116558232961156) (lf 119856431841296) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136297) (lf 882786897200971796) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218709) (lf 7231952413996934955016) (lf 139103322218709) (lf 139103322218709)) (node (lf 2072701) (lf 1098992666072973360) (lf 2072701) (lf 2072701))) (node (node (lf 121508719763613) (lf 6863008546213539004462) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023044231) (lf 122608700391472) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 1044912086343614476) (lf 7047274535) (lf 7047274535)) (node (lf 8658034801) (lf 8707908139066776682552) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2751602697) (lf 3522875) (lf 2751602697) (lf 2751602697)) (node (lf 31339370061833) (lf 119860592590926) (lf 31339370061833) (lf 31339370061833)) (node (lf 12470512453668838203410) (lf 945863680263340100) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 62129722695761) (lf 8560199058696801173524) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175837705) (lf 3457393) (lf 26939175837705) (lf 26939175837705)) (node (lf 3959873587) (lf 1044957718224109576) (lf 3959873587) (lf 3959873587)) (node (lf 16711868629) (lf 6124985639985762959368) (lf 16711868629) (lf 16711868629)) (node (lf 16712130803) (lf 8560172049193664806954) (lf 16712130803) (lf 16712130803))) (node (node (lf 3825377289) (lf 92369446043676) (lf 3825377289) (lf 3825377289)) (node (lf 94902964506261946789871642) (lf 860280998456541222) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827035) (lf 8707709954294892953608) (lf 1827035) (lf 1827035)) (node (lf 139105067180221) (lf 7674692309255023198258) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778263) (lf 138550143057966) (lf 778263) (lf 778263)) (node (lf 1477224662940811272) (lf 134153237332016) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 7047258153) (lf 7748515293456293724172) (lf 7047258153) (lf 7047258153)) (node (lf 3293443) (lf 8707800054874742849596) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 8560235113882099269700) (lf 1204357)) (node (lf 2214830097) (lf 136351656640566) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 1098976173398417458) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 828743699055116308) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3457359) (lf 9597722763) (lf 9597722763)) (node (lf 1342130966965346314) (lf 138554572243056) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 64327135158341) (lf 1062972120894373958) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837136) (lf 1098969576328527910) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 7852204053) (lf 882782499154460684) (lf 7852204053) (lf 7852204053)) (node (lf 138003407855819) (lf 8560036922513145774088) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554745) (lf 1098979471933243440) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627467) (lf 117658213859356) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 1098983323579875366) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 9002947931467330224136) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 7305793459875714990136) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 8560280157574954451026) (lf 10000375941)) (node (lf 30239724199943) (lf 1753174) (lf 30239724199943) (lf 30239724199943)) (node (lf 1712209) (lf 1044936275599810616) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314408036) (lf 7231952420594004721684) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094371930116) (lf 3359067) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1941645) (lf 1004379691844468744) (lf 1941645) (lf 1941645)) (node (lf 134704470319301) (lf 1062972121699680338) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 8117450189224807006246) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 8043564121643404345360) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 860280997248581652) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 945830694041813000) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 936857579513495600) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 116559507521576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459221260487139332) (lf 1044957720505810986) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15638241477) (lf 9002677717688710758412) (lf 15638241477) (lf 15638241477)) (node (lf 2056383) (lf 9002920936257845018680) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 11208351879) (lf 11208351879)) (node (lf 819750800968704134) (lf 136353804124246) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131956429430990) (lf 1062954528037240892) (lf 131956429430990) (lf 131956429430990)) (node (lf 7449731119) (lf 9002857866071852417044) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3178857) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260750) (lf 1004410478170505224) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 1099008066416705644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513108) (lf 6936804527508742930474) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 188435) (lf 138548129792016) (lf 188435) (lf 188435)) (node (lf 991289) (lf 1004417076045676564) (lf 991289) (lf 991289)) (node (lf 1135030266232520916) (lf 7748461248061741924360) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889492573) (lf 1044956066809086000) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730829) (lf 102266258800686) (lf 121508719730829) (lf 121508719730829)) (node (lf 126458200121478) (lf 122609103093808) (lf 126458200121478) (lf 126458200121478)) (node (lf 16577798375) (lf 7231952416195958210572) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 7674728343549600366652) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 92918464454791) (lf 3227973) (lf 92918464454791) (lf 92918464454791)) (node (lf 89464347826477860678582280) (lf 119860995244116) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118211795902611) (lf 1044942878508122180) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129454063665) (lf 9002947938064399990804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509529617) (lf 3178869) (lf 44533509529617) (lf 44533509529617)) (node (lf 133603213631667) (lf 1098983321566609416) (lf 133603213631667) (lf 133603213631667)) (node (lf 15034138836) (lf 7231790284410349322248) (lf 15034138836) (lf 15034138836)) (node (lf 16577880279) (lf 828760191729549360) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261038683465875464) (lf 100066027552796) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 94905178124557991190806554) (lf 860288695038050342) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450695248) (lf 7674728314962298044424) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224719037) (lf 9002893911361545863218) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319063) (lf 8855419035764380090414) (lf 1319063) (lf 1319063)) (node (lf 1486246157188972619) (lf 1004403883919212594) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8121032745) (lf 8560181039900245147660) (lf 8121032745) (lf 8121032745)) (node (lf 3178765) (lf 8560280145480326545468) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 80273610948740) (lf 3440925) (lf 8707908145663846449220) (lf 80273610948740)) (node (lf 6509830161) (lf 9150666024534118629430) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967751) (lf 860290895269298232) (lf 131405666967751) (lf 131405666967751)) (node (lf 7181262891) (lf 909808493555744788) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3162451) (lf 11476787339) (lf 11476787339)) (node (lf 12550758539) (lf 8855446081551400173658) (lf 12550758539) (lf 12550758539)) (node (lf 51132995510293) (lf 1004423676739420234) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679251) (lf 7231952430489609371686) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (node (lf 1387172460931514388) (lf 1004413776973873164) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 9224371956933029675210) (lf 6789167505832317108232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 945859281344233520) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 860285396771553322) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 8560280116893024223240) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 8560172056890246201400) (lf 974959) (lf 974959)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 9003074085033454960744) (lf 13221666949)) (node (lf 10847144907794660253702) (lf 2031736) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62128917192783) (lf 1098983324787834936) (lf 62128917192783) (lf 62128917192783)) (node (lf 1639378441600868452) (lf 8117396136133673811988) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 86321394720901) (lf 3375457) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189349415) (lf 1004393985495842824) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443482325) (lf 1044956066809110620) (lf 16443482325) (lf 16443482325)) (node (lf 8389599349) (lf 8560235097389424853030) (lf 8389599349) (lf 8389599349))) (node (node (lf 172037) (lf 9150404794865009737744) (lf 172037) (lf 172037)) (node (lf 9076653869361651925158) (lf 860285395295158292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839366271999406669852) (lf 1098953083654111240) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599003) (lf 1098987168514752560) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 138549740404776) (lf 103914386186381) (lf 103914386186381)) (node (lf 125358554259588) (lf 1099000916034355242) (lf 125358554259588) (lf 125358554259588)) (node (lf 1941733) (lf 765688905688498188) (lf 1941733) (lf 1941733)) (node (lf 1958111) (lf 8707800052675719594040) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652230) (lf 138553095848026) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1080987069898670224) (lf 891820491177246788) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194287) (lf 8117450179329202356244) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3178861) (lf 13892706439) (lf 13892706439)) (node (lf 62125695688745) (lf 909832137216704520) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134423) (lf 6789032397843495747592) (lf 14430134423) (lf 14430134423)) (node (lf 1135041812513980628) (lf 8117396148228301717546) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5838659603) (lf 119856431841296) (lf 5838659603) (lf 5838659603)) (node (lf 136351858475176) (lf 1044916484390510612) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135028616763703452) (lf 9002839845076273135624) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68726792364093) (lf 1099005860212703280) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939724) (lf 8855274920576303972398) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4765294601) (lf 120959097602096) (lf 4765294601) (lf 4765294601)) (node (lf 16040911015) (lf 8117396131735627300876) (lf 16040911015) (lf 16040911015)) (node (lf 17248952545) (lf 8707746011679214305340) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 756683911430455428) (lf 3293511) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15637749927) (lf 138552693194836) (lf 15637749927) (lf 15637749927)) (node (lf 133605361377491) (lf 1062957271447494724) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991730552880) (lf 8560280123490093989908) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114908697059469) (lf 3252619) (lf 114908697059469) (lf 114908697059469)) (node (lf 133053390700723) (lf 1004384090159480844) (lf 133053390700723) (lf 133053390700723)) (node (lf 16644833492) (lf 8117233999950018412552) (lf 16644833492) (lf 16644833492)) (node (lf 16577650871) (lf 936846584397054000) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378259) (lf 9297996768450533867548) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393259) (lf 882810541465698342) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450596896) (lf 8707745983091911983112) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139104664527069) (lf 8707908135768241799218) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269911) (lf 9297996782744185028662) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694858) (lf 882810542271004722) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136904835915945) (lf 8560280119092047478796) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326221) (lf 9003056046445689634876) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 4630585349) (lf 3408159) (lf 8707800060372300988486) (lf 4630585349)) (node (lf 123156108116112) (lf 117660227125306) (lf 123156108116112) (lf 123156108116112)) (node (lf 113813078204559) (lf 891817741928415288) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726059) (lf 1044916484390125588) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3391829) (lf 13624500363) (lf 13624500363)) (node (lf 1053944579064422538) (lf 12818571312) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12544308438262509879316) (lf 1062972121162809418) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577896691) (lf 8560118003799113007142) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 6420223621556246741008) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 1044912086343999500) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 7674611221371986198536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 1098981670956531760) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 8043744272225569259548) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 1004406082405629994) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 9003074032256896827400) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 8117459206319666413624) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 136353267253326) (lf 96218610196615) (lf 96218610196615)) (node (lf 6510223377) (lf 891817742196850748) (lf 6510223377) (lf 6510223377)) (node (lf 16175177957) (lf 7231970434992514236436) (lf 16175177957) (lf 16175177957))) (node (node (lf 702640716170477700) (lf 3490145) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 860285394489851912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443416725) (lf 1099000919389798492) (lf 16443416725) (lf 16443416725)) (node (lf 112434676557187077582389332) (lf 9003056034351061729318) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117108525670533) (lf 1179664) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 1004403881905946644) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 8560090965708674318344) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250203) (lf 945870276460675120) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638229) (lf 123156577386536) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736550504854511622) (lf 122607894986800) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892455) (lf 882782497342357516) (lf 1892455) (lf 1892455)) (node (lf 2105473) (lf 9002956965054864048184) (lf 2105473) (lf 2105473)))) (node (node (node (lf 73735) (lf 3359035) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 136355548954736) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618214931) (lf 909834883244310596) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911023) (lf 7674737328758622568468) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 3342701) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369155862660497448) (lf 990896930509520904) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 135804116164807) (lf 7674476113383164837896) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147495) (lf 7231970447087142141994) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159239) (lf 138548129792016) (lf 12282159239) (lf 12282159239)) (node (lf 16644513960) (lf 1098959680724000788) (lf 16644513960) (lf 16644513960)) (node (lf 778331) (lf 7674692286165279014920) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 7674674294856513683506) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 117659421818926) (lf 270351) (lf 270351)) (node (lf 7047094341) (lf 127550328922160) (lf 7047094341) (lf 7047094341)) (node (lf 9076870068535266164902) (lf 7231970430594467725324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 8560199080687033729084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 3162443) (lf 1138699) (lf 1138699)) (node (lf 12416524425) (lf 123159932829786) (lf 12416524425) (lf 12416524425)) (node (lf 981902380739747986) (lf 1099000917779185732) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507192074449) (lf 9003074038853966594068) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114909770817677) (lf 3506553) (lf 114909770817677) (lf 114909770817677)) (node (lf 4094107699) (lf 105012756086796) (lf 4094107699) (lf 4094107699)) (node (lf 104576584825608357357961242) (lf 6272640657369000624136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621024313) (lf 882806686598234160) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 6107389979) (lf 117658213859356) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 1004413778718703654) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248821457) (lf 8117459179931387346952) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513900345131228) (lf 7305757431078695960632) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237135) (lf 117659958689846) (lf 1237135) (lf 1237135)) (node (lf 129207314768011) (lf 936853737799548978) (lf 129207314768011) (lf 129207314768011)) (node (lf 136905372803241) (lf 7231871355800711905300) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457297) (lf 8560181070686570725444) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p41631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44248ca50499c3a3c640cf8dc49d5b063c8244e018e6e15143c14dff9bfe380424d8eac9bff124c2478dfea3570eac066909ea01b124c80651a98936124c80751a78322032410451a58b56181a8d1c211118606ac40dc86b103546860bf873108ba13fa8cfc739070515de2ae8576a33b00b41db519b8ba6181a8ccc6530ca2166a8cbc8bb11f723f447d51958aba08442988572a3270d441a489a6a32302ec0ec518ba31629128c7cd6519c6067c67c518b949a11745294ce1a31633840d181a519a1338667b819f19c146362e98602a31733b466c81a11ac540c673c9015092240c28c4c7a10f521dfa8c0c6af2301461e0c280b503a13ae63e786410f013ace7028eb909223aca8c2cb651966124463f51839e5a388c2488f4ca30304ac240517f8c52166a1c2c3a7070945f630a80850b1a0a34466883d90d220f28bdc9b5068a28128bccd0519ce067c66951778242120a8bac5690aca13c28b9c04b04a945c62b3856908f945be2ed85d70f7945b61488382a2d70b644f25169824212028b3c739070943ae3e790eaa2cb00a403c51638676057c03c48e38ba20f3241fc5d304a11fb633b88e3107d172606182c08643172434d83210b1a08e43f688cc870f0e9c1c35161874e1ce41c3515f830e075a8aec54b08b1456e3e086b70eb5456610c80bb02110b461d582d0a29f453c8a9428b810a0a2a8abc2cd22ab197c32d859aa2a70214147515184e60ce412b514f91a21fba8a6d14d1a4a03a46dd514d81d603b466b514b806a0502547ca81151e14945434db584d609746da51499a2234d412f8d9aa28f1f0c3ad4e899d1209947945145874e1a843528388a103185c840913ea287008c89e5141874e1a843528382a27f0234147513d8b4e0eba41ac5a70c2a0214011828f106a0eba439c8b510e544ee2de8039044d44e62dd86d0a26f1c841af51358ef6366625b86d29b2336446cc848f1ae544ce8998499091a3652899cd9109263662898c5950b2e1d12897c5910b261d12832c5dd20c944b609d81aaa25716ac2e99104a25319341d282d901860afa893c55d0f96110c2ba4789817602d43c4804f002d434604290d0a24b16943a98634a24744143e687bca24315ac2b483d0a2070874881511f811a0a32086c293052a101a083c10d03e2041a88ec035044d446e16b892a820b033c08251198b361b04322511782561212192c3a30649445600f801b1bc9444e02880d907a1444600b906b05e20ce2887c095080544362b4906d002e060c104510b922220fa884c8b9220f242c40a51058e6a1ccc2cd5103819a042a880c6210cc543fe04a8404a1fb1894200873b0b3543ee39b85450f0910a62b580d9085143e604a8406a1ef1cec238851aa1eb1514879c39b0f0d22fe46088bea1e300bc8488016a1df1cc40bf836aa1db0e9c3a090eb8ca21ef2874c567074e1d0c3de50e7806e0ed2872c6af02560be20edc69f0b361ba436a41d983b207b40ed50cb8b1a432c31a50e3868a27e2870c09b0b2a0a7c86fc18b002d437632b868ea1b71ce43de50d98f9e1dfa86bc16d21ab22944888804a1a71d4431a50d1803603a405450cf8b1e0f32866c58d2197235c48188c4a193184c31850c78c2a18c2862c7530c65430e31a90c190de236e47b88daa17b065c0a14835a17a20d285fc6f702c60ce243fc87f217b240c43650bb8cca114a85cc5a9004a126c1d750b78d0219ec3de50b58d5a1d0c17d50b3842207ac2b9881d122222da3fdc0f31212242c3fd50b190fe240c3f750af8e161c5c3de50ad834202ba855c1550dc242a60b890a78e0e429640688c111fd428e25f807ca1431954347509f8cae0b420a5c3a302a61b8c193870710aa244447c41458e6e146a03ec14b001e051203dc07d001601ea84ec60121371c4439187bc8c6f174c13d832f00a60952319c6370b0a18ca349d09102811a3634687a30d2542663098634a12f18a404f84049d573e2c1398eaaa12b1d041c150938b36198c35087bca123047408d820888531984214508f87560b3a81ec56b0cc210b23c4c1b1037a02d4104811b20791e1e3c3879f0f1140f605f8017036206f481e482f8ad610a23f6c7ed105d42364168877916a21da845c79d0cee243c471c91111c5420e481887e91a3240c41a489d8c2a420a3f2c7e511391f7e3ef88d0a11312f41d950878b7a0ed2842c88111ee226a841c8d70c6942061f9907f8fd220ea83ec87f1206235a414c905105141ee2dc8884a0f316bc1da4885898e0eda165c3ab05951fa63f48884a0ef20a44828836a0eb12f41db48279206209a41cc8f7107141ce09084a9029141c645e87ff91d21ffa837c219016e074a836c15d02c2005a835c15f02b6005a834c7370312146a833c68f0b561a42832c05704a9418e42f8911120d418608f82f88db301bc03880168da71b642c986d2a0bf0d3c1a08a04a0bb19bc3358fc6a0b7047c82cc6a505f1415e0f781f703ad41560c28189080d414e2d086fd0d7d3d7e82990551ebe0c1c7dc5055861a0bfc7ba50539ece3e0c1818fe8a0a307c40fc81d6a09f12542448fbea09b0ca41ac504b8b2e0bbc12b50498f4e1e7c14b8386a08f047c00b5045a08a19ac3338f1aa08b3c743378ff4a0834104821c43d086629a2820ca87087e256a81fc04f207b014c104503b80660ee281cc02f0291) (q (ReplayFast.packedGroup 6 0x16c11485e1050d4a7615490dca5371ebc3c2523d843648f294cd091028d4a5e3a08299070d495e1d39256a52b00a48a88016a52707e40855291805a0eca947c05509b617641e7528d8c821a3a945c1890a7e075a944c11f028d4a1e2c885990da949fe14b927ea50b0a0c34651ff8fa247fa941c7cf0c824372940c7ab241149fe1768016a4fb16c4303527b84ea0b2a93cc183030a1b6293bc29122c149d605b910ca47f05e491f52738306061400b523f872248fa938c15302e149be19882f8a3b717b403591daa4db48a4079526b830e4582934c183027a0752933c577238605ca932c7a10f521e12931c63524c31fdc46f525f8fa21ce43c2525d824212a40a3525b8dde1ef292cc64f0819495e39e838524ab1aa43de5245830e4912929c7e91041494601180aca49f013403a524d8c4e0a7a925c741070d4926148920903f24582923c5330f8a15d2922c29124874824920c7ab070d48fe397836ca47b1f5c2c1523b8b720eda91cc23d067607fc84f48c9919248de45484d0a46b01a40795233842e01a4918c577238605c2917c33b20bd48b63ef88d8a45700cc1d9522990121ff2913c1ad244b441c45c8570a44741c42bb5221a252442c3fc521f80e2487605c8106a43741ac19d5219818e103a90bc7430a3d05de0bb81aaa42b18fc2cd5213817202cc00b52118dca056426851f58c9647d2907c02f017d483639e818b05e60e22905c0cd24130a44847490d915e204a40fd107103d1d763ae881b90362432903c0cd22b148160258252a3af475c2ba52038ba6094a900c5b5076147fe10d854b0b0547b68f6816aa3fb062428e51eb892640123c7c5dd079d19d68f586748cf3064c3a1851c8ce719e43c78672a3f7033484751f98056089a8fbc0cd23c547d6062840ca3e716b430351f18e6e14728f7c02b22d947b68838806a3d722fc2bb43e9877a0fa28f4c45d09fd479e3258676917f22fc475511ba23603ca8f2c0cd0522478e32b908ea3c3198484742c18c9e0b028efc5d10c0d20ce41988eca3bb16bc1d851db81e6446c33b51d98fca21c28ebc75d23ab23cc45c51a7a0e203ca8d0c8731041464e41e8822a2f700d48b6c5b1044d458e7868ec11dfe20d46dd51578fd622da8a8c0470092082288fc7e71041232e0f588caa237200c47651198caa10aa888c6550d1143ae06280f2a1a7195434850b3891e384a856c0d10595420632b82cc90cf219c461491982561abc17d4789805e1e2248bd15104a524561d49110922716cc88c49118aba42ca487c3a922c5242e1d591569213008485649058b4a434a0a5c3490295240e2b391a691fb157c8d048f78e6a43aa474c08d210117261d285c891830eac8b648b5a32645ea451c2db223521ae30b911e857f0e9415f45758aba15d2193c3a3064d0b061d282c086470e8c191436987420da2161c3a5058514062af8500881b158c206481d90d62072433c86b10cd2176435885c906721ac419480f90d6203a401c86b100507ae46081ea91232304451481991822062434c8c1112120064608800901b2304406400990d20022425c86910951fde43487f68fcf22d43f347f5916a1fd2473c8e911cd223e474888e90fb23a443e48a191fa2282428c8fd10a122a647e88a890f723f443d48f392162422458c90b1161227e485889e90c3242c430484f9216213a463c911118d1fae48887ea915f244445748a592222292444c9111111217e488885e90ab244442a48e191c223ca459c8e11165060647b8180910323dc440484791ee211a3f9c8f70fe522564828894908b24144224825920620923edc9030fb5225e48188968f3b24643ce48cd92261e72465c9170f39232648a879c918f243c3ce458d91921632462c8c70b192096462858c904723342c64821919616320f5c82303d5207641281ea902320840f547eb903a07aa0c0c811030100263f580088fcf1f9c00447e38fc600223f0c7e100111f763ee80088fb71f6c0044815842215742ba88b9121620540bc81ab12121cbc3ad88b71222217c184836a898700dc26183b686df0e841b7436787420d9a1b5c3a106d50db61d0836c89ff157c27f44cf8ac2133a266c561099913462b084d0881f158c20745738aba15ca2b7c55d0add15c62ae8570a363159c8d8519f874e467a0a2c5670289459e1d39166a24f085c893513f8c2e44fa88bc6af222d474e02690cea1df0e8487750f78ace43da84fc3ab213d474601983b4a0eb16bc83a5095874e4252834c54520d1422601b9088859b0eac16642d387560b4a216c56b0859145e2b38516884f15ac21344258ad61092215c56b08550cde1d4833686770ea419d433d87520cf21c4c3a707110e0e1d3838287030e9c1c044e38ad2138a19ac3a906690ce61d483388a3f159c28f451b8ace146a28cc5670a3114762b3851c8b0715942c151cf8b76447285fc3a9217d47360199078a39700dc83d51c98cae1a428e3c10b009e094a8e2c16d238722ec404c8fd10110b3e12782550bae0b3a039c2cb01aa033403951c18a0e082240fc81f03d546fe25f86d2a37b165c368483191fa20c242cc8fd10b146ee0278208a373195c34551b7830e0742759c24f04a2002c2c782269bff37fc75951b5897201f28d9c5db0ba61ca21dcc5b5077146c60c88144a35f015c2ee83d0a35b03540688016a32b) (ReplayFast.packedGroup 6 0xc0c83d8b8e851f2da4263800126a60e9c1d482af05460aac5c58b6716e618545be8b2b259a2dac17f836316de0a3c14088d1170e235c9bd44c7898e2cac9af84c726fe0aac1cd8af916d22e0c5c58b2b26a61ee410287a703e6289c5b7827f05022ad40818b870d16039c334813312394dfe2638b8317162cac9a983a7073a065c15082ab16ce2da457c861512e61fdc46f8a2716de0a045c3937b8b3e4de63348630944f0e9c1d48301061e289a9afcb7316fb0e9c1d48b7c97072cac1d383a9055a2dcc5bec311060a289e5c78b6b110b1a9417b44c7874e0ea49668b6b098e2e3c5c184c7171e0ea41d392cd16d622142638b8f0b4a2df41d483a7259a2dac9a9839d0e8e289c1558b6716d22be430a80850c6a23743fa80a901ce2ad413f830316dd2df62638b8f07520e9c9668b6b16fa2e0e5c582ad11092df61d483a7259a2dac2638a2716ce065c5c7861516fa0aac0e68af917060214482926101592df64428b8e944f2e3c1508885860e2dca263c3a9074e4b345b583ab110a2df4263807d032e4dec5138b6705462be4056807f010e4de2513cb73032e2e2c3d783a70f4e0d8c4b98af903962e0c3c28a2692e7021405644c796fa2e2c4428487098e2ddc2d3913d10da21bc46888db12e60aac1508af916ce021430a935ea6fb15e42ac4b7d855e2be41528b67010a0ab45b98885015a065c0d28b83098a01f2442c3a9074e4b345b5888516e64df45c582a516f94df644287f711be1fbc468897396e60ea41d392cd16d625cc57c82a316fb2d9c1b18b7c944f1d5c5134b7d874e28624b9cb7307520e9c9668b6b12e62e0c9be8b6716fa13149bf938296fb0e9c1d5860d0c260a7c04f8b7ca70700d42dd83a707561b5c2cc829f270300540a3537f8e8e18d48e585a716ed4df61b189778c2a454a4b9c0a30c5a1ebc1d387a703e607ec1d48521034a1d5c0eb878512e60b9c4bb48858fee237c01a85bb074e0ab41508b8b16ce18549be839d0e8e221431a537d855a2e2c3fb887507364df43698487098e44f45bb537d806a16ec1508b67055a2e2c30a87f711be4df431888858b4e22145bb537d96d219a438e8b86a6f70e9c1d5819703922be4056807f010a021c5b3937996fa18a414f5377890e0ec29bac72706b14dce2d686d4a6e30ea49b7c72106b14db60e59038a6d71164417536989a645a29b3c4d326cb17441e7536389664d860908146a33b16e425d919ca0f700a483d535f874e18d4056935d8e8e065c1ce535ba6aa0d5a9acc02d07694d5e3519176a6ab1e9c1d487b506aa1ca29a9d34d16d60ea49a98b8f06060d545b75353a69a2dac1d491cf16560c045b7872106ad4d46015934f8b76089a9a6c3a707520bdc17a85932697003c113534987520eac9a3c04b049d44662259118a68b0e8439788c6a687165c1e6847988f2138a9a0c7d30bfe1a2a92ac6ad24a94cfe500843f12654abe00b91ad255d4cf63eb821d089a160a99dd08f05a20a54120859aa6731b843805259818e496299bc7a10f621a2a99ac6e102aa1342999c1930e86146a965c7c525954cc610a8069087e499a997c0c90196005a996c1790e5e0daa995c39722c14ca637a833ca64f1f1429285748333083c45b88bd0fd61ffc0cc80f0a64b085c21f8576a647055437084cea6432184466531f9e660f5c79441ad872206b298ec8bb117a23ec47387070f2e19c298dc125002d21762bb931910ba230a878c09321e14c361a4930ca6330d240a993178dc60c9a8f3c5eb23cd4c560b184e2a6271cb48eb5311842a05c2987c6e10e054c360a99304824b04a40928208a61711ac27a5309885a113a983c00d002201e2982c7c92463085491853038e5a14a48a35301874e061c10452ff8a7e160a97ec187070d4bee3cf873d0e82419c2cd527180d249c297cc94d087228fa937d04b24dd0b4e11e82d2a5ef198406c842aa5830564960526b837e42421ccc39924d54bd621f895ca5e7061c8b352f18d4a1b52305c17b0a5644b2304c6090b1e182a93bc18724ed043633091e101b20b44086823f04820f3c21652ef81aa091c1685223842e488c079526d841e04cc034926d02e5455e2ae815522ae15da072c1790742083c07281a701c2039c408c811101205a2072c817102620243f580e502d14b6696c818d05e94bb62d986d0a5d700f411c52c58cc24b12974d1e108a54b9e0ff833ca5cb01a40b852d9a1ca4b6417b52e3826608340d552e1901a216a96fc16d06d62184403475d8eba06aa96eca890a66265a96dc7a90de21bdc8b4851aa5b31ab428d52d7805201d296ac15b06694b4e44788bca5a3060c09e81d2a59f0b9c877479d82b21e72966c11f05e94b2e2b991d5a3aa1d6a3cec56107421b94173832510ba1e724f6c0c5018627b2964c4850991475e3e291d6a58f46b416852c581b20b42961c1e501e54b063728324a54310fc95052bf80ea4af60098140a5771af409d8e78a46f48dc44652b9831a082295bc1f9105d20663d087a325511d7640c8864835b05e4397875d03594ad691480f0a567202440852b184a60cea40ac53310294abe149908ea55b0e8442f87eb06d605341728338a55707e428e52a7847a0b3416587b1254d4aa611e82d1254f07fc19d51e181b24782952c0a925471fdc43a41778fce20ea098c13102ed4a861a09232a53f))) (q (ReplayFast.packedGroup 6 0x51745ac8747197215942b384b90a9d517627d875128c23272549cccb0ad2159c54940e3999615a42b380e3152732b488b8c0928fa5172071cccb0b520ebc43888e110da225c34b846108ce04545ac80e31972520454986bf0df651faa40c7a50f660cfc394947f897245d2549ccb916b215942b3946309722a4aa31c155042a1f1429cd1c50ae5038e66585a9075e21c4470869710da225c2308467022a52046628b59022e043c0038155116621d43fb8aa70ab651fc02d802928c605040b78197100a14e429b874d0eaa08549188c4d0fd6072459080e3014d520e1a890aaa8ff2b9c2d483af10da225c34b8467022a043c230815510e222cca31947f0e9a2d642b4856b290614dc0cb83d70282323400583caa90708540b6880911760f842bb547f91c216a42b2856928fd52062d485650ad21d44a3fd4290d7d51f6254942ea8f715a42b583cb00760022a3cc04d2241517e24d848f28be2d629bfc7ad0f4a15942b3854f0aa2073c3c05171894a159c2b4847f22e2164c9bf54778ad215aca1154758b6a4742a35c4b728d5130e2da84c2a8c70c34a3154738b6a51c625a83b0896312c4a17546f823e51b61c4839ca8d715942b3854ea8d3159c2b59467813e18a420454658d4a0beaa31c2ad18995186a138cc4a8bf50bc656545d86122d62a2dc4b70f0151662b3856b080610040068591076d515e27d9455a21e3272a29c5690ace445aa28c5690ace15ac1e483cb0b2a0044204544f80fa1eb410187a50f660ab48a5877f023e16ec3649383289b0cf41ac544b806e12f40a354498aca15a427a54478ace15ac8878401284e2c843068cc50b4e430c8a154458d16081c0fa85b526b24744081544387361e1245fc8bf0ced51069519402a87f02a43f987e0a6431cc499092cea87b0f2c1e4800b0b1e0ed2a1dc2b7046d50e60908484a86f16dc88e5421a8422c82a17c5690ace50baa1ac11f229550ce3519170a86307442a8542f824211faa16c5b723f150ae2b2856928531bec27a54278ace15aca12c61d0801508e02683caa84315a42b583d5162a0f8c1e5804d155d507e3a18193070d507630993d58b4e4f523c7c0570f1d506e8cb8702a1b71f3c86d4c89824a3222a0cc045046d505e999851b03120e729e1c08727855056430836aa827162c2335411822a068427d897308ce225c3f7540f89f629baa06c6f30b35502e30e8404a81318a420354078af2113a85dc61307e6500c85d8630a80b039ca01c087015150062a781890ab14ffe2a7855927fb062428f53fb89ee1bac27753f98f9a13da9fbc0e701510fce043861307e54fd61948254a7e711241e647dd90521f729f8c32905f14fbe309911ea7db1bdc98a53eb8b22163c20883cd002210129f4c297031e0e029f3c23705c2211c41553df874e07349ef53e586362c1a9f1c8f90e0d44d63909134a7c30c6c61953df8ef60e729eec77727b316cc36b53c78c2a18d29cbc7210da9331e39086d2964b21d41d74af580b2005a577c25b278d27ce9e493cd269a27cc9cb8b61164a0aac629830b186e09fc1408aef07c6331a4f9d3c913e60c3c57a82ab061a2d024f9c3a707520bd417b85990756005414f934d27b218b49e693c9051e1ebc3dc87a727ba2bd459d8b2f05560a043c08b4116662d543458753056e19a44f953dda69a4f7458682ab062230ea9eed3df05564f729efd3df160d4f761888c1704fe0a049edcac707c6312a9ecd3cd27b24f249ed93dd16b64f841878c32a7c34d3413f828115d20f8c66053dda7920abc9ee8b07269a4f7e13f8281155a0f8c58e53dd861e2bd29edcb0d055e31d29eccb25055e33325c7c027171d4f5e0078015017d4f561d790c10c614f4e34a82f6a7a30ea49e7c72706b9464e2d59192a79b0e9c1d48884a7970eec215539785ca4e5a9e4c3a707524b329e3c2b705b90b7e15b82dea78b009c07e924e920b185448253c389f60fd25e4c3d517914f06056852d21314efe9df801f00362c329dfcacb00462ab29dec8dd0fea4e4a9d8c83b0fea25ca568c6a309010a3e14783a907564ec456853bb8b320a7a9dcc71d0c014ede25c8146a76b02140438ba1271e31729d9c3a907564ec613b883ea3271a0c3004ad1a6a62b441474c89894e1202571c617232644fa568cae3276241ec9d993b120f60f541f18ad095c731bc83d8c8927620f5c57153b398ae0f7456553b184ea4d229d7c5950c894eb644788aaa75703f496b53a982aa4c3c9d3d0a502d94e9616c89dca747187487f53a18b661ddc367539f8b321b429cec0e7014b1f6c3f780a4a737002c0098146a6b70ea49ad53998026095a9cbc3a7075231ec4428bf6a72b024c14f5393810a02a29c8c0fd0af211629c7c3a707564e36314809f053d4d4e2de9352a7171854412538980160ed29c3c61707e54e1616c89daa70709cc88e537f801e0eda9afc59508094d4e01c83b4a177102c06e90baa0f70ea41d590758bba015c12b503b8c3a43e25c7c0751717004405f4b878822425a5c1c4d316fb01341e74b77811a185c1fa4b738b720ec25b7c57909dd2dae006829e96cf16e45b34b6990b620340b64b67898240ea595c61d0c892be62d79358956b15e427b4a27806e41d248ec8db0c69131e01c83b2851f0e9c1d49353098e0a3c57c801b0046008455a8b77165609fc9668b6f16d6) (q (ReplayFast.packedGroup 6 0x450a626c6150b3e31a43a48c6d0ea230c634b90ca920b125448290c122852a5635d8a9498131eb43d28785073601f208bc089014e045c5ae4baf897a51625bfc2b727cd2d6600a814890ff15a42b585c70b8a21fa08bd451191e0f5408b8c788e9b1d341ea8b4a969f1fdc9c94b4d8c2a234441289770d3a1a5c1b08bfb131631fa555cc79174a2a8e30a937894d3047c0a040a7814e12bc48ec4b901bd23be3be855491930ebc95180ac9167171c01e8265046d21fe64791af171912b6256942e895f12bc43f8b4907aa022243fc7e310fd220e2b2856709821d2c48e487f81120f645a744af895e4d4c5a445c18ad215ac9c483ca895f2d2c3a68088814f02240538b53169a12bc5a485c116961d36a3b83e3156517061ea8b488a6f15a42b585c70b8a2cb48d78b4a895f15a42b3856b22e22d4427d8461169629e41de8a6688c315a42b5943c814f029c08bc4bd01bd029e53484af011251f42e085a30046029c08b8c951942122434b83af10da20942b4856b0b8e17145bf91af1901045e04485a308c20f8c08b4461804612249e1887f075d045e044947d08c1029e53484af0b820224a3e8117192a32cc0438613195e029c230cadd28ee0f5464240a7a8fa029c0738bd4814f125401185a3075e21d43fb80a7034a0ab46224117895e045c6508a690b8202242c580230b4612241d7887111c215942b494290d7e1d443aa8c9f055a310a08bc4af0c26185c08b8ccf054a2eda0abc439018a488a08bc58b095e29a42e08489004602242d183af10da225c27d8467022e11840ab810f2106021c1f8861310e222cc47088750fee028c0fa81fd0ab6220c014942b0d7e1d340a0819703ae029c29b8439018a085c2bb88b70fd60ab45554883895e29a42e080890c2e184c1f18abb054a2bb22e0c5650ad23184a1485c08e9315a42b585c70b8a170e5bc91af18b5170663f947d18d2022404385a1091613ec34b8aa30ab623bc230846702ae2d649e188830fd2238441086bf0b82170c2e287490e9a23225acc6130c2e31e41528ba491df226c44b888111de0fd435f86130eaa31e41568c3c9643012c03c4ae78ad215ac5c891af19252a9e2b48567287129a625780df011232fc53484bd18da168424383af10ea1fdc64b8c6d010e15942b583df194a114406e80a894d3008c25e8c6c942300dc1dc45018ad215ac2e385c5170a46bc64344af81be022424384bf16a62d34043850116ba28442578b490b46008c1d788750fee02b40d282ad168528465a980a303ea07f40e98b5109f6159c1568b43034a2602280c087090e02242cf861314222d442578b4900460ebc436887510de420c3fb88db0a020fd2508c61301124f0c84188d70c26167c4c7d3791669262e3528587823e0bea280c0872781022606f8089096e29a45538b59131631cc4c78b210046037c24380891972129c656850122860ebc6628587284e0a9464e9411175d14064c78aa719722d644c58c731642008c43a87f7142202b45d780870a012a9e06f84bf011129a606f808914d212fc5ac4a69931e2c8406f8089034229a2549c27f23f129a625b8cb89423263c590898b18e6008c0d08972933f25cc951913c931f037c04485670ad6129c25b8cad1972267ca2b898e933f022406f84bf16b215942b484f50e4230c40b38ae7004e262c639856b079601d464680fd07a6329a4c7c08901be12fc5ac85650ad213d43908c3102ce2b9c4c782030f66159c2b5804d0096323419d83bd068228424cdc5670ad6443a4c7c5670ad6515404480df096e32e42538cad0ad2159c27d8a789317037c25d8088923b2d9c2b281f503fa159c8e594308e971dec2a74501a8d23272044c08918e614044788cb901be129465687e3194e159c2b5910f193a13ec3a548f1806612d41dc937e8fc71edc3d285650ad61144a22844e8e97159c2b58a670aca10c453f4501811231cc2809477191a2c842b2856903ea07f42b3856b09de12d425284bd197232b45ac81d303421d2c64e84fb13360ef44cf474b8ace15ac200859126b114060448c730a023274a2c84b519722c840fa81fd097a2d640e981a10ad215ac4c5898f28a20ef4646450196422b9c00d808918e605f466580870a0232e406f84a5097a32b45ac869709f60454233805f0fca1f8a280c08918e615942b484b509dd05f624380df8aca15a4277408999960224243945e8113332c2d48089004600945908b5928fa32b434b817d1862037c15782ab0df6331462682a30ea62ebc35f8615123a23c20bec7a50aca15a43d9833f01c71ca427a40df803e2b9c13f835e8113332c2d483af10e223840718a930d2e302408a94470d7e0c3c0998311189a05f4044874b01bd05f66658cb90ea2037e1568cc481130ebc436889708ca21d42908c4d0e5a1d1c0aa87f7154e15942ad85670aaa073c59080df011205f405640df8aca15ac53483bd191a5144a3d80871939022610a8573117622dc40488af0fd605c4280808901be029aa23cccb15261a5c2d483af10da225c604811508ca04bc22d83ad0aca1bec37091750992148418786b70266511ca30c2150f9215cca2ed1970e0d511e545854d13253026a2e8b5919962a4c07186b7181232e427d94471939302666591b5039a31341838c09023e00d49db545d99962a4c34b80e30b520ebc43888e10d7e) (ReplayFast.packedGroup 6 0x32fe3d887ab0d62466265dc055079532e60fb81ef03a532be009815d268532b63108408995318642d5859a994f0a1403d4ca58baa0f3264fc0510411327664e8c8112b1327621f843112a1325664a8c97887e10f44ad4c9592b211045434c8584860cea640c4351475318610c80cb0411313624a849b1ced31266408c4918c20f746264c49990231246b783d91ae932066408c84991b09fc03d4c8198c232046264c85989235aa640cc6107ca3fe2626cc4d200d31861f08c6098e7171c11b4c6187c60f5c80e4c4d87ca0f6c7ff4c499892362c1ea8d7c98930f7c1e98d8098630a0c8f74c23a39e44742d8935a9813495417d4c038ad6033c1044be58bba44125ecc4a726292ece099813912f92ebe314809f0a8a101a5d4c6590b352e56062843b0c96103a5c6c09d0a16101a5c2c7a30f561dfa5c0c56725712de610e844d02112d7610881aa96a71f249874b51994251a45db4b4d85b603ca591c6a50da1274e55389d30fc616f458b83dd159d2c6e150908e9603229447c4ae78b7609cc11349d387aa16f23f1c5bd0fc6274a4eac4fb28264f0a3f1c5bd0fc60f645c047e38bc21f8a4e9c3d516f1263e13f80788b87164c11345c18b764e5a2dec9d513a6178425785c30b7a059c4c785c116012a9e25d80de8b87170c4ea83e313a5170e2b4856b0b852a3e2b2856b08a12756a3b8b7b13aa163c13a91f893ab1784a3c8b7b151e2754553898f095e2c5c1878ae695c712441d74a8fa8f22dec02582030f660b94547833904ea0952547d47915c51d262f085bf0b8e17143a489d328f22a3c2574aa7a8f22a9a547c5c70b8a1d244e985bf16f609d48fc8b170b262b9c18783110612263c54789d4962f09d49a84a8f8f6e081c5bd8c4106520be417b801306e2423c12b49d58ad215ac547474993aa0f8c3a449d58b8a171c4ea898f162e2b9c58cc4bb16e52c5e2f0830f095d27562df89d50b8a171c580cb7b15fb09cc89d4afb8e425122571cb7b156f09fc555c02b16412a9e5bd827900964fd2547cbfd235e2db24f7c5bd23a127562b4856b0791274e2b4856b15aa46bc55b498f8ad215ac61191af16e1247615b886a920b1224a07487f86520bda257c0a7095d12c62b2856709721542053c4b1014e072c2b285670aa212e425844c38f6e1e942b2856b0d16113a053c4b1014e130c57b4537839a01f2261c4c3164612b458c80890f6e1e942b4856709722c0434586692315130ea1084c3162114062cf938a8963029c04487ad0f4a15a40fe856b0a0214dc25887470efe1e148e782a105560964995839b15fa2c8c580898b0c2a167c3348b050c5e235c413944f161221fc57d91af04ea2c541ee8aae90ff171c15b831b046912c629b8501014e02243db87ad040e1e942b281fd0ace12c448289ef05560a8c345908f070e21fc48e85bb13164e0c4c78cbb171a2f946288bb3181a0adc1b189d30a4a27524c7c1fd0f5a0e1c10387b7211e263c5ec8c0318922ea45c289f18cd20d8c15b89d6931f081c3db908f0aca159c3ab8bc316ea263c5cf49ef81121edc10387a50aca159c58d8b230ea21d5c5948b0b0b760a849c1908f15fa1a2c5808afb131f0adc33489ef0a4a27c2482c0890f6e081c10187a50f66241419d898f16362c8c5848afb0ea21d5c5948b0b20b60a84582908f15fa1a2c580831b056e19a44e5498f8f661e944c7872914af12fc06f498f855621fc8df891d999e32fc3ab8c54920b24142dd84bf0dae165c35280350f761edc103820303ea07f43d9807d028e004c48b908f05460a840eb490590fe2ca46678cbf0eae0aac62a487f90fe1d443aa8b230556314243fcb1b19761d4c1558c488e9b0be41c444b18a6e140405380890f6e1e94345891d0e9a12c465d866914c11d362b38a56896324742b48567120a19a4591887f05560a8c4cd8c511766327c3a6911709622a9c6068c790d2a0d8c2d18ae2923b159c2b58b0117ca2f6415582a30b3e2f0c5ca891d221e2f3a48ec6152132023446b88d1210644fc1fa836309f62eeca298bd4920b15942b38a8e8e9b327c27d8cae8a6f2d4c2808b5d014e2bdc04487b70f5a1e942b2856705561e1459a868b0cd22a3a280c0a70a020abc57b45018e9a14dc280474d855e50848e58b108a6f0ab43d687a50f0614dc2b382af28422c445858b2909621d5458c84fb150914de1578b1a8a03509c1578b16822f129ca1940a7814e509c05394690112045c2cf85010a6e2cc430a89050e9a121c25184b7096a2d445b28c611691241604481170a02029ca348b31120a1d363a69459169124165a986150a6e167c243890516ca12ec5a4914310de236c4c749058c2a24143a88b49094a30c45a8469d895650ca280c117014e24745d794690a022e94a34808907aa51445d34501975e02242cf946928fa3134640850118d22d3446b8aab178d14060448baf28fa313464086150b3e008c2808c730d2a302465984890d3a20d460a83610b0d30262dd84bf18121b5a640d46901121eec3db820704061ecc2b3856b0b7e171c2e28ae70b7612fc60486d70b321a94204801122422dec847891698e7008c30a88c5104a432c3f9886d12e614d48a14501806a02242b3856b0a0232fc2dd84bf18121b5c34a8599118a10243f98015217a25ca626c6150b3e313448285011952123c630c6972342)))) (q (q (ReplayFast.packedGroup 6 0x1abc2cd529f85ea1ac242ec85d261a4a7c0555519804e01e2a08c215268a504445d44ff8e6205fc27f53e38dc222949f1551788da13da384c1390d7605ca382c7090f1a1c12a8ac77b0da5544e3708706aa2353d43464149823e12e40a4550f81b60822381c8bb117223ec47987030f26456a970d2e10649543628f81f709c50d160a98344aa1704e4a84c21502a64712a83d10716b9223e063815982b2223aa82c72f06d15216371948501551d6635b8758911f0ef4372888eaa07128c28f54fd89ea53f427b55018f8a48c27cecfb51f3a0f547c854ff894a138aa5bc3bb296d53f623593eca38f48148e354fb8a8a47f2a7cc06929c54c4e4a8893512be24f42b19312a9ef04cc9d3d3a70e0553d632a8450a9e7114434641af826606ba9a2c7c90aed4c4e37187c10d6e4d1498954f188b6138aa77c0150026036a8e2d1c50ae13bae07394ea9dcb3bac1f18ee4a9db058c19e54eb82660e4c88c8533117622e4404910702d6078c5ae54e78a3e128c2ac41af872606ba89fc56d227d133e0ac84ce933b04cc09c899ca823054c40488fb02e209ac05541a781ce069a990c3a32641468e8d185748eb31d643c987029be30834a734de58bd2504266fccdf1be20f8c6f254e98ce2503c38454e7826605b2a68c80902d54e5e21e94d0a46f10f49cb488fa46e103a0efc3bd29c2538c45581df111e103aa72c2191805538e0aa94e121ab43540b85397842a4e5aa70c15529b1537e0a98d80a9bb147428b818d0901536e3e4885ca9b30ef437084d090bb085442e54d78f9615daa6ac53d0a39534e0f2840e829717a40a554d18bd24e5a804d0091b19533e8488164a99b296ca088a00a9971ee43db87b1067a0de410453978f964e5c2bb52b3a56605b2a62c0f500e201bc2c8858f0f721edc3d8866304ae531436c906b067253260938208a98b033ca6254c78f9610f491854c58122025460194a1084d530e3ab87531f894c2e98584f6a983064c0c58482a97f1f24852c171214a1c0a98cd2e1263152f60b1833a8a6f12e429b414b8f8e052aa5dc01300e952e621f87c920e1409e371815300b9407e6cd9027202d402680483d7203d41c610b857720e203c2a0cc5cb283152de434840ea96b08f41ac54b39f2235341eb8f9c864f215419354b1824e0dcaa4ac103292a041a0b9c70911fe20340b7c17303ba05ba8d7c1e303554426275807c835f14cc88c9109035d20563e28814a22746bc88982caa95f0f3406a82caa95b2a5402b8661194952ae27b84f50946138aa43d487066d52a60c586d8926f0d3c1a08936942f0d3c1a08a16a94f41747db86691f695296a528d5304be340aa52c26b04ba3a7aa51c4b50765506e48c833ca14f01242714d8583260e2254ac05704a51f8651e843114b1103637190a724e1024e068809283031adca0d8576826f1adc98741118d6e2a52045cd851b3a0f546bc405d8d6e1f04062856304261c0c47f88f9101a21a40f59345118e05b40b8840d0222022c3968133026e01740c087e0a943015426d83ce86e70dcc17d4859842a2162950c1532541216637181530f9215dc45d880910b223ec6c0816d06121c0aa4fc669201139b6a4d8e6ca93b39646268e7ca93719bc3358e7a9cdb39b43348e6aa93304e435d8e7d0cd239faa4bc1390d760c5aa4ac21d089d524e277848309c552463e086b70e05523e37181531195523602580490679522e3e49489842a15daa43c15b05f552169a288f8a9031984229547f856e45f2a3ec5790efd51ee20b805707994da60069368a8bf1f24a1e54598f721edc17c82f706e6048c104409381260b2aa2bc13328ab47142bb5451877a134286bc6e521ae1342813c3d7204d50cea19944f83fe040a800c3dd07c64002a24c4eb08ad511e6aa80e71bb5511633084549cb741ac1ac4cfb99f60f8c72d5441824a12128a4c26b229150f6a2e8576a873104c84b54338b22163c3dc935b0206300c0668662a86312dc27b40af8e4213da055c6e30e0d00060578001015550be02688e2a853008ca209142a84f0f847f25421a32e15da75fcebf04ba3672a09c38502461b62a08c7c70dc619c4383940f91f623929e1c54908ad4f0606682caa72f22f44738670a7171c9c3045389a06e0c4473d537f869e297a9bcc2c70cc54da60088074a6b707b40fc8102a6af08640e85343882643fa99dc1552461377e02683cc99b3377c1f18cd8a65b008ca0e53158432040a989c8f90e054bfe7e783e31abd32262c9858f06524fd400982fc822f045c64452fba2aa4cea933c21524cd4aee3d592faa2af08548ab4ae3804a2b8a95cc525262549be029926ea4e3084c93852a38a6a4aea919c43f246520561c788149953173465450db874e436a945c023075d42662d39098a48b0e549224fff84fa3ffa642c15f19092f6637b8bd891e32d9c47844798dde11e293bc3912659491e2549368a3df0e5c93b51a184364bfa8c5c21b251544661089246814f04bc05344b389664d5a834c0cf22312e262b390688fc71f8c5c4517183da07e4084513f937210e44df5121810a18541464149806a07340a4510fa122052285ec029028d407602691649fff16b438e919a9ff317342e787bc9997150c6654d818dc60c926bec5b1050d35be148941e9ad715d4969840e999711ac662c1890a350d1603683452621) (q (ReplayFast.packedGroup 6 0x8a41218a3720be06a4aa887a30f561e1489c82232b5204445d98e4882233aac7c48669022151bead282211c8e06a422495a9043a1ec408181ff01964cbc09595af28dd0446088899d1cca39f41ee8cfca8df1ee43d8958f122e0a1a723ce472b4a08743d8946f09e6138c0ff815d02c2484c081546fab4a088411183b503521124aa88579043a51bc3dc87ab0f6e1e8c3c29139099251ec05d80f70d2551ee3d5935b02060acc82880c90c4650d4821546f89ca1124aa88579043a1eac1c582ab05424d6c081851b03fe4cbc968946f0d66428c89c812d072e0b944c08df1869e28da4c0c31510a62134406885f145e26040aa8df0a8df1eac2648b8528dd391e0d495a5089256a4aa88579043a1eac3d185d5194a0f24a3d95950cc64404005801309ca0a1c08185910a2e0aac1d985c1028e02ec3c08e47176628dc724ce490d6e0e4ca9589849c932924a4c8a609c8f2ecc7238e3f1c862414724498192ea43bc4c055bd80ae3292ad2d5bd016602e427a81a90f62088ca9495c10cba1964ae195492a2e0f0c5d495a5050e56ccac855a5844656941ac55c3819e03fc20b9197050e545c0b081632b21545e3d89516ab8356f411182ab23a206a4a9482a3016602e427a87ab2aa2113c8369293070e3124adfc7b1194a015c009828705f656baadec10709ea06a4111844f2b77041c3d880cf082e040c0f79517aa2e2ea2ad9cc8512295696ad792258b360bc490941a9a44a06a433f95492b6617ec05c80bb0f620a0413b82ab05460cec82f95b7267a08748da810b2b4a56e64bc8a1902660e3471655b7ab6a13d2aa4c1ef2a9156d63d89517233156ce91281a90cfe195405c80bb0ca632941e495950026042c10e84f7090e195432890ff0bf6473433f86530cca0a040a0955f20be10c4acccfb71a9a3e447d38e33003a50720d4c0b3017202ec346844d01fe03dc0d484f520da56b28cbc35904e6058c98d41a989ee13d4346842f0146194432986550f721edc32387b107763294a5084d300ae004c104828704460aacad782a3028205d41ac91d10b3656641728b23232e132429081a913062974510820d02661d720d4c2150ae222dc45c8889220e56cc09981a8ab6308344c155af86b2554e139833ca44b041c226935b2b5e040c0f7821909ee13d433f86510ca619543d595ad0776329426980570016004400982870446567c19f83590b360ed428f955305de1a9414f82b3071648940a084c8a44b155451995b1244a261aad8c521085e195432387c90ade22dc44495b12b6725b490c897aab6348942aa55ad89ea1ec4ad655af89ea194c32a87b103fe5654ad6d51704464662821c2b3070a0a7a3f0d0430fc156ae2d59528a99b29642f494ccab531ee43d587b70f463fe4a9495a78b22198aad2d585265d4c6e3dc87b70f62016498d84e288eb1eac3d886b108ea005a521ca4314ba4a8c4c155a38f561e8ca038782ab43293c51f8159140956463dc87ab0f6e1e8cac8559f8c421012812d015206a0f548125023a0460f5c809559d819e113aacdc6a5227156663d587a31d7212dc3c255978122023c104513fa27e2492acac0510799534e37083bd29a61342ac9c2e7258156468b78256ab1f17342eb8286ab1b11dc271558b85f60cf2949c1ed2525562631090feab0f13940b25585a41a4662ac1c359050d10c65198431145556061ac827927da058ca8d833caa6308745bc9171019254c2abfc6bb145954c632a87b90f6e1ec48cc906d195e54c2abec4b7094632faabdcc31020d55e610a834f0e0555de35d8e4eaaeb0d24ab355738a924cf2a9ec1ef2a7955c6099820d0f821adcaa6529f88ee4a7aab7c9190671206e396852d02f6206a381c6b70f921c0aa5fc1530dc6085435b885901da52faab6c43910b955ae2968a30aad301240b255678f82083409a86b52a99545ea8b84e2aacb04cc4c355638d8a13daa8fc5432a3d55861a4885ca8bb4d14370945caabb10d410980692ab9557e3d88c85217e058c652951b09c514e63e28538aabb0ef40aa9219111a202443d88a902d60f9c24884ccaab71754a3d52d388620ef49698576aa4f173430255078a6204d41098069087e15c4a9388b903c6541a969d2d324315566063843102b151f63d587a30cfa51f2aabc4770d61555610b84390aed554e3d8816327da51ec19e55518b2e1664331515b83de160a40dc1ab1036456aaa7c56302a60392aa6c1530dc64e9aaa5c43110b154ce19c833702be094a912c2150f561e8c217867d0efe14849129532aa771f14099953aaa9307fc085553d83fe04228cbc7ab0f620bbca9e833c90bb08549a2919710b9551e3e4954582664cc2aa1c38d01c921763e4885caa831f041089534a25b05e41c6912caa7f1c747254539842a04e42978538aa7b07dc1c4552b8cca39fc334952aaa7714cc8d75539805e0502a9bd1970e0954d61c99534a35f08342b988bb1172202488391af02d954d629986b70e071c0c2b95533842a04cc0d581e3238954c69978208a4ef0f349f6475da4ee0e440bc875caa5f3ee42bc8fc4aa5b38dc2bc8e32aa5739f4a94c5cd0c012ea632e8ba8a9f3084ca7c55278a6204d42b89525a38605aaa8ec1632a3a4fb2a91c7b90f6e443aa90ce3b0cd238e2a8fc47119894f8e9f194e0aa3b1abc19e545782a608541a09456aa37) (ReplayFast.packedGroup 6 0x77c2df863f0cfa01bc32a8ca50ce20abc2dfd05f0222077c51b85bf14aa19540378ca51d9d504e3e08a5c9d9f1a34217805b2b5a0534a094e9587aa38ba52ac06f0caa329433f85fb0ce354f4adb45bf81fa4a120efc1df0c320444338821d0b7e02ecaf7946f24f219142a5839b03ad16fe08881df0ce216fc13f86190f561ec474a821d00e201bc3d884492bde295405994c5122a2ea21b9c7b90f6e1ec419e820928860dca74ad5510cc6175c15682a52bc60cdc0fb815b070e0bea6f2c38d1449295610e861900e21e8c32e80cf089257bc2c180b3286629522dfc67103be0abcaf78de50222285c0ef86190cc616fc0378ca52b22037412c87ab06b20ab415294872bb63a547678f7f056e4f9e02293e69bcb28dc338811103be56ac15795ef28de1864316807106b2417c15686451bca17a47c44de5843a1e8c6f285830a8e46d45d994969bcb0874323842f01f2572c6f281331b460694a9654979c7219bc7194de59bca25ba338c6711469521e98d838694ab1ee43db87b1067a53a410446718222077cad5862d0f56191ca4386711be22954a548643292e17a4ae68fb5299a13d4227841702c6545aa54c111290e1eac0ef862d2b5619c46f88a550c32525c52e85e90d6e51647e4549783be18b4323949694ab02ec02d8a5b0f9610f452a9267073604bc09c81d90a9a291a338cdf10ce1521e13f811094ab1f2c10a821900b6531c21e815524ce04bc09c8a4714c6293c93c8ccb03a229541c592b88ce3077c088805b0c8e521c3e3862d292e260c2f495cd026619c40b7880f11d9525e10a9396a90f296cab295bea8b316cc32254438f721edc09194c883bf077c51a4a3d8f561e8c1cd87850f02153436a41df9be256eca21953d03fe04440ef8a3d2bde49e4aa8821900e201bc3dc87b70f62516413f82750af2074c93595d3028e0cdcac354598af2415aa21c11103be49e410c87b90f6e082407c95e6a0bb1eac3d1854b288528f651e8111089e579a51ec11103be28f40a680cf22b210bc02d905d28274c145194a3d84321ee451e505d83be033c8ac842f0432044402d87b914b61f2c918814d147b49e460141df83be4dfcaef95bb2bde5544a3781df20ba0444546805b130a28f4106813329c605bc5268807109e1394a4b8a44a0bb0e2caf995c89b1b0a5c05041dfab76577caf7946f2aa204443d88d8d2be60e5ca4395df2b7657bc51b81112b520874038864704fe579c82e80f92b9654845d984e503bd363651b834f1b1a28dcadd95df2bde554408895a9043a1eac32387b12bca57c41ce827f04ea0a84af3905d01f24c6c1c49459297a077e02d813312f6077c4bf531b831e52a26c6d5bb2bbe57bcaa8811100e201bc3d8838b056609fc13a931b1b1a417a98dc11100e201bcadd838b0566577caf786230cc6438413f955128de1b44ad4821d0f721eac3db95e701f2572c10494132b8e005417d931aa8270a5ca095487867e417c13a94872bc557ce3d587a30f021e142a386d4abe30444add95df2bde56a410e807104fe579ca9080f92b9557be10e80cf08920422af2cc3104fe3e2c3348f88abbf577c51a55e384fe578aaefd5df069e57926c6cd8d066d57b619c8279067957ae04d95c6abd350c43c255df8222577caf3cc3104fe529aaefc1112bca01c43d8842f01f20404ae58c3104fe09d4a9084f5297a577c09988591305579652d9565042a297c0888a5b00b61ec43e595bf067e417c21e8577117620240b5814d2bc709d419d55bf8f9610f493355bb822203f407a80fb016602ec03887b1186209fc13a822305560a8c36c93592b7e07dc0c5833b2b7556fe3dc87ab0f6e08241c3906b2b77417ca5395db1f06568e7be83df1f1153a609386d8a86741b4a5084f3084e14ec87c52dd930628841c88a5c9c8f149c5184981a5ba2a42088c1110c3218b43d586470f62578c083935b289e10bc33e95ab2b76087422485792866040c3318645019217542eb958f055a0a94ad1959f1c8e0cfc1ac838703ae1acc978851d05ca2f64a7495db130153a651b85e90f8e53a2addc1112bc6041c33e95ab289e4d6c30c87ab0f6213d411182ad054a56ec1c395510cc656fc2eb84e31232391aaf1c2af02210c8e0a98322abc32ecc7364fe79fce19a47f255df826625baaebd5d70a3d54ae09983129b1b49fca9595c69b17362c33786691b19362e6c5866b1b3557760678426abb7288c1c68984abb31f2452c55d78a3a11cc2ac55d581960162ae9d435072a161aae8c0532b21573e1a79540ab9b10f451955cb8f721edc34955c994c20e4c4c255c78c460a7aae2c133235d570e2d69528ab8316bca9455a7843202ec08155a5853e54ae00a82faa35f1f2c8d754998baa0f22a27c1ef289d51ee065815f00b151be2c795a683530044005824320d60162088c1a90f721e8cad2821d0222487caa492930216160c60180cb2b523294a518c489c8f513414341119c8e06a4ad284492b5255442bc821d0f721eac3db87a30f620884a3780bb016603dc15582a320e6567c0928785242644e408884850a3a507c0fb95bf12320164ad7824320be4c6e7248eab2a420c448cbc3051ec93aae53089850722288a724cf8d1c5a0c247ad4111a8de5694224821d1c8e1ee43db80f7024a484c2bc82ab044202ec83980b309ca41b4269931b232e))) (q (ReplayFast.packedGroup 6 0x206eab1859a887325e421c8a3714720d3c40d48539baa039c6a6481b82660e4c4294439946e083421c95870ca6194408891c11dd626243e082230b361adc099881b2752251c4a2847709ca4a143698961197e0bbc1ce49898222253a4b0c96113113bae1c9894e80bb0d3c370815500b9262603e86d31c9d253648c93ec887328cc32381112b0e19544a68eeb0f92262497c896d12f6030c21c9555069e1adca5f88bb116e25bc47d8889261e103c4bf83bb2643058cad652f9ab0e1954088894d1dd60d3c08895870caa2534775821513121f24a9a49898f920d3caa289889dd708544c38a6325f23bac0d7494d9292470448d894f2a8225326b4c4bf03b124ee25c84f68f2b04cc0a9834905ce05e4aa194df0f2a505442b480b8a8e1e0a3f5c7eb126516fe1c6838f131103be15782ab146e5434077880b2b7a086cac3868d204e24ec05a80bd2642088c51c86b72b0615e42df834f10a516fe3d8812f03aa07dcaf185bf2b5e566c0348d6890a71adc18b8853101a56fe034816eab074c4c51c53218f560a8c97e52b58a7e47f2813c64120b924ee40595bd0436561c32980ef02221ee43db893b0cfa48f40dc91bb2b064544a71493b901656f410d95870ca2195487f866501de028c08887b90f561edc323868d085e24ec1ac905f0556088c15191d125fa28dcadf94e322a206c495a9321071e552c4fa8a1b074a409aadfc80b2b0e194432a90ff127603bcade821b06b2417c155822323a21eac15192fd0ca619940519583237606c495a931326433df47c58f811c5a009409c941ca6270e3c50c4941871e289249dd5bd2b0e03bc405821b0caa04443db8647126e24ecac194e30092011c980931312b924ee088880b2b7a561c10d86550ca61edc32395912ba246ec0279301031225744a78941126624ec4a387c10ac61b8c1c79320ab7b0abc08895870caa03bca7949eb818a030c4f555bb8726206a405c9791be2561c32a950d0426028c03495b910161ffc4ed8a2b018610d407855b9826605baab5d56b147156de157868cab435544a3786d4a02b402c2bc9014ab33151c3c25587946a4e14a8653a5a74a2912ac0c20d123555fe47c94908ce308340998670aae718643225567842e4d12ab2c4391455552e4f3838f139d54be35284b70da954b622c8fb494470e3c51154cd8c86166aa54d443002d46ee3dc87b72ba246ec12b545d82721af424f41ad8cd606b297ac7c928b9456e9eb953881df55943d8828101de32142fd92f50cfe0444a86867b299a37c4a7184f32952121c32a86510cca46648ad82f123a243fca9c955f2b315436088893ea2b71ec43d183392afa456aa63c12b0905531629e877ea92f355c1eb8f9aa5eb0a040779565299a13d28e0c34f12994086805902107ae363a463ca3108ba28ba3f5d4c5140503beab2867f0cf6417c14081110f561e8c46387eb01de41748e082ab0f0947062a3807d17662e3c71980ed19d51fae46395650caa194433d905f02221eac8e0905d126624ac4a0891b0746054c2b180c7041a04cc0b688050fd605d40bd894721fe53528e0c65520be257449989412a962522463d5650caa194433f85fb0cf6199482f82810bc2028c07788c723820a0c110950d247a474487f85210a9236640e592f501da55fc6ab533fab2a138a8e0c6550c8e470427286d3147e298c52384350d7a3ee2463c0ef2aca195433f905f02221e8c323895d1266253c4a083a30dc61f04ab885632922246c47c91a1118e1cb44a352f5ab323e44a97849b2a5903beab286550cfe417c14085e10222531c97a956701de4cfca4b8c80a5eb559433f905f0502044452d92f52acf0a0c0348d4ca98f559432a867f0bf6417c1408111193a531c1518e9b1daa0adc49555658b9a088c300555f886a28aaa98c9852a430b644b6551794c20b644f3550d842619543d88069256a1f04855840d13f625bc4ff9199086a32bc27289fd028614d409a952ca56b01a41098a0713ce4ad452054e3804e01d2a66c5cd0bf6194432a955ea98f1954ade95d12b6d531616c89c8a56b49c406184352569258635b86bb12c152a62a4923ca92f1b8c3e4843f28794a16499894f1286559c48d51c193da568421a8a3ea2d707b42c15071878601625c5c7c900d210fc91981e520e1110e2218a3493bf277c4a24a5594aa25224efc9df05b2293252aca5514b1297e4a6916b14bd295616c89e08b7f1ec4ad9919883bf002c5c541118b7e077c08880bb00e229548e0844d0eba54c28e0c0bb00de195465291c10eba54f4ada51c1817608640378655194a01c407c82232b6a07dc27b86550ca21ee43d58ccb08023b3c15080a122193b3e0eb84b903a1295627a957309e516fe767811103be16fc32a8651267a194c0378ca5089a1d7452a84f323822de4064957d2332489617886d8a3831954328933d0ca601bc652844d0eba295427984b70946489465f4ecf83be16fc94284e502224cf4038844d0eba08740378655194a194476786410aae54c43dc87b701ea43fca4b84d72381525e3d587b12a1950ce7dc8e3306223e0a942ca37250a0d244fc528583be16fc08887ab089a4cf4279928509720d6415682a5290e56e2767c44d250916fe08881df0b7e01bc32a8ca50ca2194c11184f514ab1ec4ac0955e8ebb17ec31f868c8ce30b9c3ae45bf8222) (q (ReplayFast.packedGroup 6 0x4b92b1ec3fb085958ee39b96398f9a1dfab1bc4e100aa0f3ab1ac47b0a3d58ce0668b78a3b7193406191da934b26944d953a5a74a250ab18c3c9293258be2ec87bca92f3fe43004fa5a92e3e924d2c9a505b2248aa69c78f05a21984a4c50338912125481950b3802e46b402582d09fdb3c848d4949c9fa30e3c50e48eb8f8e42ca33bc64b0f8e17a433b88e511d622a4a694d619fa23fb41f18d60ac13582473554d390d2534ab16c5e90e0d3c867909018ac57165caca55bdab7a3c9c7a9849b1c3958a624b8f2480ef013403b4bc9978a2f245ee56279e4e3d242488e1cac4b00dc1d956238c4a1002b10c6c92c3f15343c3561d8f561e7c34550fb8f8e10f487d561ba08a3c52b0cc7ab0f3e1a3ab0bc5f90be64412b0ac5f50bf644124e9c9d30111584e2ff96118fa61a42b07c5d10c094ee62e693b8ac1b50049ab8558ac1706840d28e10ac13394c1ea8e5eac0f25ec50d8391148158164b289b7072226aab01c7cb0f8a298252cca59136158067a78f3107aa3c9a7cecf9d25f23e5c1e98fa0a4df048c93753798c464de268fc7d11a3d504e3e49412ab03084cac055d98f8e5762a6ac73729a956ae33d95aaaa3b1bdca8e52198c9e4862657c6ef195d547e39d951ea9f71cdca7d54bd8dee52f254ac5dd15294d0e310934288f3057423c51db8882476aaffcdd91ba20f546e755fd9e163bfc1ea8f00a14f013485348bf917e535aafdc025283952b62eb94acabf3105c65255f78baa166aa98d53106a30d4451b55f5843a160aa92c2152a4957ce07e868cabe3003c0098078abcf188420055e5809a3292aefc5cd0cc5575e2738b7caa4700a4a9155cd87a60f7c7ed55c98b6a4d62adfc04b2a19460e3d587b109c607dc28d4511813a14440ca4de78926379a790d033092239f26f7cf211bde460aaded5bd1c46125470955bd8932125c79655b58cfe041aad8c67d020d041610e8449020956be0668102ab5b175c12855878c460aca9bcc5d726f155b66928f0b04ca3a12ab2c5cd0b621812769c6130c2a3b4aab1c5d5082e198a8e2c2152389555666b83e31b9d553678595479dfe0f8c692554580da05c266eccdd07aa338a814c3e307ae40a29c3c08d270d365624a84891b29550e70f83091df1447e022911eaa6b007ca0e5531869e270271ace2f1c7a123c71a550d8bae094aa7fd4ff093612447df54ff9f36124c7c954f3a9e633bc67a848f19f953cea79849b09223652a79cd79092635c2a6fc4e309e13c8679091829e5f385c70e8e13120a386a790c49309363c92695cd2b1e463c846944d2b9e5e3c841e98d2a9e5f3cbc6964f2187b60f8479052278422489a52cca5905ae2782a63d3ed09e9509ea1394bf9a5a3d0c1f18f22a84f509c1ef83e51a51509e69983e11e514c7eaa492930216300caca4fb59f6a34cc69583d51a513ed698f83dd07c63c82772cf911a9a0f8c7da4d1f8a8e160a546c5ef0bda2a3251eca3d1a3634841ef8d1e947b3b941f28a3ca84350846b28d5907be357aa10d42107ca0f8c7e75421a84e3f52a0ac41d22014f9e35794c6a4c71854042926301513cbe1eb8f2ea68b3bfc78083d71a4932069a28c811e520f4c79953459e463cbc1ea8f42917f1f2c45f5321ab9a28d2989c52714dd27ee1a489faa61f53fc27a52f99f3a0f7c1ec8f8ea5e70854ad852858f721edc88cc12508fd43eea6b85e9117d42ce2f486769ce339c42478e5696bb05ec2938b5ca04f138c27a4defa166386a640c3d907be3c825a9c3d71bdd28f61f08ee68ceb1f2c33a4a25834205b24c4c4f708de13d24b0c291030e0e541c34949889e481a4a3c1210d61219e88c8867247d25160c695d69267172c9f3447188e2156244fc5b31645217625a84c690370e6c87d48079aae039c6ee41818f9206023c5c7c928422d4a3acc6210826100235ad517072654c2250c7b90f6e188c14f95eb012e082223bcd8103c60daa21cc5410efd0c5e35a852f259503bea8683172b0e03bc8138655146e28e43e082130c8e28ac062834f0d6e01a421a94f9145e139451681390e1256fcaa68805100e27e4444889f081e0eec1ea93ed08b61282088c47709e503be519950d2b0e03bc320862d0caa559451b811114720d3c1099345117223cc45d88fb0f924c4c3ac4111862e1eac1ca82a525f903be3d183172b0e195407781110f561ec421c839b04463ae43c282b3147a153411086a525e657acae38015028e07440f795af0672417c3c58a37146628acab689f88f17470464e895d12922174499443994665434ac386552aca28dc1a7950d146e084c9a288bb11f6561c32a811114721adc4b0431792f210e4a86878b146e561c3208133069e084c3d587a32b7e201c4069107109e23fc40d838b062e148429e81ab02f628c240dc6410f561e8c75c87850d661c142f089468f171e2c1a789792b0e54343c589450446206c1c586550c8e04ccaa38a2113d628ec640856329f256fc0728a4b100a0534444840f077656d240dd5870872194c32887ab1035258638285e129e51e2ea8695870caa1ec452d898713da25143c5833f20be3214652932109e91e2e099855d042628940349331071a03940bc816f0f1605340a98805140a217c956836b05ca56ba18bc77f0d660c5a4a3c5790d19206e40d8eb8928b561c21c87ab072e3ae411186530ca2) (ReplayFast.packedGroup 6 0x2c4c6108bcb01d624da24ec5ad0d66156c24e845b09c65a643d4869f0de632c4850949691370f841ed8c58901b050c21784df21a6299a367c14303e210bc2c186fb09be033c10284870066157c2ad842309b259643de93a10ec21b3c2d686892d3d1796406968118e1137e0a181f1090e00cc21784df09d2160c29e86d289bf226c2178143138a137c21283f90de608142ad80332cb2121c0198b730bca166a26fc7a909be107a4e2c0cf040a07fc2ad842f0f7a27141e08033085e5a4c2d985ad0d1232524e2c4e30a1e10924d0c8d7218d226e0a181ff00661ec432e86590846138c35189a10e3a226a4d0c7b1028607fc21184e300661a8c32a86590cba570c44dc89b08d1050e0a19690901b0f7c1f28acc883b121c27b41438066121c0a18b7309d210bc4d0880d0a7a160c0f6814509a61074215480d89d220324d0c4e9085e45ac406c48707df1b4c0194143885e0fc4019855f07de050c41784270cb21954269901d09d2226c4068a82913716e42cd480d806613a4ae1855f101a17a4540480d80661acc3cc81e103ce1e44638870119560f8447f8491101a05aa0a1c3ef085e121c0198b730286134c2158ba90bcb16b423441438066121c5b981428bc716b436743f18cba0f04215414387e210bc20e842b0782050a20ec0330caa1074ae1846999160f7c1ec8c58828711a424383ef07e200cc2ad842f0856178c1d485e526e631c465583e102851796217842b09b2156c1d487bd0c4a0f0c23483df07ca319c566889b2d0e5a0a2f1c42f08560f0c23483f10bc60f7c1f28c67159a179444dc57b043a31ac03a848d00522d1a2f2c42f085613642ad83df154a1ef431285e109b60fbc24380330abe160c9d087610d1231dc3a2866726022a6c4d08a152aea2a722f1c42f085613641f780330ab6178c5528c710bca1ef22f1c42f08561364234848707de0fc4019855b07c2178c3de85e51956050e572849109122d5c65b80290af65a0c84881b50285179631285ad0b35178e0f98aa90b0616b430093a1214111a624384f707e3157c2ae968887df00cc2af855b0aba1a941f783f10e4213a438e90bf14260d045508c2f2cb20f6420e8c2087e30fc41fbc55f15050fc63c881e703c21e6401986b302720d3c9d343ef885e10a44178655090e00cc2c993b908d21a542af855d07ee2a5c2748a9b07be17942f183f111360fbc62f489b8b260ec21f7c61324a60fba1f8c0330b264ee423483e507be0fc4575446980661a8c352869511350fc6019859327720fdc2af8a9b0d461a9434a83df0bde11a44e28bf901de0fc21fbc0330d461a9434a889b0cce0f7c33783e515d611a45fc83f187ee0fc2234c59326ed0fc62af856118be319c587811908d242141f843f78abe158458f947518be319c5d1811908d242141fb4aeb98ee46745754b1f85522f8a44dc55f0ac2326c6038cab023211a444d888107de0fdc1f88cc3175a0aa458f4cb18b6632c2b50c18d002d107e0fc841f0a3d10361a4840cad3f255c2208a8094cf5a7c2b1855f0882299c0678956ad3f157c540569da6b2041ab4dc55f14fd5a6621284270f6207fc27152ab884a109c3d592aaa56f145c28c87ab256d485e0c99216a2d71f448b554d58abe29e62b08a78a2d714f48b594d4ad2f1aec35e8a90ad2b147cb49c73b0e7e166a019d68f2d2213942748a2d00661aec51b56918aba28cab47c561145d322e64583d318e15a36067842aad1715842ae8a7aad1313a453f5687813a101a854c34f0f3207840f3879121515a163d8841d09c55a0e26d841f04115a061f08ae4acff033c8ac4b59801a2d62843c5cf210d59ee35b8a8aa10f1bbc2cd501d8abe157453f4cc981ae005a658c61d0b3532463e8878287ef158c2af808d0c2e0fda63ec6ef2819263e015898e96c74f5c0a143f18ac6157c1f84b27805601d2578c1cb2369226604a8016912b023c04a882e87df158c2af861307dd0fc604383f0806700cc63e83e107be0f4c5788cc919220134231c283088b00ac03c4033a03a2d8c0168af107ca0f6c6648c910b5e17441da800b00660f3c59384d301d232c42228463090e4772222c5af0ac6157444c8895088a199430084e723b900b6016908688c7157c2b0811508c5407680e8c7d2cf65892b3ec121002d59ee80e84bd18f944463eb9110942312f4508501dacf62bc41ef83d319923244141901cacf70f941f08cc9144e31f2145c363056e0a2a1fac61307e959e68fc858f240959de36086c7175159d61d486ed0f79485631d9214a907084c0339482ace7195cb095409813e5022b38c44b019a427cb37c0572cdd40fe2fc85f30b353b9e37587289dc740fc12b4d1b9dc63b9c1ee8d1aacdf17741e6566d8b2a1644303566ba4aa0bdab34c01101a2095484f56678d561a9c3de56658dde1ef435584e2acc729dc35b8a74acc316d41da565f81a2423ab2ec8e30ba2565402b909eacb7174c12a51df8e4e477ab2cc6a10d3e1ef2b2bc71f2a2959562dd86d6aca743e43a08629070d594609e813f235958ce3e990dca3ab1f1429786bd0e5e47542b742c1818e0b0294ed1f70fae113494e9632ac9f23ac3cb8706ac9b16ac300564b8c821a32b24c6e90dce166ab23c6572c8b19049a054cd8c7a5332b21c2a5254d42c6a0190b107e5590622386552c7f1f5c34852e58426))))) (q (q (q (ReplayFast.packedGroup 6 0x326e06682d09917033c32a844b105d321e37b94ec98f74ec44bb4c77853231d63a0838898370a5448544ab8956306a638c411197520de41b884505c10b7e12f866917c620dc42282de98df0ad48904c6d8c4a14242034c6b882259ba633c5f92c913196a0491e10805317e04c8415080531762cb85930c013166284962298af095441f804f211d30ee27c9408985f4fac20883b5001600349af83cc984316bca384c1b8d46140c2414c07847a0b425fcc6e12c591fb63f69128929b253485f4bf78b22166436b494f936e0b6c4a74be3856e44824bac5bf12e92f2e24a928a978b0b9c7ad4bad8ad2496a5d1c5970b26181a37cc4d50df12e86243807d2b792d5e2c98644968f058c37b90bf067a08f41af4473831a11cc28c4b458432075258fc0292cf92c4e1d1815310392c3e2c785970dad11de1c78476961b53fc71a4aeb8b2a166417d953295cb5a5cb314ae1a7ce4fb2565c35f06752aa630e8406954b0d044fc49d78bfe1a321eccfd51f9e0f647e641598866192c0ac49cb8bee17f42cd49c7a99e08224d1c7a909c525ae4d689db05ae28d2459c5a70b4616a481b48298752056ca6487e98dda0ce23eed27303a10a2e8cc868a845f1f7411b422b851e0e9c1d483ab178a08ac5d08aa90fd22c344f98bf7051608bc565825d055630ec1b189c713460c6c1408c1a85171fa44f98bf7178a08ac554828b18ea0e9c3dc87a707520eac637868b0cd2275c17389ca845f08bc3f489f317ee2c345e2822b15522e841d383ab05560a0c61d8363134508be5e2828f04be08ba3f4cbc5051e25ac1158ba1051631d45e28aa9224220dc414828f2832315c3f48c5d04562e841458c75178a2aa489088d111ae18543dc937b18de22cc5528411285d22ce1158ba1051631d45e28aa9224220ec3fa93b501462b2c9df93f68fd308ac5d0828b18ea2f14554912111a2235c41d87e90fea028c30a83f326f6102c637942f15964efca02422b978a0a8c586822b01ce2b2c1508c3b11662fdc5708aea845708ac1508c3a84570a8c58688b317ee2bac9da822b01522b849df422b95ca08ac5e287f1108a0b72575c30516892b965e2828f12d7097412f8acb045f30c4637422b851e0ea4117822b13f108be1518b0d276a2f1411782d901ce2b2c1508c3b11662fdc4b588dd0fea2b345708b44959b00840cf80ac92d70a2c63a82a307560e9c9c68c5d0c260a8461d88b317ee2f140f981fb224a4dec3198c7b18de1d1c566828303a25812117c3ab074e4e3462e828b18ea0a8c5868613054230ec4598bf7045e4efc4b5940318f61fdc46f9124845f0a8461d822f15c32b341838c7a959b473c13f82ff183508be61d83ab074e4e3462e82a3161a4ed414781f303f60ea45a281d10042044c0cf94030fde1f6c117896e92d70eac1d3938d18ba0a2c63a82a3161a4ed41478acb277e00f4a0187ef21061f6c1fa8119022613e463284b316890a2e5668bc5054a0abc5d08aa905162fdc459d3cd279231ec1888b4485172c341c5828f074e07cc0fd83a907560d8c14589c7106e0c6c4148c1b1166308c5a281d1033e25aa459c28f04fe0a0456588b318dd2b4e00a800d02812b361568c3a95530a3c15b8ba0954b174414185b10c0a181c3e9868e911f1c748f94347abe6538a193d09121790776327888e81571f242f78347045602aca1e88f903ba0c9a550d4cd0f012a6eb058da1034636f2543c98d14ee14cc5384a81a6a631b454d808915022a1c5704a9d810a1f6a54dd35318da30c45408ae095330d043f54a978ad215ac1fb4a8787aa51dc6434a83832e0502540c5690ad60f8c1eb808907ee321a53dc69708cd29e62c488d1051925a6099896888ef0d0c17386e30e5e55fc42a885f08ed299e54a80d92cdd284e0c4821b0a7e075247ec52911f9243601792888c1714ac305890d11f9229e45888a6938b04e410a816c91371b2c361859a91330eac32f87bc893b086405d81d68843466434843f78ba20f22019c0330ac628aa1f7c53d028906460c896a08287009c44c40338aba0fdc3c881e703c21e6401981430f3e0fbc38c856114f613dc3598ccb08410fde24e80330ab6050a1f7d01d07de1394a6a43ef828640743e883f70df60fba1fbc3f7028600cc2af855d0e322a621fbc1430faa0fda2f2c34f2ae1156e3ea87d10da51276272968e8843264c544834f29ed0fc6212841f105d050e2ae889b028600cc1f884b714e10fc62ae83f111365a6a1f8ca13085e0fc495b84d325550fc6509889b07e207e421089c50f52135428d43f187f2284c44d8143006610bc1f8855b0f561a84019855d085e166c2dc85ad093a29c454386cb0bca2a2402d85e92151156e44d81430aba29c4509855b085e11ac28d81f703f65a143de84d908552856b49859b07f21472509d68b11375a3c27281431459224624384f2901b1a843518cc489bf1564999446983261d0c1c241438ac211a42ae814314f511a626f81430066121c5b9842f0ab613cc386871d08d217945be858f0b2e197436b87370a7a1ef40f985828d9f17445be44df8abe29e40a1c55f09be050c80e84e91505050e26f8143203912762d985ad0d11050e243803316e61b3c217814303e2160c29086fb01ae033c10281ff00661acc3cc8791101a178438088ff1122226c24e83d315a63ffca718ca7297a) (q (ReplayFast.packedGroup 6 0x5cee103856503ea15ac085904115b55ce62d18025075d2f4e8208bd2abf731fc66795fb19415cde2b2856b0bfe115ab9ac71d22e95cce393835ea85750946214a578aca28cc52b85671c8f391c4bc4a578ace149429087ad0f4a07d40fe942b0f06295c0ea542ba85614843d687a52e6628dc36482ad0efd5cce2b38a310a4628b2292ca390a4a28c2537ca6f0a5e148c5424a6f94ee1494537573182aa51524c8c279193514b62938a8b14fe14b44c945278a4e26642928990981b30341848cce8a4f149c2998a84a6275cc42989312ae632644291898cae5f00f401f85bc98d331a4a298bfaae5b1ba437387b1242a4d02b95c4830d461ccc3c15729874e15943e887392831433e1d983b10016433a078c21301e14ade28492b68a6b1af429a875aae4f1d748cc84210d1e17d490a528d8f9e4a32b92c53d2be95c8e3e29232ae43455496357058b625c12b8fc11509221192b8ec3cf189141f61f9907d21915c6e3f78972ae33321c1ac5717990e0f42b8ad3c720fa2ddab89c203040e016223dc73b08f63312b88c5ad0dad327e02a8c9eae1f064c3a1933323020e12b86d27303a55c2e81d84070c4a1e12b84c22922de174c4e94317842e0c5ab83c0bd016a41b2214ca95085259bab82c281223920de41b912088cf04542334af58ba6174457a57038bf2447cb498194ae031cdc3c0498792de260cab08986adff14d454549e19476278450081dd14955bf64b6896f12f607744bf56fbadee1a2ab7cc94d2cde52f2b7bc7b10f461ca2644c2731912089ab7ac59b11ee1802078c0c502aa01a4b6d80f0ade717fc4d2511b842601a488d88eaade30e6c0ec562f8ba616b438b90af2cb2189c2cd54198baa58ba846c5cb008a0adc1df908d28314ce62f49338addf0e3c967565fa12e3194af3965eaddb1aac2828484add71d4431956c78e421b42b48c145073959e63d58690a82307ecb48512d8f925042108c21122594ee603796c6a4930e5c9244bf98f8e2fe221cc737087149de2d693b8980f11b493b4bcb8cae301a2d4c5a9179558d613a9678831b0634b1a548f8746523a8d1c21123451e561c68794a9d70844a754709869e1c22a08c34928214be62f092f8ab671bc4ad9553b872654ea93bc59724ed06be10681ae822f1a8c08b49158de224528ddc5d723755ba61a49270a22747848894859869e2162b73cf1709123c42b72c0cf105d5b8e64384f4969f2d3c44356e1804625cab6fcc8709e51b96275835e899f1b942674091819e0ea40b186f72bda300ca748091021146461cd9190adbb086c2a481d2adb70ef444488a5081e1e5ca2856d98cc2567a8b9c5d304fa45caa89c4d30f1d2c06a898b012669130638687190f790ee626083b8adaf19f434296589f77125c2488fbaadab1ba42ef56d383e207e405e81d2ada31f4c3938690a23f1cf43a0903ea093172c88f4a9b953641224d2c6552c21228e45189a4ad9f147c28c87370ab15b360b186f729555b2e2d58644ad935b246ac83dd1fa95b261eb83d51ac95b1e11f95d4ad8b1b0c36592faad87086476756c1854a0b32b5fc7d3237155663279558ad7b35241ea8d52ad770f5c1f18fa0ad731a0c7da56b79aea364c2448d96a25b14c489656b58fa617fc39456b38dda578ab58cee709dd5abe3d587829dd30f8c77456a58dda0cea2b9c7c50ae523f639c83971d71229e3d48782899f133c45388fc9aff1f1cb5244cf88ba133a6b9cd731afe0f546cb4b5d82662d72a2ac21528a95ab632a868aad5732dc34556a9843202ecad756a787aa384a74ace951c614b4e32792d281e31fe407856a58bd21032b51c7d7089a1a3ab50c7cd0d92467c39c82a50f015a7e22784592d37033c2165699877a4862b4bd2170aa95a460fe87bcad1f1bb419b568b830e0e024d0c86b11a22682b44c27704a95a1639496838f521e02b40c29f056559f627793fb09c52d3610980671699207e0a983a3103e4b8ab31c7b105991c0e10a8702ac7f1f1c2f59482ac5b07dc0f781d4ac173f041f18d50ab870f747fe503d81b240f2abfd4651232049c0a2547d8f9a1a34a3e868aaae3163c2cb85f30515543e355847ca9ff419496254f794ce423aa76c7190fb153569628ca505a1533e3de850f285d53263b887650f79187e2d9861ea93f14340ca54638822502aa1ec9db05aa24faa17d667090546de1ca91b6a80b4ed419d53f788961a329dac5d90dee2df2055c6e3015536360c78d8ca7631134b1f53af819e112c08453a78a6608448eb53a189d2508a9cfc7cd0e521b242775377a60e1012951c9bb13864a8c4b3535f809a111295bc50f09914aae32a95e4a517186430d87bca4b7565ca8751f38b1e4eba8b5c5b30d461b5a30fd1550b36187c8475129a8c625fa86ac79f0d61434e30c861f23f54216962959f210938d649f8e35135942a62c8939ea10b425c1664a038682280a822c6a30905407636086c70b35401e803866f293d401e803866b202d3ffe10e8108939b0d044e64fe7a58a425a639d0451fcd03ae7c880eb1b9d306e3bd9654851b0adc30a8c73000a0a324f1c27f26a127763e984209287277416a8942928b25142aa494b8b32306a451c8a31296278a71ac2db1469252e16a894a9987033c064840496b302d45ac4cb78cae03ba658c7a10f621a42655c77728b1329e0aa90d52669) (ReplayFast.packedGroup 6 0x1fbc5664315854651a414480a72e7e2d44594823115e609fc89d942d230a333cafd866917d108c60cf8021010e32cc08a972f273a2fa2117c009014e30c414085b12276089c005974716da029c52b8a810d4a08ba0a4c009014e5cfc52b8a81188a2d0c62a81150d4a0524117c71f096e4dca0a4c14905462c2ca348c43010e029cb9f8b43001231544f18ac9003a011422f8315109a21543db82070f4a15a40fa808913a61d24b978265045e1f9c15a882d25d64b04152868b1786040c4ef4149801231542dd86a5014e295c54087ad03fa0e1c046d46505ee003c11383532a5d00260a484af0622208458582a3173e159c2b480a72e7e08c488b8149095e0c444108b0b188a045434b80890b421d2430b882311de2b2400e972f001202344cd8c4291df029c0a484af0622022413f913b23f230f42c783d528f23102410c5670ad2029cb9f8231222e05242578311188a124c08a8697011216843a4802111de2e7c0428617104a208443687e72e5e2b2413f913b285a30f48a18c508c2f159c2b586150c2e50ac62848ef8ace15a4053973f0462445c0a484af00420c4462281150d2e02242d0874928d2310c04388ef187a44ec57e82a504fe1f8c6288ac9007a4fba477c5670ad2029cb9f8231222e0524257831128d2310c62280890b422b8c43788db11de2b2413f942d18a243243348bc291df05241f18088846301145fa8311167105262d880a70502089c0059747186244ec0a483112e7a30f20a4c5b1014e0a04113800b2e8e30c4b9f913b1691029e022845f0f6e1eb410382030f4a15a40fa81fd0f66159c5f791171852029c61c8697029230641888b3f095e30c4ba78ac506762dc41688bbf259a0e1ca3482a50546309461a87811612040c2d286130ea6039c8658939046224c20a4c2a108be23bc6188ac5008a2fbc0a48b3f003a159c2b49117185204542d882ab16121edc1038b9b055a30d45df908f02ee2dc413b85d32eaa089a0bbc085007a05da477c45f0ace15a40228bef222e30a40538c39011212bc155849316120a845cd88ef055a30d2477c45f014e30e43a485670ad201145f7911718521a5c52b8a810a0221b48a1885d183912c625b86d6814f117c0228bef0d4a1ecc101975113a608a419d905b05ee1d2c59f80890f6e1eb43d281f503fa30641c382a5054630d458491b7177e1a2c0cf866913290116022830508be0c1c05384b1095e2cfc52b8a81098a5cd2053cb6511de029a258ca57150212bc38f84b722e9011622f84b10612011460c8afb18a90116258804508be0c2461c874b94ae2a043bd946a808b12c43a580890e920c2408987b7040e24dc13f89e3054244ec8fc82ab211e2edc63f858f16522fa4b1a8085004a51e45c88c93056e097c022822e926f12c452b8a81226a24da56dc139274924de3a5808906120b94579893704b209cc5c88be905562ca407382a1055a2edc6068ab3856e19a441b49378e960224184913b125f0f8c63f474b861230c42d882812276089c005974716da295c89a8a808963117c3a584b1167e247e25787b7040e07d4618828105422acc1558b2d211e2cc457b8b3502060adc12e80e7123d05de0bb8be2925b002c95e48efae0a30e23ddca57150215942b388ee8e97117c60c8b432e0a12ba256c035098a4a2222fc33f08be1d2c10187b30f760ce425647bb88be1d2c2d887bb0f6e1eb410387a5125a5c2413b82270016003c129920928c924b622f874b04060cfc3d9833b095b1c7482f445f8e9616c4618833f040e080c0fa87b3163608a419d8b4b223a117c181830d095a0aac0818149160a2eec4968ac08293295c0a48a80925b0cfc2b287b30ad6039c49b96b52e6e2a5c513904115b6320a256c33f006a1ecc101833b18621eb40fe892d17e9117e19f874b1696295c54084ad006a1ecc1018b1b04520cec61887ad03fa32cc22f8c5505fe3054496c11f259a0e1c14b8017152e5c4a22fcaf3007a2fa411482070f6e0b442b481f50ace0aac15082ad02062ca45db8ccf0036039c0428be3056e20ec497892d08be1f9a5b6caf318fe0f5c6494b4b8e9630c419f8a57150215942b48a9709de12d4ba5874b18620c3c5a4cb4915660f5c5a54b1b8e96295c5408b1b061e0c0c1868b2d2e9e2db40a48b74965b16c43db8207165a2d0c13b85d30542089c84797558016094a58dc74b0b621edc1038b912e9e09dc2e98b65044e0c2c0058c551636094a3a5c7b7040e0224257830f06161d2c4e987e30b7a3154150908f07ba58d4579474b8e961ecc19f87a50e52080c114922e8e9712bc180830b0b7608a419f8a57150215942b384b72eaa5d5c3a58bf4aeaf295c54084b70b761ecc101833b0f6e1eb40fe86a52caa0be417b877b001e0e1c1138299203a0a1ca3b96d4aeab295c54095150daa1a945fa575194ae5d445405753897242f2258ca57150207342585751896e5cd2ba5cc392e962d924ead083112e2752ba7c5b104ee4472ba6c06700015d2e0b38af2ae935d24012801f15655d265a4801d159d5d1e2b4856b2e8d5a262e99688ae8f17441e84bd38aca15ac22b8bd2ae8b0d04500574380520502ba0c5d30c095cfeb8280a6ae7b2b241eb8c4095b75cf463183d715b55cf61e983db159d29ee2b285690e4e13d21fac3f5000e29ea4d0cbe919422edc33482b71341))) (q (ReplayFast.packedGroup 6 0x23bc2cd4bd58aaa1564b49950297a75b3c2a84bcf84520a3c0e7906b0e912f363e68780978f004c8594bc589ce1e3a5e1c1f903e207525dfc7a90f3e1ca25ddc1c50372073a30bc61721d2153a5dbc6fb06bd2e9e026966f29a92e960b281ce973f3f6c1f18d5a85e70bcc2cd4b9b9fb2357c1eb8fce972359241ab4b7b8ed61e225bac4db07952dc60078b1496db136ca114b67827247125b2d2bb070d2d4606490469697453c9c94b49a8ca0bdc0ad8b2c96871f34882877e967f2ce419d410983e608140844b398f421ec43474b358c264122598c595053d2cb6b52833b0b9e1802089c11316352ca627384e30f421ea43d887b50d1e1eca1fac5cb07e92c6e9c98a9d0fdd2c562de82f89623004c00885f32e052c2e2899410918b5a4c28e437f86fe0a7a440c6130b4a1a5c86690c88fcb0e9c88f81f48b1b246433c911687eb169430984fb0d2e23142c688810fca0fd2584c1f50efe2c161d3839c95fb3d840898e3695f7063c86f4af799025794a134af395da1a348e68af9020d2bb6a3a85b52d392b8e98f8d2a95bb112c8504ad98fa617fc8dc4ad581a6032422b4acf8ba25282564c34117890a7614e818f24852b162d5960e95830dc448c4abb83ea0024afc4aaf8d0a54f2553c053009e073a54bc6972e3d2a3ea5694f715292a06262936c94f700a41014a5794ae29ec73a84951ca929ee244848b1cb9295e7388e7893a72a5483a8353217d271e04d81ce9343101420186250a35266e0e79273040525a67aa8f2b07c60f5469a95e51e6924e66e38dbf07c60f5466a95e51b8100260048c9e926f0024b17493180125062497c0092de9247e00496d68983002426048f7801259aa478c00924b523be004928a91330024a674883801250ba42ec0092991213600489c69053002494c48238012426a410c00911310c9e00483268fc7002441447bd801244623ddc0092cc91ede0048c088f670024a4b47ad8012565a3d2c0092ccd1e2600496588e970024b18474980123b8a34ec0092ce91a4e004910e8d130024630466780123fe230bc00921b516f600492548ad70024935456980124c022b3c00921e1049600481248acb002494a44c38012495a257c00922a1118600488f688bf00248b743b980121e221abc00922450c5600490ae8463002485b422f801243b2104c0092139081e00490928407002434941fd801242420fac0090f79073e004820882fb0024b339440829300240d88692800f002464f83cc8007001c00180a881bf199c86340a78b2e164c302408d8b26180a044c6970a0101162cb86d4807f0d4c27a400980120ab40be808d008a0eeca3b803e808b002452b8a81008a073c053973f0f6e081c10181f50f66037c2c9808904fe0a848db908f06aa58d419e95f105f5022606f85b1011a002452b8a81008a073c3db82070f4a15940fa856b0d16040c22a81f5040e040c04485650ad64104b9d83e318c5037e0048a57150201140e780a72e7e1edc10382030f4a07d43d98a930206037c3938281236e089c1ab800f151e1a3c8c686030b2e562a06fc7a50012029c3db868b1526295c5408045039e037c0448a571502081c2b281f50ad6040c9e190410462320a046ca5710ba2a02022ca57150215942b3808d008a121c2a8408d8f760022022c1fd014e00241c5973f123e1edc10387a50542423c022827f186251dcb1a80890d16323c5e68b7b0cd2097c4b440458f6e081c00482a1211e0aac0fe8a5715021e940fa8103011a1a2c01f84b508c24e945e6403f811a02243d287b70d1600fc57683e318f100fe053973f2e9216f400482a105560e2c48f8045007e2b3c5e38c6916222e9408a8176807f16f40fa820700120aac0818bd30b3e1d2400482a1055600fc02283e315e605245578abb0d2e51fa046c00905420aac053973f152e023456a8c8f179a2c545d38c5b2e92021407392a5228507f605381fd14f602220fec009055a07f410381f500120aac084822f0f6e1e942f0868904630f74b9d422f991a029a0fec0090f76178426141498ad2159c560911715b9023652b8a81096a15942b4872709d900fe3a58009808a295c5408009007e1a74a298c14807f0024053804514ae2a0401f8c1513c616ec560808d01120f8c4418bfa811b029c02282812276089c5fd800b2e8e0f5c5fe403f8012029cb9f87ad03fa05241178387011a30c414085b12276089cba4800b001e00c4ba3946519262d946598b29176e2bcc63f803f022a067c54e87ef2dc102363d681fd045e0e1c0a4800914ae2a042b3856b011212bc18a80a30042067c22f808d00720acca1283b9194208c4579408d895e00840cf808d08bf029cb9f827f13c644eca168bb718fe46144cf8cce862b02243d681fd045e0e1c00480a70ad60c5413f89e3005647e4a168b29191216742c88ccf0fc643fc4d043158f5a07f411783870012295c540808d00720c545b383b905650c5652b8a8111e22ca2046c089011a24bc579408d814e295c54086a50b760232117c1490012029cb9f81f503fa0a8c0e8822f011212bc18a89e308be2abc55383e31621117e10380a703ea278c1518103095e0224a348a571502117c56e8ad9010e2b343fb88750c2e168c571461791062b3a22fc089095e51a4b97861708be2f3a30bc4af033e039c48d445f810e00845ea81150fb6) (q (ReplayFast.packedGroup 6 0x4944415763950e14bc2988998868b26b41a289f8aec358540fa575f847a46aaaf4c7cf2bd15d763e78c39266e55c45fa846120395d6eb3785d1297a0f22499c2b71265582eb058f94aeb31a94b2a5757820203e40e75755aba2138c35196549fb33f640fa57518fa655c2af4d5e929915d2e61c961d266e55c42309596ae930c4479657478d4604b2b9fc6572b595cf61ba82f6ae772a9c12954c79232531a05bc0b1016e005ab9bd7350d194a2e1d4854d03764a2c277529583124a52b9ac2af020d5cbeade8def0a0a153a93ac16124e95c7eb0b8822ae273bfc1e98f00ae130eec90c57038f124dcab7dc0c72779185e30b915eadeb1eac3c2529583f650440c39294a77b05540b896db1009431e9de90c6a73b1ea49ce56e1952a5012276c6f709d9322e1fc8c8a84a308a4128845f851e117ab64ccbb2d915b5e6438a9527d95b3649890f0ad932a5499483c8ad63226c5b956a783ae07640149272ad3b064428c567983ee02848355675802a02745d2566ba6161462b33c38703162c541c15665875241ac00b81cf024e0cf2650cca1039d55662aa84eb0aad29460c896869483565400381b70205279e5208a0714a255644f35659878241a2b18c7d3196227742d98728a62758c47a74ba5895e2e9253fd31314fe29c42958992ac6334c41ee8f308de71bcc2ef562f8a3a147c2518480abf7195cadf54a9a952005c0928cbe935327044d4930d137d5736b2487e4ab770e9c0e75597a03a1e02ac5c02f0d253b967728d539aa60f941f08f969aa7351c1ef8d52aac35b3427a555789761b4aaaac0950a16100aa97d47b002d54961d4859b1a3a16f4a994ee18b720ed25bac00916ea073a621c35f1885359e7eb8d6707c63fd268ccd191dbe0f8c7705503ae02156278dcf1b1a4e0f8c7884e879e36349c1328e86a9ef42fc82f54dd84562af41f18bdca9ab132451654cf80b249caa64c7cf0f0137066e38dbf07aa370270ace1f2d4e3852544ca892a022a42a4bc035286a04f4a3fd32f26294cd651b9335145d51e613e95f2a8ef5c6427a541981f650628f5c5bd207d405668e83389ff71c9c3f44e51a02a47ac72943dba9e60f84a7983db200639442498ffaa8d744c498584e2a5cf4b9c84f54699a3a0cf2a29c5ff06b1510600787b69dc71e2477149cd869e2732a17c62b0b3511c62388554a85712a435847078f8e1c1aa0cc0f503fa1b62a06c17d09914fbe2d687630f6539e61c4873d1cf138c62d687890da1292e1b890e5134218aa51dc9831476292c09983bd1c61318e6318d54a7b72e141ab53c3874e07d47edc22f1fb54e763159086a6031cf41c452998f524a62975cf991aaa0f5c7d152c189ea52f482f52bda46228ca8ecce331f623ee47c890b923b22a5a95dd27903a546ce8d987290dda095a952c125090949d60589274a53318ac68e4b6da6362db40e7812316292db61d3931b039e0e243d487410e7a166c5b685de9b0b1d0c6c2529591de1d12945c163039d49ae7ce8d5b184e30b41ef822aa4b71f3c34552578b66247c36b52558316073c0918388a4871e2497651c589ce0f3a650c0111941461628c8744a2eb04ccadd516fa17e1e3a8a8ca33229f28e4381c703146d436e86d8b14a2471f4cb7d511f83e6081408151198f3e59e2887c789227143fe23784e2a1e300241e750eda16e1eb40ca50df8432074a86dc333065a0a1a866c7a906ea0cf2839c45f0e91129625284c69b0700d483984b917a51da63b48d82a16f03fc07b81cea15f537423e509d9a3a07d266ec7a906ea0ce266dc04f04a92f1e0088bc696a7336c66e83e316a5426e274909380120f2a848c5590aaa128c90b5049a0ca5352813c7cd0d3937ae37b84f49bc7195c1d587d32c9207d266dcde31bd60f7466d501f892e295a800ca57093640c27fec12d002d3fe630d8fdb8e7a166a5e3c00b178d3f665d6940c9f9b5ac427b4f61a7f61324795c4d509e93ba61f183dd1ff6400c2458ffc9dc71e942644e7ba03a5bda73cc7410b3539d622c8c489ce3351c7c783dd1f2d398eb49955699f733ec73d4cd19b5a33441f18da69cab129c2e04df58922126c6fa4de18f4a374609284809b57369c6d7848f1b55360e3ba81f49aef27e4ab08a329abf357c24b84991f35357e7ca849b1f89356e49883cc99e333c472c8cf907ae398a678cd5b07c60f546784d5b99de0f747284d1d8dea1bc42cd4d1b83221472312c62503e93366a929488999f26240964165839e2eb40b2471b8e1e1c6c0fa4cb38dd607d2650c01502c905be09c816e993f049426444dd89ba13d2649c56b037e06cc5d247738ece1dcc0fa4c8f86b2322638a872503e92e6e5cd8c891ab60f4c6ac4c8987b60f847e64c83a58a114263fccd91bc131e685f84f498d358543c24c639f320f847db4c619a8a3df41eb8f7e98b7335c6e783d71ba131567c18d4507c23df2628c1f3040a042a622cd171daa0f847684c43a97a13d2620c3cb1bbe136c87081ce987b1b6499780a098731e9c3dc868a986b4f6c11543d987b257347f283d51fb130a680f90011aee0f546c14c259a3630947748d1c984b0f541eb8d20983b26248134c19ac921ca25cfd6c9173e3f3260ac82f2cde3122606d5551bb130262ef910497fb4d6c9ab4bfb813a502a5fad6f726812fbe24a8ff697d308a414785bd0666) (ReplayFast.packedGroup 6 0x2e4113450d851e2ef412e8ac2868b4d4c28688b50689596e8d594a98b62466a1a2c22f068a1434a2786170b62181c2e885cf09ee13d427184a71f4a438e51b86b714712dae3138b6a8a1b143458dd0e31359143611785f9068a041c22585f32b6a447c41190fd0d0e1c44a2794a923565974b548b1b2cb6143481f800b0f760ed4277892d1dc552a6117883f0bf20d14083844b0be656d488f882321fa5a4c3438711085e185ca5495a7044e4474b69854f2cb3139c0ee54a98a1a26b40ee84e714fe474e6a88f0904ba3a7258dc29523ed219ea0192612191046608c8b1a868b30c4117c61710ce0d1405d89ab295208bc1519353283e22d42aa91d3137e149cb0555b7831642da117d4a910ce0d1430b87d32b6e4cdcab88729045e226cbb755b7855e0d12a54c2ab068b219c8f28617068a4d6cadb961d29520acc1c282992de63accb2c56f3a66e1f4cab887292cd7226cbac54a9ab6e0d149ad886723ca185c1508eb32952596645a9605a30a26b2a54d3370fa655c4394822f113652a2adbc345020e4d6c43383a70c7e56c434282ad054a2dc41c051d38aaa14b48e1cd511e1209ac7e04b7196e2089a1a2c867074e00aca16868d085e040407c8079009212bc2b4819325e628cc293857123860d12896d33726a2290a3a6c015031e1d32521c7d30e51219e30b8a4310ce02ec89688b5073a0a8c89d91f723a552967c48efd04d635124d5c2af2be5219e5218617116a44b4083842f294a44ecadb82b3051226ac8c290651d663184b5492dd12ea28e44338a18ab6f44b430b8a43116a0e74b548eb3230a26aaa52d12d0c2e290c45a863f055a0a9489d911d23ee2ff48e9ceb3294944b630b8a43285a1a349fb842f227647e48e989ab116a57f45198a37225a27e24d5c9b5134e26ac23b89b696ff00f42e38b7eaadb4c1caf8807909ea12bc853930b032952968c2960528d73e246a283e31ef94dd627a8fd90f5251aa8c2d4a52ad941be78583df1dfd290e30b87d314864cdc394906f01724d3a837c7d30d16194c32893370e5246e4b0e8add113616ec11391cf2caa47e400686a326b6409420293fd0a9e41ba521c2af0c7e18ec3e986171486112c33e942d044e592460c935b223e00340fa92570f12101425b84a723094c7e92b84b7097e437a8b5d3d922d613bc2cb8ddf09c5290ea1681068c2f185c521844d26ea592a4f0c983071a288230bc617267a1f5c10e844d2cd60d5457989e10e4e59642fa929318a25524085931f2b6e5a8c65b8d2aab6f1c9c05c867b2e4e4cbc3dd85bd0f4a04b425c84f293c31134adb4617a6ea59acb79868d01ee03fc2178c3927ee02e405d8617054647dc1ac82030e422782b79c2af2cd7290c2269770acb30a149e74a438c2e28ca4f0c9e109ce15645214837856e20dab03d0690896136488c9658ab970bd465782f68a1b2f54286941095172a2c50685e5132555f622596f2a9534514b2a529f8f0e5c042a851d7ad261ac2894c38d13e9433eb0a95e88c2f185c32083550f9e2b742b6833f06b259142ff87210e2a275c3d58657299223f45c2842f07160e6c29082150ae222ec42882230516433c273957d05ca0c4c09996fca19f13bc2a88caf253d0bce14c82f30709185e1aa86172252514c05c80b30176433c2b691d7089603dc07f83590fa617fc3908715268246e4b0e8c392b9609cc151822326a63984a5481f72baa1d2c26984e70ab2571c8008a2ca95303fc85b8abb070e05845cf977512e9475e1aa912913ae0d62894c2af0c2d143628685549cc31ee4a54461786b20d54867861704fe0acc14093f7212e041c217822304420ed4b0e935b04e646ac2b687d30e424d0489494e70a3a149c730838521ca50d480094d49cc3149c81281dd002a139c8a58bb31cc144a69ad82191d9e5db427749e78ada1484b3585268c2f0d64867833f0fa61c8438a9771085e112c33e976326b6185cb03920b21d2475c2939779025e01f427397752252279abbcc5270ada155415293530702439480084c9176654244fe5607ac0e5dde15291f6ac0f0d5430b82152ec65dc4225842f0bfe475c4ba96072a965dd4273920100fa2eccae38571116e222490c83bb19e15dd61c989e68c2f5dc433e976326b610bc38a87d3219e15b419f96a904322ff40eb8ecf0c2e475c09785212a125dce503838f13e95dc61aa827f020d5dbe15191412ca9327e0c880170aaa327aa4fc8e309a6001c26c80130992527ca0850cf8556433aa17d199285d514e14295f2a19f0d54a2990ceaed701c436c906d024a138a867d0cf06b12dd63d481912d262dd42ef5659a0d2596426986b12429433e3e990cf23ee0a9c8dc50cfaec6041c22583550fa60e2c2b691d72ed6139cbb6821900fa15645d995c71cc339dc67b83dd1cc20f8c8678e56aedb041c22581030442088c9978caf05155dae083844b085e07728ebc33f020e10bc225911f0c5a56c4644872b03ba139c8eb8a2d2ed314bc51c51d7a3ae281ca858a48a3af08548eb576384fe0d52818d6170e3e3ae2806c09b053d16fe2df8a18a00340c4800900d14ad571e2b69762815727e405589da83bb27e44ed8a2f03ba28aa812c39d2b8e0aca757c13319e118c67da8c2916a6309481286150b4a18c446b88dd11a221cc5f191431d5d539ea738554aecf41b42698058aecb)))) (q (q (ReplayFast.packedGroup 6 0x1c0e99b961d0e0518be10086170156059432087cf0e8e08bc33280dd020e447ca27905f0f7617ec33f961503ea13dc27a95e909b2121c7ec860d04ee09649a982a11db6316c9a287bf0b4e450c860862e8f7f23cc76847bb8f9e1a2c99b961d050e556cbbc4571ae263c12100c0ab02ca19043e7822f0c2e417c141868b26a632dc95595fc82cb08bc82f8617015608040b28571239a028c2fd85f5045e0aac151827723ee1eec3df83a7051e27cc5f58bbd182e2e641b182b7139d1efe07f80f70cfe1a1c22584f5016602e483684f7239a02ec85b910f0406327caea84d92786527a3ddc0ab0ae20a8c155820102ca08bc8e680bb0bea185c9498b6518aa4b744ba8a372a8228e22f2cf951f3e0f5c6a84571815605942fd85f5045e185c10095b526b6041c88f944f085e112c34384f5044209dc9a991ab0ae20a842f293c303ea189c2cd829f0f76004447145e5a0be13d427b85e10db6136484395d518c20a6c14c801711ee333c09e92f3146e517c96e457181560884117816509ea13dc10081070d0e1a0c225944f223e56d42fd85f5056615c49ce93c3073a0864ad38a4121fe4cba2b8c1650402041c34182b3071608bc30b80ab09ea13dc343844b085e447c9ad95b50bf617d487e8fd9175a1efc1ce856f0e9a0b9452585210ae21792479cf8f12663a5a2b8d2f320be15c44c388bb10a254aa3dfd5a71996317a100c0ab0506059611780ab0c2e05949fb868d18724cdcb0e8201017602cc05c95f3050e59bc15582a30e0703fc27a906d09c64c2c4c490e5070643b2100c165266e02ac9fb822f0c2e0804143935b289e417cb37935309ee13d4a5584e3261612a486f88f32c1515be150946c840305943469337187202ac117810101f215bc8fb82932ce208022b7c1650d1a03e408080ab00e201bc02d842f266e30e49fb8617045e417c9a984f709ea15bc1598c412ed657f404d80ef039e3b3c345814d146e1efc9188a8a8adf059411780ab27ee30e4b0e868d085e016c038810101f2417c9a984f509ee0a842b781cf029a41b426b80a10e061d341c49145072a50d497984c90a4226ac2f2c98314b629742f28a00935715c445d880926211c0e346842f2c3a0e7466595e70d161efc3818a5b14ba280423b8a208e07417c918456fa4f24c6c1ce4165aeee0abc0b24201aed613d20b2c0ab0c2e08bc0b2828726b6041c88f944f2b6241d415682a50d0a18fc31d84f51fb21eec3d4921509c64dd4872838082cb02ac31f8617045e01bc038856f0e06112c33e8685020203e427a82ad054a09d44d586f3242a32bc23686ef09c607dc100816521fa30f24d5c4f520be01c403784d91bbe165c97689ab0f5e2dd45b69130935707d4a438c37182e572c1838bea8e0708bc658953d09ea1c0c83a89ab09c51d6e14b83888e07185c11780ab0c7e4d642b7905f22e2446415682a5290e26ac3ad8d990da243dc24e88f30e063eca479c52711e526ae11784f50c2e417c31f935909a63e723adc0ab0c2e0ab488c82a5290e08bc27a875b2b9610c47af48f3951626023adc0ab0c2e0ab488c82a5290e08bc31f93590ade417c27a96072cfe50d426485210e063a6c7828f832a963b52381d05f0e064b74ad1470394721c0c30fc39312f115be27b822f8156185c3e985ff2e5a5ad428b822f075603348d596732372247c120861e8a2f17fc320975c845f02ac30b85ff2e5a5ad43e9822f017615bc1438229055e0aac1518223051e4d044eb961d2ae20a2c32893432b22574407f889b0d46450400990ed0ab2145a2b7c5ff135508be30b80ab0bfe5cb4b5a957d0fa608bc9a095710ca2226c2b782872cde5d54277456f8156185c2ff972d2d6a08bc9a086510fa655c444d89d72c3a30e4359957d2556040407c84ef2ed6595400a86a309c6053457e974500e2051c080805b085e15bc95d95c725e615c445d8809176605aa2b7c5210ab2153cb06839527fa0e2c1f6856f0682281a2b7c7c50ade22dc45c888911e61d6c39789cf24b2286a57ec617015617fcb96822f2682275c32896b50fa655c4b58889b255601bc12b84ef2de630e407c81012ed601fcb2a86950d4601c400a814709c60534519810100b610bc5b392bb2306571c3ac8fc11bae3a747ca8fab1f3e2bf47e1859f00462cd25b3c5212a022d9c5244edb9d423b6c7d189331e1908be05586172e5a5ad4abe822f020e447c217965924ad08be31d80ab0c2e17fcb9696b52afa08bc33e916b09ce226ca1182750bbd45ae8b5820124ad552e15b954a845f5cb4abe87d32a7a5c9c361916a815702ac45a822f2cb65b4c117965b0e2217e42f9977b2b6a447c1ab577b845e30c4b2dc6410f9e185c34583458ca2194c73d40abaef60d14b2d80ab017202ccbbe80f72ee249f2bbec22f068a596c5d1928d2e3f16c48cc565b868a5b4c055c3452e3e596cb8f977b020e10bc51b89ad015628cab8fd77b068a56d488f971f045d5dee6188345845e1f3c32091b90d1656b430b83452c095de627a84f72956138c25390d8868b185c11787cf0c821a2c32886531cf6592cb0e9337187204041a28397073600acab643458c824d44a6442f385e60e1a117c22f068a5dd605c916caee3173c2e884f709ea41b4271846f15e951863719460aedb29440e75763824e073ab7ec28f04c2096c55e56d38bf2) (q (ReplayFast.packedGroup 6 0x227a497c9190dda0ea449980131ab6094c9f6833b067e24ba499c91907520beca3285932dee089c19f800b1ab64fb4497ca33135a28ac4ed8a2f042a01b4b7d489f9d5e25e2318c5c30156059437687d300060ea433f87e5288245b21b9c5c302ca1f4c29395710156000c07c8101186246e43459205288647e4896859306560bec1b994cb0565170e29380030d1a45b4618921c88df37fc4c38dee88db170c2c34351806a411a123c48d203e40420b2c247000641a4055852727ee112c59c816506a22a548f082a3048e112c293957b27ed0d462e8833b297a057c1e74247848e000c05586310a4e227c1a8975b295211b21a8c0b3017241ac1d480fd08de2cfa123c0ab113e02cc05c906b0c62149c99b833b07521a3485b81272426091cb37961d2be602ec001892f055644ec11385930b760bec75c941f135a15541a8492f824e0de4575900c913f000c055889f2952310a44fc6310a4e227c0559337289e0cecb37935b2c3a000cbbc84f509ee52aca7e96f927da479425490df125e100420185950022094a497d531146626b44f391c2913f000c0558aab18851efe3e9867b23d51eee33d86810ba65492293c2af0a4d11be07d80f5009611bc0e745278006149c22581070c7e47e2293c0ab0f7e227c31d87bb0c7e347452186a513ba2c643e991990d3a48543208003075224bc92b84e7097e129c25b893323f226ac9ad944f0a320cec2ee89ad173e149c1858cf08a4f470c2938a3a92671a94320837529624c7c1ce489f8c7e18ec68e83a90cf61a0434185bd2a7a48542e9833a8f771eec3df863f015618ec68e864100060ea444f89ab13121a1433e85bd03ea47e4a27833b2cde24cc1bd941f0aaa44ec4d6835186a2470c29389812cf63e924c4c0030c7e02ac31d8d1d0f7e54f419d8aed2cde26224d5c0ab075226ac8b8953d020e45649ab868900522d424d5c63f015618ec68e864100060ea4342867d0b7a4a5488e93568f771efc31f80ab0c763474320800307520a9c8fb87bb020e513cad88685067654940fa8a9519ba4dd23ddc0030f7e18fc055863b1a3a572415391f70c820ea43dd839d05de0dd48cc81f5155e1a14b708989aa623e723ddc3950f751efe31f80ab0c7634741d486310f7e40fc35682308f7f0ab405586310fa60ca431f863b1a3a190400183a90f7e4d6cad885bd0d3a48542ef893306f6507c89d911d044e4d5c00595590796134c39084e7135a25a44c18dff2e5e261e12f8fec930729241c9897c92d329fc6b18f1904d63fba499d34b05f51efe00191f88c63000c1af416586520cac565400382ca000c31882af05024fda318c0ab02ca0d4c31887bf04f65b8a3dfc0ab02ca0d4c3188003126602e4059906b266e0cf4121966f0f7e484a479c6af29822462318c165050202ac0b2835309ee13d400180b9017629a4196904d1266514c05988f320d60cfc1d4868d2c3a03fc07b90b72bd24d4cacd96652ece13242909555212218c249ccde512e924ce157800291e70aac001462faa7a32c4af64003800609fc0b2400380061904055816506a60cfc1d481072b621a1434192430c5e413419685bd03ea485415688f30bbd24bea059425002a42d2479d35326b613d427b84d3292e13249ab85210aaa1d0c318c5bf22a118be0018107015605941a9844b09ea321c122824311e64852001c16504fe000a232ca8928264af2001c62f015605941a9892f209a0884111935326b64fdcb0e84f509ee525c00182a1212e57a49ab8b2329ce1324269891928f649fa001c0ab02ca0d4c27a863109a60acc1c5892f09ee525c1119353067e000c59184c90a424542001c0ab02ca0d4c27b848709ea132c111862f26a64fdcbaf80dd0cca1d1c3e7868b051603bc34a8969127218cc46b88dd112e1fd443980032286119479246318c5e02ac0b28353125e413427b9497090e13d49a9944f26b6587499b86652ef25584a7e8bd921be28cc2938630925f513c31793370156554c0b248f389ea301c27b47bf89ea26249f6462f8502059605581650c7618fc31780b9016656cc90a8d1d0ebb091490d462f8156059431782750eb91eeeb7c84f48ebb18fc31d862f1a3a01c41d4833b066e486c15281f703de07fc0ad953d01424ebc342867d284a07d43a187b68e07347419d462f8c7e18ec083944f2b6234743429015067608be1228be882cb02ac0b280b9016608bc07e94791672486a117c165015618bc2ff822e8c5f02e4059906b07521a341439337216e090c19c846f824e484a236c0b9016641ac1d4947b06760cd49098b39024e42da117c5f50156059405c80b32b6617ec2cd935301760ea427a84f7217e52f437b8a69048624bc90986d108de0bb426496f9191615520b2c0ab2ebe059423685ff0fa64d04ab88bf50ca2226c11784ee88db0594055975f09ea08beb1a94bc82cb02aca2781650bfe1fa428b93410ca25bca100c34f148d05960558107089613d427b94bd2cde513c37b90bf261e090c12284872df20d840b2822124fe37c46128c29181a20d47384165820e56d42fd8687278502ae05581650c821f3c56e8617045e080431780b9016613d427b906d0f7659bc381875d2c965c9c2368b288e07185c055822f02ca1904100862f0f7608a414787cf15ba59bc05980b9017609dc15182ab0e051eee14382ab219d) (ReplayFast.packedGroup 6 0x11242bc9351085e016cade89b314ea26ec5398a65069a09c4419862e921341643528127824e048cadd82f686b744ec484835b2a622d42484c48715ba2774304807b020203741d4802b285a47e403c859d0b2212bc53b89b31e52371c70f8f55075e21b443a886f21061fdc46d90bb12123cf45c68f4e925f24bca4549b3951a26ca7f6d5431ead3ece31284069f3f383c78783091ddd31364a48ec095bb44ec8fc8591189a4d7c56e89dd12d64bdc9bb4f8f8f9a1ca2626c02b22da01e40268c80947752746268a3a9eff174c64d4edb8dae3ae6aa887888c4b188431245038a0656f2178c2f106792dd6acf8b748a07140c6f74a7794ee00940118da09d3b18545a54e5182663872657d0a928b12b766188adc967f226cb7b4adda2762cfc56e935f13ba38d44b5810922e254f49038caf2c1237fe0998978967f2b749af89dd167e38d2658c219236d32beaf88cb100f52cfeaee87e11ffe03344b54add986244ec03d953d15ba0cfc6408b1b0852501256ec07b2be204248b8953d196244ec03d81092be22cfc1af87250e4232046578add09ce28b26f2d6f7177e409c58d4cb1a2ca1a24ba14cafa8462df432e96e4993f2fdca2c4c8b8d8e0d5a40fc17b103d0bf6159938f16ee0bf4bab4a4b8c8630624d9ca4b13653136a4e8c4d092e40d263cc7cd1831310e477864498735164b7b4c078f9a1e0a5fac42b212d2de61d4909c96ef421457c4b75a1fa07d25b6d4ff25ed25964b2898496cf3944802848b20152d5e2a281d885fb0de49dd82fc94430a545104b5193ba18249af95fc967f3bfc78283df1e152ce62ca85910c092cd69838b2124352bb657682b2965313ac9484b11809a57e256ed5bd15ba37ba576caed27192bf6227842d15f35024234938c95e71ec43d586b117512bb62349466811b165c04641139b763b047078eff1dde008c0894aeb89d2156256ecb831262134cb764aafad4a2c6a555c1f303a12a2e2cb8484951345541684a779b7e00847094a5d9efe3e241ea8f7c94b74bbc9574a4b8bda17a44da4a4189ca28ba4b2c96505ae25b251dd0190932404a167d34900964d1c06682ce944309242cd4a1b9a3a486a500c59916ad279e54a85dd22252776001807a937f0ca42de8460935f21ac83f8b769357486c37886f5242a4cda4cfc1ef03a11f963e987e4931317fc5fa40df8b3e037a29ac3930a6903c621a80f0930f193caae4975850a5cca0b7c34f02dd25a63e39338929716444a54677886619da4a4c023133d11b601a846c8a1b5bf428649438d5a5cf214ec0d1053924ce3e897248e7710ec8fa418d8e76063222fc22908bd207e106881e925f1f1c98e490f8006252247ec003292918be3e391e68c2f0e5cb50460b871a182a1c7c38f23a9170e16d91da88c744fc4df44618c7e48548cc85de889b50f44d6444b81b6073a179c18b05e5111615b85cb0d3245f21ecc943135d08c65728f0e83271a94ba340038462000c22681932c964a342e687b9267a1904610929d043a0f644eb844a87b3000c22682310326592cbba81068463000c22681931862592a0c9c003089a064c9d8868d04620abcad84231800611340c9868d055e000c0c993b10caa5794226868d15da18fc88c87d716f2011c0648231088a185c36c82ad054a561493583d906825dca222c00316f20324226868d0c7e1f5c3179225084108c60018b79008e11120c9c003267a11340c984eb0be61c442fc846108c63144083823101765a4c2ab446388c6118600181930bfe5a8c23097752b69118600196a30f72113410e81930bfe1c9c94e85f3238e1c7438884eb09d24cf457c95f108c202ec05c80f52072155c4878ba50a0e2c6c299cb0d1459064e001844d03265cd40c98463855e11860018b79008e118a0c9c003043a113461896a315e617343dc929d0326112e0778ae28327000cb5185cd24f90596106917481575234b32400383261f4c225864101561bb41d484610a66587434586532b2e0aac055800302ca064c376844b0c820ea423087d30a6646e4b0e868b0ca6565c47e839b15ba513c80e833d0efe59bc12991b50016528c44f444b8b860abc4b4892f0896170c31f8003223a2ff2225c19302ca02ac497944f0dda0cf4499844b2cde170c31f853300064d4c88e889e92d30ab42e14933925e14ccb9b492f8156000c0b281930dda23f6a4684448b8714cc05581930dda05943e9800315ba58748dc868b0ca654cc2e1815f02b6263c318d213289d170e376833d2cde56fca868011009e569c49685c305460aac9a98383173e3abc4ba45c3a04a4d6c2b783848a67064c05586ed02ca14cc05c80b30e4e0dca299c0ab0a66057c231944e8a67064c05581651ff5149e901800b22d911be51c853312f10dce83583388327059400180ab06be31e20b2c5c306e6149c0b287d301560ea437680bb01ee02cc05c906b01fe073c09392130c621a2c9a186512c3a03f456e95710006050489d82ab044e565c2c985bb2de60bec1948193212251ec1e484d309ce26b4237898312d118c63e9867f162207d21b9c0ab02ca149c318800322761f4c34591b92c3a0dcca2785c3085e2b74ab8892f05de0bb414582250b764cbcb7b88fd2b4e0ca40a08933265e569cb7b8141067e36348488017135a51ec1e484d309ce11bc4c0ca71131a54ec53b4933a7d6))) (q (ReplayFast.packedGroup 6 0x3b4a87ec22b186643f45614ed787c23c1241bcdb91dae351c74b88371da13b5e8a190b510de185446d8ed72dd63b726dcccd71b9e36e400f90a6a1ff3bfc7868dbb21663b0287ec01f1da520de07388369da73b4c9ea50bb9bb650746e948818b8e22027aec3091eb942d601193d4a167008c853c61527a9427619b83351a3a07fc30e9678a0ff07fcb3c50698bbe4f0a712c30706223892826c7a90bbd40e609e81b10012005a742d3c30f524bf208cceff177a34947428f051b763b043d285bd003e00f48a68f0702323bba812c6c50d9a166a80fc0bd016a486a3d6c7ad017d4046b478b1aa00b1e9423e4a5b8cae296a800c2990b353ffe00f93d49ff7507474c4fc1806245b27dec13d255d3a667818e9904ba352a750cd551d4209747864fa19dfe351c12e8e969ec70e9c9e187a9285e16f41c14b5180262d4256ec4c515ba0c5279ec6270e891766b3785d89d3f044c17c4e57a51e10b2705c00308a118be31781ce9bd310ac06b920290a745344298f049b53199c2cd45d9a97a0f2465d85d90675369e925859a98af174c62b4b8d8b56466a5a8c011032a2a9a59acd1d066d2c962d185a71f8d009600f802519d52c862d8918c95fb2f940fa47178e2e1c2c1ab87892e212b7635087612e212a860368d2494eb044c17d4a5d9752109252cc4b70ab1295e2aa92a5099128ee413823493bb12e4afa443b927e10ec515499f91de5b2a489ce0b1ca625246d4461f8c3e28e20e3c1c71bd2068c6d341c7834a067c72b41bb8ed61d7c5bc407983ee267a039c1c70376073a013d353122601ec03c8003004e2c84151807312d5244e03c807b2a32013407e8c311901147e0c8851e83875a4c28d41b7838606dc0e746178752044c96a459d8f624a62222c58f23790fd617d95510f6d0bf67088f1f06123bc2167c0170227048cbb140ab8ca6177a03cc9dd022602ac0148add00f21824af88b21028e13ac592844e80f32b7403d80ab00524d7c4ee807908924c1caf88b212e86051c2758549090e1b94a9884bf095250b48fc8591080a26cc7e48fc71d3e3f047d68fbd07ea3e8203cc0ab00520bf41678add00f6040407c80ab00524c1caf880792e8601242b48445097e4d54b7b9757178e06cca1691f90566164414f444594ba0b3e0558029059e0bf6af88146859f54c41af8add00f6040407c80ab0052044c9af89dd2be22c8403c9743009215a4a1691f9239e11b42ce8591095213d485387b10f6a326cbab900d088902ae89d8add05fa277405580a70c1257c416785790e3a13a4240835b945a091e8008a570932091a055d35101550d363af845f122502ae17e8add0af250b403d930723f2164c0158079164257c4167810101f2044c4ee896b145a0eac64d8a3b095e1ec44d9834d0156185a17ec11313ba25ac4ee8add05fa4d7c03d82cf09de25d41ad917314b10d6e1ad90be85fb4d441678add09ee57c498393fb09de01ec9af8a75005650b48fc82fd20da16442c9835509c61ca474a84830f9a5d5c0c494c1073a5a021adc3a902c60d6c9f64a75859e13dcaf8930700f600ac17e90b30c2f0d54b7b42cf859e13ac30b4847908e0b7230bd351022627744b58b350c2e45cc56e89dd14b34b14227461795ba0b3c53a95f1260e2cd44ee811300f6040407c935f177e5bdc2738b8d268e5b54a1691f90b260be474a8ba514b21f3430b843915420e6c0ca4a5985f2296457e82b294b32964b01817505f210bc1c582a116a246dc6c292f312ca12142bb84c91172148488392e29d2b1ed43d38728971b0b3c53a95f12dee4c1c01590b296a30e740dd818925912cd603d82fd059d2c96962896a937706244dd4a8d8266468a53ac2cf14bb01ec1aa82fdabe24c1c56e802b285a47e4590906b0b260bf2167c9dd0c120d7caf89531059e47e49a8859305f226cc71c8f6306123f22167c2cf09ca2b742bc807b08924c1c1af802b23f24d44590906b0b22132419a84050b190b3e56e84f52be24c1c1af89dd0c1201ec080811326be54c4015942d23f24d44590859d0b22164ca5e82f9059e29d422282a1053e29748db8965033e57fa222c9b31bb23e8474f8ed91ec63f242228fc6859f4c1c56e84f5005641b4af8810126be0eac16790b305420a443d8956d2956076253ace951c7126ee2a190de91e70924b6a4113a60e044a200c6250801044e61881132be25d0c56e807b01f204040148079009215a459088f313765a949668147009a13ac25484bf2ea627745df96f726aa33145e384af0366113c57e842d15520aca4ddc8f313ba1824a9889b31e1523ce08980292be25d0c56e807b01f2040403c80490ad20d7c1aa86ed08da5232283c7f71649044e89d9351022509c670984891c35044e08982710a0e28b46f790e516363e7a283c35504e350b4089827100f61bb4283802b1669141e56e8507106715e4ade8a2c8a0f1c9437683a915ba040407c84ef02c65d5c5168def2b7a18bc28394010f5615449458780859f0b3c9e0462f96165d921adc8f32ead044e9a88c3102250bf608080f907521bb4055834d2ead044ea168add2be209c4275807b020203e406e89dd089e00ac8fc80791642164c01d804d00924b141ad82f906aa5bdc21682fd05422c6c089435b87521bb40558c03069b52c417d8379056509c61ad929106b62b744ee807b09ee) (q (ReplayFast.packedGroup 6 0x8c42f9850d10a602fc946863b18ce57343df81f52d1e13a42759693099f257c4a9893d126a255426789568a1b0abc030423180c21a0c0018c6318890386001893e817f214c286892480c3018438880e1046219fc05f4231804a01842ff84e90fae000cb19868f214252642268d2a81e30ea458d40bf8bfe2c6c1d4968f2d4a056c05f40e180c217fc01284eb09d217cc44785f90fae000c3328231085e111c33f857907ee1794070850d1f423a848e988232d26588c8028e9918aa413c30990b51715038607889bd124a26e49a280e1042601a49de45e585464204001844d268903c64de892501e226e2118c0610bfe58cc53e406180c229ac2f2802500c226c4494867f0fae000c11882a10af2270444c8ae5127e355c6ee80e71e1d270636997030e8e08ac9df8b07177a2b0c6198b990b4e039c93142318bca009403089b1125219fc3eb80030af231a411886d3100f2b94403893e8bcb00944d8892900062e8cb3685790b62166c2e885e518b64d142269081213e0a848288c61034a25e2494c7d7000643744e089289363018453580250fae0aac1518c63136219fc0308579210208c463486d315ca3f147518fcb1dba3e343ab82b713d108c65de97030f0e08c24d8d08113621a3a631c2a3210216c40018607089a17449a24a7d800624a2535d05f297a13ca4e0c68f21ba26c60778ed69133585486c483789aa2262030cdf114d626c433f8025088e018424387d70cca27041108a7d0a92139410d83f7268a4bac58282a1073620dc25f8e3103f65b72582d0571d9e4144a674a7d804a01844d88447138217d4535867f090e1f5c33284e50af20fdc62d934525d629f41508837160a1d1c81286330c1a235c85a88d11d2e2f8c7684b05960a38c253ecc830c3e31824e0c003124a27044dc84e529f226f2535c0a313620094223806118c60aac6418df10146000c681854909ca0fdc49f85e525d631843ab8a7d01e229aa681c00303be187c4718c6099071f5c2a38c6898c7000c49289b909ca03c44de49b1936200943eb868f21ba03bc6f88ed6936326b4030c487004a199412c966d2a6201842238fa11d4245b40068019080a3fea030c259004a2e8c3eb971f0d1d00960018061004a26c41438c6316365a940ff909f0899318e0128b6b850e5812586c00314bb544434549b589de356c27149b1804a01843e989b107525a3cb5286ed297a07bc0ff87290d4a26d4320921508c224c427784bf096e29d41ba962d136f187c78d49b580c200944d8968f0fa61bb439486a50b760a2a4d8c025050e2c6caa649238026036c089482f896e0762231c3c109dd035e4178a5d01ae0f3a158d4c31f961d547e1411986f63cf2012c061004a0ea4b4796a50dda056c05f81190cfe19ec6dc411980c200941d4968f0dda5a940ad80bf0cfe17cc0f781f7297a43c469540bf8fa61f943db402580c217fc00180251636340a012c0610bfe2dac08c8025054e42044d44025823201842ff8b1b16d617e40018665017e195433f802508c6333c6a640bf80c217fc388811916362dac38e85f90be61f4c00186650d1e208c1ab842f2d26250c05f892300d2355c69c89b1136e0c243e29266823301842ff8b1b16d61f4c38889b50d0619ec477903f054e0ac408c49b580c217fc58d871d1e1e2dac2fc86651dfe0aac88e82a11c1e126c87f40bf9d420aac88e916d05422e2c00789b5090e220c58640259f423a84155911d0542169c4298b8b004a431c05f4b6b80c217fc58d8b6b1906318c2ff89ac98c70a948408c6299071a0c76b4b6b80c217fc3e980030e2235246dc867f0fca07d46418fc122da2dac1594db98bfe000cb19844c9a9317fc3888b1b0e3a1f4c77e8f0f1dae19fc3f288f71a2f0c1c7774d038a1a2b0c667c0691245315677f8f0f1e0e123c7ff4c0d82c23b4a4d4c0030899256626994989253113476b49219b8e0f8c66a4061a582018414391852a9a354c27a94bd1242303449480e7135124a60308287230a249e00189249243000c0518959124224a442c892680c30184001868318aa3112631c0032879315615780609717335c12e8db296ef027c5bb406180060184143868d2a9a1144962844c92bb072c907406198aa09640018061171613d4622845108160a8426584f7090e199487f893f288e36e44ae80e70822340c68b908d1a91315603082a121022e2c27b84870006199422690fe988b214c49f4b8b855601824dacfa1216602fa4acc9b5171626c205fcd1704ba3a02030c003017e0acc2d889590d0e19fc27a8451258a01843149409271a421c874406189ee121c00186651ffe24fca23895d2226373c03090ba92bb511c073911292b302fc2f080032c32214caf484f5297a25644ae895f126a318c62a875728c102fe0018c450d0e19fc27a94bd225a35f42fa8221219e0a8c22880bf1ec613d4a5e84f7090e199487e88f71d0a02d4b838ccf1da7035c8384ccf89ee005c939813d199d3a1600186650b7e456c7c58ed31ef902fe001845109ea13dc04a8415082202fc83690711d0a005c939813d08f20bdc667512d988a13dc24380030cca1144962844d268a10447ffceff1a4a3c34a9a8f02988b0a8c27b848718c6311430a80030cca28cc49f843f1f223ffc6a64eeb9dd6246a889cd4719ae4cb46a54ed79dfe3b5c6924ed3804a) (ReplayFast.packedGroup 6 0x7640eb818324e60f147fd814685fb114c208841902da18f4ab180a50fa2088415282af0c86337c1ac85810af21c8427584e91a061e0c03e85972e521ebc39b950f1d3e091c9d28a1d05f9337e13987d10752347483f8b79067a1ccc2c0837c947b478487e416d814a05b46248cb309d216dc718416da5d202940b68a3d1ca6337c154918b08a64b148018d630f1d394e14892e899bf16fc5cf8d631967534c06a80d9079528f61d586430c7a114c962866106be2e44124835482db029451e816d0756280422991e1258a198406c82a9052208f497d918b225e04341ac87d5196528f6052816d147a114a52ac90b241a3d9a51ed1e1258a0a4411e85bf173e1e3c274835882db0eac321863d0fa2114c962866101b2090497d910516f61e0c7ec853d0219029619f8459284e5084052872121fe228c52a83530fd632540a982151b2a0c44183945502da1e3497040a5855e116487f85b7014a509c52f8c950c8a42a46ca86b712bd029622c8e5321fe509c1528a3d067e325466f808514be576452a819709ee3a5c097933124ce515402f9115029e029287fc2a521fd394e15290ff08b2509ca1086b508b25084a1382a521fe325472988a3284e1c846ca833f06a629543f582af0622054ca848cdf28aa06943e589849ca71164a1382a521fe444c4514cf39ca639ac1f18cf2a2270a9487f8459284e03bc31e8643189209cc1ac84f709ea0ea468e81bb1d0a134c42e84c89d77365c12e8ebaa1ff478422b8c4921fb3c1cb37858f295d43c65cf86b51f692c0652f8b0113bd436639390cf85021822863c4e5259142ee5bc83588b0707c42c15039837a40e2859d41b099142b607b9308a11b1d7c3b587b2a10f07e42164fe79fce4e32838c92d0b0e5c5a827c90b08f23d9e8d682ca9c5338a47228fe906123d9a689c25f04d6344a81acf07152940ce42e8c08a05f15e412349b1a9e6039c4d8495faa2e257a814c07d0d6a2b6c9d2957714bd1ad635a8eeaa0270874ad74f259e4a3cb42458f26a01f4b1464d8452a017425c8565003a3c2502481e5001ac4e1234b144fff828e04740eb4ffba04a340a718c2a51c612aa614982a9020e447c1af8643089e4b143308c890e6e2f94554903c9c4f4d6c71393569f7b04fc7de4fdf817a005a7e9c02f2a7229a408e83809fa354e48ad811b023a42da7e1ceb90da93e86b988a1e9ec738fc7258f3d87c633b2790d1e1019a23f2225caa7065e112a783d1e12cde242cb1582ca9ddf00d49c189469c533bbc71483111ee93bbe18283071cdd291e4c185bf148e091a769c3e31a593b46b8c84f09d431c943ec4e999a3a3a1274bc54d2de13a16a1a914b02360cf2740c25706a6094a6facdf5186939ce854946906b139c60fc81f103a138c61af8359044209cc178d66305e1389e09e813f28fd251e166890b05961ec43d591ad023e251a700c099281537de6ae814720d6047c19e42f192160b2c0ff82f123592a46a0f93e9080d25064a08a908e0f17a4339940f0e0d32ee1d483c92d921d2c65d83cb0b2e01441be4df5874e16fa4e1c7a12899259e4b38393138535e66bc83e5203137b61be833c849f2a5412795ad009e10b26a4cd4903e933260698cc8960b2c1409f81d89bcf23bcab181f49b7325e46d5c38d1431369e5d486f29b2b40b480583e31b1d35c63d196ae849b076482b9051027e4ca4126899a8ceb576c4f086750c9a273c1c6896c914f1e8445346f387821bca6b1c4e906bd06d60e081b5039d28764be838d1439357600693809a93117c3314d39814241b2681c643220a1e0a670d2cd20c2334635692fc9813190c60445239466148c518437d839e0df453a4c91a0d60cf2641c4d320091ef603e87bd06b530263c187ab1811319e39b950e8f7b14441ac83a91a3a0cf464381ef03fe59e427887bd0a1e32420e3cce118b6071c1f18e77033e37da631c01327e931860d181a519a1316e6b18fd307c63fba62ad033201e122c80c4bef97de3f525c5d0352026123c8174b6b9b2a35c42458d7894fb3f445244a6b9c025caa523d41f27ce0e0c1c086ab298114469f3941f123104a6094851088fb11f4aa8900493fb27f417b955111ed27f61c3966703f2554474f49e98c3a5a1a093c12705f1279630e84152ed90dee04f837b053d271e1a789e493833c848d48e73091e3962045c08b2052400c1ee9018937b17fc8b649b99aba0f8c7ef49b1936236aa1a1c9fd0686291a4d8cdf51bce37b24abc1f9040a5b324aac7cf2d5a114249ec0e71df524d677e8d4501ce3732494c929061e0c0c71349299c9e0c047b444c38986400405f47b7897e4dca2f2d1050f01143600481cf000e034c00b4231812e271a05fc4c31b4d018608f87b6804b00943eb8061046202fc31d82870c7e179460c96490a1a111c33e8b1b075217643c484608a1b0184012828704621f5c34886550a1a31222f2c061050e1792492cb1b0bb23ed205fc061050e02fa44cc4e9079502fe01280bf088e08c403087d700061a2c8dc850d089a3ed22f2d53104611436a4c85d909d222d2118c06116d503c673896bb2d7902fe3468061804a1f5c030867b0b5602fc2ff85f501e218ec90a905f16f23474356833681e301843418003055e311205fc0bf01e208c403080bf0c761efc8084231aa6202fe01280610b5619ec34187d70006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x436a5a4c6a516912b8e6288ae2a227002cbb350ed81fe43b261ec07118792dc69a68b70a1ff0aacbb74b7f8cd22dfa87ed6310d1943c63b793ee829307b40a44177803605da86cc4412235435e04a970a9b471f34acb45238a4628b269cc1f703fe34e20d1cdcd034a068c6d150a5a4e6075a849cd5d030a3b3a83fc13f027a005a6e6ce2d1f0e06846e65033847a52f2378c5970de254ca814d155211d0ee6114828f0771402e55382549fff117c19d4f07828200541b94e499ff20e1a2c1cf070b05364624793a496d72dac6c84929925239227fdc0350d25345e77e8d171e1d3e86122833a9e0f3c1c711830b1e3d3c1e186830f1c213ab61a78a5e8b073bf478783111c1d109e08982f4884b109421387a30b053aae21d8a349d3f55ac4bc4e538b6a38c68738e9692af07c44ab4dfb830a02826fac5b51b2937b676488e91e75379eb4b839c9b2b13ac1d84d8784ca37ea127d065207a093a6c1d4b103a535ee9a980069af33ab400b4a61a402001a4a7c94f14c1124e7a48e1d09263d4a6b6c23f255d34f6508800699bf003c9f8859727e932eeb6f8358994f06fc0d984ae98ff15fc3ec4c61894210b2621c00f2975302614986d88c5f135c26a862e97f3084c49f44d1a58a13425f7ccc908551b8e371815321492c161d382f4944b0644b4a492185263d9a268d00b2db1071e19381d082874f5c0a1419584fe009a003c007004e09fc00340a589b613d2003d0d9038e02947da9427000e1c94a6e819509a11d9e6019092832b087422484e911320f243a580110026032c00491f32e521cdcad3819489a30abc15684d08ceb24846df44d1814a071c78d84d1284e113c06793150c3d1346052935b289e447c0e380070e2a509c2178fb50c5a190c22780cf082e300c98a877306ae32241058f1b0b2e177439c8a890ce9001e15781c71f6a509c05284d1089215e42bf821d223e4d6c0818009000e356c1e591f30ece1d7c2728a2516032e8451644d1855e134256dc3a72b6d134615681c71f6a13d426d84d909a2029478d84f71c4e187a268c0a526b6447c0e39427085e3ed4316863d09a2113cab180cf18061dcc98a820b1e360a948b0867495531f44afa41c7814a071cb9a49b79fa616fa0e3c1c70e4e433c0e34963800e0f2c6ad85970e8a134c28c41c7855a0abc4b185b7014a071c88f87150e4a310a4b1c0a5038e258c10e844909d6040c0658899136e28962a59050936f01f45d98cf092c702941528f2112d602940e3911f054a3c842db863d2c92113c067931526b6513c601820b22c21f3419f827306a61c844b18b9f2066022c60484131b060c446784963889e59243e6842f0776558c6f3835710ba1cdc379896318b6391c519496393c2576ca6b87cb117622a44a0838d02663e824a0c96f242225fa49ccc0d09e9071e15681c68d6b28f483a41c7855e0d7c052935b038e24e419f80ef12822e7c15285b70d6a15fc2c0857923e6075c26185be8d6b16dc35a4941838e02942db89410b02112408191f32b29250688f87d909ea136462146b58fb24d6c217862d23e6113c05f80cf262a1ad249cc2af014a5aa4217862d067e4d6c809892f0d6a2e7c1528a3c925f482c14892408d6b24e475592dd0bd224ba0e3c2ad06be071c05286b501de0a941ac82af0c7a190c68e944f26b645841398cdf067a1f44a6346b58c8638c20e3c2ad06be0abc31e84d12ac60d641d486431a3a21740dd80a5054a513c9ad9161093a09cc74c833d12321324123898d038e318463f81a11ec5134632180a5019a3c1c154901311fa4b14a5a8aa8814b0ab405242fd87aa34f20b6cd7b1b0e0f546b640d7a6325ba2052c0a527160a04052c33f014a05b417e942718921ad426884e90b6e47cc5008b2b2ae6035c1e444d198920eec52f894109ca277c37084d09283297c36993a50d761ef66ca86db9af20f7c1f08d9c8d6b0bf4a1380a502da312445183bb067e47fc35a835309d613a43f58adb13be56040a990d68d6b05b405282fd284e297c45180ef23fe1f4431e864318920eeca10833f06b20ea40dd8d1d16f2217439c8be52bb617a43e382af054a088458084e50f790bf60b680a505fa228c7da8a950b0215fc35a8d6306be1c541aa83a91976379c20c91f3140252846f646b5814a05b417e88a30afe15e42c08fb5152a3c6c229841906be13ac39083551a060ea42cb97290d6a29d4994815b2c5a415c05e81468d6b2e8450e42fd82da029417e86b51f6a1b6c27593a50e42022c35e895e8db702940b686b51f6a0bf48788a5f0af232bc052821b1f6a05b404586bb055e09cc58293a48d6b0bf4052816d0d6a0abc15282210b0215e439084eb0db61c1e7ff81d88db701f45238f1b18b64e9456d8bef1e7a38fa35ac3bb05fa02940b6842f0c5a0cfc2c085790afe1ad415785b70442457c0ec81d70306051c500957309ca4a5436d84d11e3628d4383894089a3297c4ef815509a222b4452880f11f24b945fc949112c51ad61dd82fd014a05b41578df50afe15e419f89b70d6a03bc52f8c7f18b6490cac0902909ca277c3708155194e134407388ad1236203c51242fd814a0bf472982730fa218f432196490af21c846044e53814a05b417e8fb50fa209cc077835919bf18f432183a91a3a06ec81942fd814a1f4411082af08a618f417e821b0a96) (q (ReplayFast.packedGroup 6 0x5084aed95e10a0628b224bca9702b22c243c384c704e602ec1518a4718b63c6c06e8f6313f6125c52489431ace1d443348ff69613056458480bb26f92c262bc815901762a5c8c087cd15692a5e15581589103135c6e8415982b222044cec0392cc122060ac8003000d05669a981588ceb3fbc7f98ea71fe23f7433a8fea823316f408c81f48e4b3f5470946758cd222020acc1590cea1c943c3833f1c4e187ca278981043a13947338b9e930328cc30f846f216519d64c081590e4a0acc083848701ba19d484b899d281119d653b8f1b234619d470b8ede93031c9415981070af214840ac8e27067e000c22789810aaa267484885bf216628ca4cec579256e104c5c38c8f191255824c0c273020e15e400182230442113c96282b31c4e121ca27833f01ba1504a048a33235e26041a98bcd0e661ce417b95db133a19a46d6499d99f63a924c0c00301ba13d41ac8c0d190e26046bc95db146e17a46d64725855a05649ad87252dba2672392d3530e4916962d2859f1ead1c960ac944f26b6041c1398725043a13ac2bc810306b2132406480cb08fa088400b812b06791c960ac944f26b6041c1398e59073a088c15083610e4a132454b8b0909ce0d4c872856f18ea361473c93010f561214b6a80150026101c1e5840b0a5a37b2584c4f509a63ed254bc4c904e60a849e0839d07160cfc54b835321ca36149074a97873a000c1ac8c7f01de3d848668b088e4b09cc72c839d0446041c0018a970e2a1c945a59407082242425a5c0030aaa501c848841322812a5e0ac84a304e6396415093c1073a0d841118487020e513c00180dd06b246ac27a90cd2ac2132c26c8c87126207d4177859b01de183453b8ec31eb222cc1d7867510da2d2c44b8e07152e3b1a90ec5c704713b0e7618b4b1b7d39661c58159067e39643928439241f28cc8d7ce47216737fc8d74e59872e0564a27935b04e60d6472c847d216539661ac8107000613d4a03956109b2105c3b4499d8432460a0acc15926b6437ca2782191806041c001940693031e042f287350e661ce4ad293289287000c4ce447d8f520cb48c4856e82b3131c0018007241e1c9419f8159020e11f43c384c7289e4d6c4a1821d09d21d9c30f8b9e9287041c23e878709de39642698247130111f62bc918082b3483c392871506a6041c263944f26b609cc001822305423c8490e8943043a112427481030ece030423e815892871c5490e800309de113c606865d27b60e7473c90e51286138cafc8c88a43b000c2bc940709de15442ac8c0d0ed257e4ac68ba8a41f13dc10e8103020e15e427984c704e608849978359190e04ac1ad5181aa06154223ec273230211f46c29141170a0e728d7c00312f246bc51a520d8e3a47da902c71d23a947de0469372a3eb1e8c3d58780a3d731ccb0d51e792620f3a1e8cc8726520f428eacc5d26e52cc62348b312d29401e8b38b310bc9361e00180dd200e576c4fd4ce984e60a8c1654515885a027604e85152821292e3bb8a4a94e71ce45e64a6d9c3e361c674437f81365044313837e94cb3d5c1838ef8941318546ac4159848e29b45398a0902b2299274ec0cf23a939666788b9f0622022a6d6ce9d1cb236b28f2ca33244e25e28edc5e90e09475e7018eb709223ac28eac003089d2b8657090bea3a7000c3044f179e2e3c6478889051e25470e75c85c0a37b1db43b09410a36f015c00b51ada8de549a7cacf951f7638da80dc71d0c11145628a8406808b163c0224c07a20a301a80ccc7d09c5405e65990029b371e843d4945b24c934466cd825f1a213f5e4598fd72032169480b4fd78b3e406a4fdc9fb1fad406e2d0901aa1830c1c69f4f779eaa366c12e8ebc9a831e9c94d4cfb99f60c146a083e31eed3f5670f83e319d13d6669b83e31ead3b7e67d83111eb13a9667d8311203535662d28635218242e24fdcfd51ab23a944fd8edea35715f43ec51a989d61f827fac7a10f52499426287809ccf447c7fa4e599cb2450c01188750fee500c000819f1ccd396672c83112031385e8a188750fee500c000819f1c2d468eba48e129feb4d6c3b34e9da7123fd26d6cdad062237e2614c021184a2d4c74e8c28a307000c8c18106a31b4cccb485183ab3a040a8bacf2d060e3bca8b9c1ff025a33228b8d3c300c1436e0be94ef0909112e835844b06794136018822684cb09947ab4ebb8c3e436c5194d278f0241342f24d0d9a4e34dc1838d22962b3aec135825f1a19254611e92c48b9328b4bb48a3285830b042e48950960b2c1458a516b934214628b2c49509123d328afd1e319b60b32047c08f01b53a2e1328e8a9b6333541328db0a2a3454449f4f93891a3e4a8a8d385146945163208d7a9be745141ce4d8f9b1e37cc0738f46a29f00bc0a3500da27e456a514c66f142d1cb6397872d14513ff69398ffc9943359412e8ea8812f0a7c806809719414536ae38a32a28307d42ef9692a27f04f41dc44718aaa11c48eb512f95ca3e32896cf49091e3d4a62ad64914852e2e62a8b8aa23718f45c84a1f92fe0e3450f4d7985da35e25bfc07d148d292e31e8771149527ee12e8b7e91e727ec51f414983f60522146c25f0519050e0ef81428f6f1c743db480b8cbe23ca379c7d11015197632e86f286f718a41bd5115898a5452658c0bb1961436e6f8914e988301346204c518f42) (ReplayFast.packedGroup 6 0x1dfc71387350e66272a0ebc39b0a9604fc15781d8827f47fc09f824d0c3a41542c0854b07360abc0eb4afd90365022535cf2522ca44b2453cf0d1b76313477f413f827e0abc126cd4107361f442a5824c8de7310c85e413f9a820e6c3e8854b027e09363c38785097e061602285bb220904fe8ff839b0c7a19042a5858103ae414472d87d1027e3a649cd84bf114e35c4681818518c6013428a8452830b002c0eb8183030a414482b8af5050e50da09fd1ff0736190c31e94fb0a9616040eb818314d607ec82b8d410fa20934005813f09e631f427195f915f909368ff90890736152c2c081d7030606140fd905120ae396c3e88147214a46dc25f86f30096340c399837d225609347614d418a961f441cd8ea50f0a399c3638e571a8241741ab91ff0b0213ac38e91cb2736396c7538be5239e4d0412082451d3202eca7180f115323ed2761caa501e13a9e275939b0b025b5444c841903fa00d40a34ea5a3fe1604275854b27360e6c1578e99806a4292733c54b0736395c72d87d10f0e1e0c394863d0e66272ca1b4e5b87361f442a59089130241746a08787097e1e242e04e59a23e02c272bc70d114d389e5df877e9c2f49d482b4e0b8bb24fb2535c7d10a9612a42598a6a9bdb1c849784dad92e649849e34d8783fe395a6bcd35b18c749e40134b7b8b26163c63193f08c731f3c2d6875f0c7219ec5bd8da89acf439499992d8920b3e047c28f87120a3df26b0c447214134f60bd91e8991708a41478c8a9a4f1c9c8cd444f9c16113a68cc6ed255134163e2972303ca488a4e2c1530682271216cc0c30c9a0b6486c4cfba9b210cc650d3ad2d31323e0aa954498ff016c2da40d78452035a62dc0c521d65b6c3fc4b8b80de009a5c3c027020d2dfe013810a96ef57bc9d04b4b869626b25a2d0112a612cc610a8a329613486c82f4a978f465bd2548c67f062a5c0a524c00329e9287e2d58b912c9927ee32a928c93c307d419688f6938709dc1418024937315e47059406934709e496249818c82001a4a1ca91210e0e024a0d03d085a07e40f881ff134641ca459c1f922e5197632e9692906f2dac7748b8a849f4194127883709c511f68a48f7687a33284135825f1a0902fe7ac8f2c816302fc05880031a7902c6058872708fa041c05d847d017e041c15583d10556000c15189b723d628d223ec47d043202ec8c1847d2b4e02c406784e92d5210bc1a981dc88fb02fc03e8fd1125a2b4c9ad88b3128209cc15980350446452ca1a812116ee11f4598833f236a1e1c30f920e928322cc05f8fd126b6452c090838b067e46d48c6920e916702c488480be88fb033464d8475151104163d090d4816302fcb8280b1020a041a1e8d1b50f0d0d462a38786820b02fc0018d3d0162513c9ad80bf06a209cc15980350446041403e8d5d26c24a2410c81d72d522ddc59883d10a9e270c80343d184324d6c2bc81d6820b389c8a59435020a0f447fa894087a30acc5bb81211c4e513c9ad835926525a542968eba820b0acca1a892d289e04141ac90e726523a641e888b3053216fc5cf4351817e11f41ac939b1aba09cc1a896de88fb02c4a27935b017e250c13983591d0a14dc23e49438d12569c064907e92833a141ac493993420d642cec59d067902c605f80bb016209cc49c802f14d251da49cc07d13ba0d643d08e84816302fc01780f701fe3f440a481cf0162396a459c7d10bc9211e8b384690aa920ae7918f391e8e38647a286131ab11756a1d82b7108e20aa05fc281017d16d610e80cf0892042a2c6c79728bd144eae28a348a0716d400343298baa50520acc329024d02fe0ac82af017d13f697f8fe4892f565462440bf89fa125c54b8159006209cc05d82230546140c1da9293017e16fca1040bfa83e594c1c083870f521e7c3d580bf2dca177c2898555043a002427283ca8a271324269858c8a071e1c25a942705464a4c99582730176000c6c394212bb6362c73683e107c60c4481644fd82b2088c8e88159054602ec27e80ff01ee125c54b82730a063c6c2df941f0a2611247da857909ca15fca4c940c8a27507c05980bb0aaa132409292132226295c88b86ab0705140e0ac80f719d202cc07f8497006209cc28184490af21394275857f09920d64077817d024a41ac90990b72baa144c3a5450382b202ec27e833f130113f60ac803104460ed40ac82a30166088c24b8a9704e603fc07b80311272140c21384fd1e3645d453283e31a1913f605988b309f924e60ac82a3092e2a5c3c3854704e6458439c818b179a484c288c0030a2122ce3c385470a9a4bcc29091f5085e000c4f085032bb61f2c2ba835911761f3427388a91a4e0eec50f8941242244a227ec0b30f0e151c07f80f7085e028c00180dd13f613f41ac85030e72467c3c08d790a2324e422744fd91661e1c2a685210a82151c8fa8747179a1f342738c6d02fa359c68c89b91ac25c5427e91e48a071e1c2a6854101fe03dc83590ed0026366cb324497952e056424b850325262d143c382a3098e2dfc2884503892e2a5c0ac850301760a8c2ab84c7283e16fc288cf1b18e6250c7b1450384e62a5c8fa84972526056405d822305464cac26385030fa214f46938c832842144450ecdef1459144600195db1b0e28746c583e31381140eaa49293000615448c087a10f9a0d6419e85112d9e))) (q (ReplayFast.packedGroup 6 0x13459340eb891216e40dd84b31b9e02347cb83b100960e6c09f8747032e3bfc334863311ba1fd400080dd01d6039c6a393510c1a1162259c08d0b7206ec24486351f2d122624484b30c6b02f405d85b9009606ec046813f0c6a255422c46359dca493c97c460dac3a145caf444b3891202ec2dc808d00960ec409f84b30f9e16ec8268f0b0d16145c65b44b3992a54b2244c5b9011a012c5928747032e12246ec802317fe3eb46d68ed907620e6c5d781d9097e012c09f84f70f9a2bf2244c04b07360acc2dc808d00962c941d8839b027e1d1c0cb860d0c6a23643ef83e309122ffc66b802704b209d46d985c71b7619a42f886fb286235a427b4489876216e40258bf5091215346a04489876216e41cd81d9163e12cc63c9409180e12247d44b1f876212fc9cd8d5d0b7206ec0468b89101a2c7c92380f097eb0e6c6558baf0c52027c54b905103b22fd45c484068c1b16e402583b1073618343098c691ae232ac5d78a9720a2076425f8d5d1b062fd45c44d83880e3eaa6b8cc690c2618341d885b900960e6c2908a9720a2076425f8d5d17ea2e242038cab87be3e9a5fac45b0d4635c49238bf498d3184c2dc83b1073632ac2438d4103b231e42448c691ae353ec2598fa89a8316e43a38baf1ba6350446e86330cd23c0a6a0c5b9027e065c3fa800107c603746a5802709ee145c8ae4cab8c26301c63c854d145931e62dc839b03b23eac634d4091712309e01a925c980f0ec41cd852103b212fc5164bff810e42649309250876302341cd804b0f6a3e3c1d84ba392522d5e71291971c792ce6a5e8a95129916e6552804b073616e4b0f86c91be1180e80f9057067516e609f84f7011a0e6c3e686ed0e521b1c2dc8761220a20ac12291cf0c0520ae376901f20ae5a92301d04d2de116e604687cd0dda1ca436086c70096206c1d4813f03ea2ea49cf8ae112b2382a025c1bb011a0e6c09f8641000e16e4301804b10561162025cb390c82180c2dc81bb011a18f4321804b00162c9a025d369000e01d4023804d0096286c152927b19022a647ce4b39827e190430185b903760234003839b105702ec93c849d26ae292c49d4603804e16e6157813f0c8216e422c81bb011a190c4158603223a5bc2415c2a50c82001c31e8643050e0d347729427189228f4756434d8f9a0d3463c4603827e19040dd808d000e18f42a68cab0ee23f322dcc13f043202ec8c141bb905606ec30185b909761142301c6031d2e131a301d1cb03770e6cb0f84c6830747d492d408d873602340dd81830c062aae3e685f70bfa17924fdcc312b4d180e1cd81bb03060ec6b0f8285827e13da0ead5372915060e38e83b10736060c0ea89fa83070ec462e818303aa1edcb7841838762060c0eac54d23a9060e09f83b1016a02f42d6860118ba02341cd8603050a2aac3db962d03060752555c1f12ee1180e09f83b1192a11648e685ad0c0217442e985cf203e180c410d05f2965180e141808c837702341d8839b027e190c31e86030eee1dac3af89fb08b23254415898115565934ad587b30b9e20840dd941103e60e9c1478c2703aa262c5e88bff06361faa555c6c1139527ee05d8c3120a2569a301c13f0c06086405d8c312305180e04682210c0520ae4fd92008c0704fc1d8839b192a116431e8643011a41e44c082af0c0617dc603854d1ebe546c13b8283054a20ac76b8f9128663ee47d889471b2120ae4158fe91e2a3f3c7f0830f091e39144a393a490570c341858f471dda3ad46c78e6f056e251c4954603873641e44c0813f0762325422c863d0c86593462e85d3054a0e647af82fb02461c0c17b408d811a0abc1d8901b0c051ed63d096828c0702341cd91f501760ec430187b5114616c4ba082cc8f6b02341cd8787039643d405d8ba3076204fc3a38b3908b2325487c882a8c070a8c046c5b1011a45ec74b408da2f60ec48b6800f0c06583c04646038736180c3c0c1fb1555180e1d891f70e160e6c0ec87610eda1ddc0fa86672b0e4072046c39b011a1f3430187a90f621ed4374911b0f01180e1cd807916ae0ec409f80a7292502361cd807916ae0ec409f8603011a173c24194de974747748e685af1c612bd63b687610f1236a24fdd4751ca5114605e83b6876319043e7839b08a231a42fd854d0762270a228caf513f6477422849fb9f823a5a228c45118622e8a228c003027e27ec22892830a4d2e8e1cd802520622e8c9b989fb0c820e6c001813f08a229c6b0c94c893f72bd41cd8d410a9a47742d889c313f6413473849fb87362bd432a8d410a9a47744fd8a710b6219043e7881b0c0e59b42e8842d175e2a4687c82b294e316c432087cf2682585c8188bcd152247e49d9802492a7254c21f8a709a83195432087cf10360e6c3c387852de216b488290d70ba22f0c2164af59a82472c57a4d418c820e6ca64961522f52bd68bd89c38502270a0c1c1f903062bd2631c0032336152e03d802483af585cb0e413f8a96075c8798c6303ae04fc3e8854b07365bc43c2961d18d216b48264d039b060762631c13f0a96318cb7842d9927e276c51b82d91469318e8ff8c6303ae04fc2c087d10a96340c40d839b20ba02f40ea878521ae07e49398735085a0f141e1901d204a13ca681c1d70a9643ca0c2c787030a1e12631d1ff08a604fc2a59190989b0d640d4835e849b) (q (ReplayFast.packedGroup 6 0x1094139828104fe16e44af87bd1272004c09e88f1274a331c20c86bd011524e60ff925d028e3324a2489388f7b061401787bd028e40e462447bd92be04f49d286bd198e1ef2212c1ff114600bc15580b5037a06c411182af030a03ac4af8a07097e27dc3699655274a453c9cd83730e3211ec47887eb15321e247d981530836108c21285391465281e1588a990fd23ab24fbc7a10f521ec41d749d9839612e49eb936c830b2bc4051908913e6289c0c287af0f4e0eac155878313b2281c4af82af144627dc49f4a23997a30041838c4693ef0e9c1d593851446314c3a88c4e93b30aac15180a3211227cc5138185075228a44fb89d9067e3a5482f49d993b2281e5f38bb9060e2f024ecc22b13b230145f583e3184609fc55f49d984561ebc3d38783140e27643aa8757186e001c6664a079896305c1f18c2304fe2b1a4ecc9d9060e2ed24ecc28f074e0eac4ec49f794520a8c051908913e6061414787af074e1e9c1d5970505561e0c4fb8bbd186e305c5cc8beb0eaa276615b836313b127de151828f074e0ea45038be717722e4c5e0831b06c61d544fb4a0785460a3c1d48adf06362a0415b8bb5173a1d545034adf80ee0c345f84a8187520eac4e44a29814642244f9822b144e06146008a292e0a0aac61582ff188d28a65eb83a9196a0f8c56f802701fa09fc6518c2b1d2a28a2513c7b90f4e0c7c4f8c2af0d150c7e1c8828f04520ea46188a27279e00920c2c7b90f4e473c15781850d1647344e1418585460aac8e789f105020c7c4f882af05561e9c25f871d0da6061404693d715012bd6155831e93e30abc15182ab15fa278c57a83a920b60a3c1d383ab163e2c945f58c2d18662e644f88bbc964b0ea41d58a9905fe2ee258fc3a90756305c54c8bc095fb473c147822926e20a1a4e7c3a70756273a57ac0bb21452bbeb6a859a85630ac47c68f870ea23e2a53cc293058e1ec4110921a948b324419e80b9289d285e1d381ed03f2061c7fd48c98046232231cc5b30c7242324cec0cd16fd25de3eb91c886133bcc70983091e5924f60c38ce10701237e058835e91ab064424142cfa71e027c16748cb95f64582460d19504210d361a6864486af189ca5083572d26046480a484ba27616c461882dc8a7711ac29d933290934a044604845a94a09a41338d6490734b1451546ff845252f2308c4e9145d0e469a989c2863f12fc001807d017603ac64f82b2863b16c4ba042e384ee5d0216fc4a922d10b76304919b00490aee9da8336846f1bb47c7419d8e4e469203bc077055a0aac1508f7b1b963bec7668615033a350c00d80e727261fbc3fb88d111be2f8c890937b1d260ad42938f78833b01dc1568f7b05423b3430a82ab1b963bec6188f7905be4dec74988d72c6a2344637407780ee372c0ce8f791f823bec1518ecd04ee3a4c15b85b1186200c44ed8d4307223d944a381671c5506767b483911eca01dc6e5819d1ede0f8c1ef83d51a863dd47b9804d27561bfa0cec07713de372a03bc19d05ba350c06e8077044630c47bc93591ede0f541d88f7280ef30c47bc802b227601dc7b7419d85ba350c6188f7907223d940ce82691df5067616e8d4318623de47b483911eca304c6078839108a09d41718efb1d26210c424884b0b8e209c3fa88d511be08dc11c85d505720aec18e831f1d9a0a947bd859f0cd24dec00085f10c22066c0ce484585ba009c6a142e398623de41c88f6504ea3bec7498aef05c63b3433482a51ef520e601d82dd1a8630c47bc802b01463da41c88f6518224d4c7b783df1eea20e408080f90dfe266c10181f72d86071a41ccf6907223d9496b86ff861638aa0cec19d0dfe232a3f8c78f217e1ad2302c267007a2bbc15b85d514f2210a16ec3911eca0b741528f7b1df6039c13387f11ede0f8c7bc85b110723a4c13b89270c0920e616e82a51ef61fc47b783e31ef216c41c88f6500b608a401283d71ee61744300968f15491fc677d8f6907223d943f88f7902ce289c71547f187223d9413380e70cd20b8c42487f50002067c41c42dd81460b747b7899d05650b76766801b127a4e4c3f8884507223d941f18f791df6099c57782dd1d260ad4293c2770a4d25569a980249073131c25e8e2a8c0b0f5c30285d11ee50e460ca8d4307223de4140913b1ede0f5c41c4391832a350c1f18390912b0a048b648399ee61fce2d8828123bd0e469a98f6e80ef0f5403b8f72829324b4023800b029206f425740ad810a20e43f988db12ee02b41c893c68fbf1784143806f0056163c2ca88950fbe286c3818015242654f244ac5950b1e0a1c01596f72daa2374b528a1b0bb22254a9e48dd8006280a46cc27f0161220e00194bd0fbe139c52247df8006285a2f3cfd923cd019605f808b04b218d454a8a3d054a0a8c04586352cde102c3de8c6b0bce40dc6ce902b1bf201ac03290b08bcf09ac2f385ed1b3e362483e8ce48c6b344c75f460d92324fb4ae545e38b5a1c7425b8af50bc516e609f81cb0f0e1c8457384bf13163b42259cfb3002a220a1d7c1f509824a1c0ed40eb8b72012c04680eb1f8e18d41d7448981da256a1d7c5b9011a012c0dd80eb1f322c946198fc70736065c6ed802307be3edc24480dd043200043fb887507c60ebc6aa8487004e49e407c81c68913012c0dd85b901d63e640468fc707c635541ea8fa30763) (ReplayFast.packedGroup 6 0x4e1c732891d081659bc702409593de025473e8041033633f204ac09500822d842d891cd1cba270c15180431cde1a1c15d85d1082240d43038b750e26009215dd1cd1cba01041708cfc833b388c15d8259008233f412e826b04ce381473e8e3d0ba6067215dc2bb055e36ba170c3d71cc90aee15d804119fa388c073892685770e440d2ce7d008233f49a9819b87c63972021c3e107be33f46188e7c808330c473e895f1c4630c473e802704fe09d41118e3d136e39940268b27008239bc33783df0fbe39741e784c7090e220a020c02704fe09d46188e23044626dc732804d164e037473e8e050b8e38f412c802b16be2c4407e810101f20b446d782bb0cd219b473f82a5055a383472787dd056e271c4b685d516ee066c0d280430082244451942bb804e09d413f8c311c46088c4db8e65009a2c9c06e8e7d1c0a171c71e82590576383415b82e1068228ec42142bb804e09fc13a8223136e39940268b27020203f471e802b0542393c3ee8a032bb649fc15d49b7986239f41ea93591cb9257e0018b27009a39941ea802d1cb9257613a80268c0b0abc15282771c4636bc7068e0501ce0214302490d8fae5aaa32ec65d1fb1242e13f83912232190425a82ad054a508448592fd2b05242e30f94209103538c5c7804700922eea415c229051e077c027805317751ef6b2484f48e8b1a4432a8af68ddf1bbc73145b9a17e2fa4a5e44c5855a3f8a228c5b300ae17741e784d9079a41ec38c88ef0b361a843528bad0cc2274a212c4bf015e01f409f8cc6866b1a8c44042f183fe0ce466d42b195e610b20e5c15f0669024e7788f1f06063bf202cc41b0446016415182af055600bc09e81cb012610944ec807d25124d8422887450b72331c5358a2c8127072c20d813d04e6088c15182af05563bbc166809312ba2a5c66341cb883604f4139822300b20a8c15782ab005e072c2128ce923c23bbc178890b059a024c15881f9098a416c36190f7195a1ef20e5c41b027a09fcb82822322b6061401780b5207247447da413d827a00bc5b184bf121904f6075813d121a0a8c15595832d1626f487f413d921a472c0e5813d055600bc77e8f1926c637c455296e7105644fc516490d827a0aac4af8efd1e3e24341818ef0921b106c11182a3055600bc48689b7023e106c01792cd05f656cc05a8ad292bf00bc4af928912be0abc15589bd2c3e50d24dec11f083600bc4de92cd05f616fc05a95b2937b106c11182a3055600bc4dbd435036202d4670913f2496286a4afc2ab027a0ee24a7c1cb0f0d1d1650b8380827b04f48ad80eb14710ac60de81cb005e44fc9348f66827b016421282b122b600bc20d82a30e8e06140de88f1027a44fc3a286d2827b0a1c7b3813d12731c7436948f1830a052459347459052595416486038d421302158c74708360a8c02c8425254e088c15782ab005e251c13b8603136e072c55282b08c074a9c8f0915b03960ac450184a988a647aa20dd1cf00b20abc155904d0b26106c830915b03961e1c1aa8b1b0562253c68b441ba09a163c89d91cf05460abc155802f083612a4a98860311e21d1489f94351e0d23c60c2802f0f521ed4199838322b6072c0d881bd016a44fc96d973b26c23194ac189048c0712a4a98841b227645ec01380590546180c3d882cd084a5532301d01f1d0912a620d917b239e0aac3768f8f0e8a12e425486031d091d16017928916b20dca20dc41b201a106c1af86ed227645ec013805905460aac0178e85039606f493486e51ece10942b2c459192a52fa254d13b22f6009c15182ab227e26dc27389e7173d106e1af86ed209a164c2c8858f239e0a8c15782ab030a00bc944807d229e4d845ac939b1bee072c0d881bd2d16046c0fe89170f0e4784164916b0e8a32221dccd1705fe0c3403b4347850e1ad45cf405980b216c41c8904c80b3456c05a81bd0362106c02c82af030a00bc99b8373068e009c89d904d004a163c805434780b200bc20d915b016a0abc99b83732c3a1a3425480eb037a072c155818520be0d1c1dc913f024207f43698cc50562317c5728a851f5e3f1427d8fbe868f06141438149068d12a68ad80b5037a06c420d8059055e00bc3e984a9266e448cb5f868b21120dcc8dd84bf004a310c8a744a9805e26f220dc2af2e0a4cdc3468059005e456c05a841b227e32441ac835509d653d49a0441b837a06c41579705266e58743468185005e453c414939b023611b43e996bf03ea106c478446d86b20d7c1398df680b311b4b82811f05460aac0c2802f22964a240d881bd016a338481c856514b601648448fb488db047c0c2944b229606c40de80b5077215940124059823e0a8c15782ab030a00bcb82868d2c3a4cdc944914b016a33841dc907f20724bf4646906b00b20bec2368cc90b2e164c1a9844f01de15fc8b84425884a24e4451833f023e0a8c15782ab030a00bc0979289097e12a48a5961f016a338481c895f06a64fb452f89df0f821adc5fc93a89273109408f82a3055e0aac8a580eb039633841dc882b2b363ab43c382b112bd246e4c2952112351ef68a5835902361672212c9d911460abc1558185005e456c0d881bd016a422421281fd1052073c00b8565097e587c81c815f12be2a641588281189a13ac73a4425a1120a8c155968b016a06f40d888a304460abc0c2802f03fe)))) (q (q (ReplayFast.packedGroup 6 0x1bca102c20503e60ea460b8c3f009a4b5c5a0830117e224241878c52864308cc2f0828f04520eac1438025223e228a18fc2330456065418f83e315710c7e0ca8365063e0ab419043658f721e9c11985e10d160a3c15b85c70456168c1d383a90756447c4e787eb05ce0d945568ae9157e4f4c8be436584660f8c11543218466178415985b7152630d218fc38b074e0acc4c0958285d31fd45978305172d08ce115823305d20c7c1908bab05462c741d583a7271a326462582a519820d943a38dab17fd0d9611982e9063e0c841d3958318950c8619082a30fb60eac1478229040a11341c8915086432e7419087db056620ec9e4888286430e9c05189f3107602ec6dc431f85d208cc5ee8b9317820c7c9e4874e863f2f041d38db905d70a8c3c042e984660e9c175831f05d22f041b28be085d30c8418f82eb074e0ba41b28cc085d30ba44418b5b061630ca441c3a706cb0abc579432185d608cc6258c4f05d20abc3ed8365163d0c7e0c282332792220c18f8c4b17e20ba43ed8321182d0c7e147823311060adc9e483a707560c7c602836386c6274218fc18507561f6c18f915091074f245ee8bc10e9f2ee417482ff17790bae14482330c5a0bac0c282b285d718b414482330e9e0ba46258b5505d6028c4f9830518091d3e316828904661d3c17580a313e61fd45a08c1706022fc23fac28f056e1fd459d830517d51fd614783a907560c2c4e4831b166d1d3e5ee8b33177a30c40b38abc85d70acc119c22b051e08a43a7823305d616c417482ab0fb60ab415087f5138647e4012483b85d22e5c1908b988feb0ba41d483ab15322c1c59d8b99186604e4099894886cb0a3c114820507221132190c28f07520eac12d831b0fd6270c4d342eb84662ccc3a7832105d62ee2190d3cd17ce0c3c1748bbc85d70ba41808bbc85d30a049e84233851e06143a782e915fe0ab45f085b1223a09649e48bb92e0a2ef418d82a1172630c455e803d046608ac2d38615064202141f089c300462a7c3dc830317ce220c1b282eb17ad08ce119912085d306143ed93c9051e0ea41d585b1055a5c1488e8c310542270c3f587f50a960ba418d8b97157e0adc073892a85d30a3c5f58b9905d22b0a3fac28f27ca2c0a3edcc31223d0ba617481768e9f08ac3a7802317ba0a3c1d382ad054233045d585a717c620ec46887f511ae25cc9ae93c68e9f0aac58e454b851e4f84605439f8006152a1b2c61500464f54243920485d70a3c15e83a7073e0ea44fa836505d6422c3ed874f11392bf626983f68f5f15e425b87af09dd2bce1c587811b711ebe4dc8417008215e425b84d309b613641e08af317a650c438e80af29ca130422c87610a9e5a542d9961c815f12dc0578bd30f5e03ac9ff4af3a37a5002568c4d315a12bc689d8980958f2b7456386c5098d2b7e05d884321bd2b7625d85c0958f1c84aab4a8da69e003ca324a89a09a0aca542c41b017650d2540c4b71bd911b601a8721097e27dc236444d889a427c71a42e399e60f941714a5f9cee09ac67b4a5ba6a638fa21bc4372915291e3e58179151928ee65094e09453129c27b4a27a29650d408d87e891df166c88288ef0f0908ce83b82329447288c2ac855109ee4fec3e687692e01288e25b8a590eda1d849fd81f4942f0614a0c499d933a471a0a4c1850291281e2d390c893df14ac69e4927874e49521bec7af06f9220e9ef89268acf06142b3452f8fa2220a10ac52f0429279e3eb8d6093bf1ec46c340d381a658f23adc18f0eb5140e31f850292c700244b149b5a7f626d24eccb231ce5271e1c58a46937f0cb44df47178b5a1c5a4dec7b118a126de2d68b4892bf0e9cb334957a05e2d9a1bec6ad06f91bbe2cb86ee924f2b7488a491da03a58e21e2c29705da1b641778299044608841518d1d24fe41ac99783c511f92446364963890cf04fc43348838e6e5312433c219017603ac13f9182908749e49ad47df990a005a28bc5ff0c82145c390947c8ae719042b9469187221a421e2c2232bc6166c1e281a88ae702343e78b0c842b08542b947bdac3a1f3c3bf86c505151c4e227868c8cdf122c67a466d81620d52335c5030c89188e825859b048a0be20d1c1a31b9a375c0cf8e368c0b31f43de45d5a6664e34b4e459f99220d62244c0cd15110f3e06692fa85c733e41ef8cee85c31d8c3b78956857738fc1ef8e4a841328d43e18a3880872c9c143401b803639bc9a980431cb902563358488808310444dc401ba6a6397400d804119fa02541708e04812b4d4c72e804119fa0f8c73e85b104520b8c00d82bb07ae39942e894a10c022cb438882a1012a1eac31195f7082e2564ab186b107920a44ae54095803616c43008723012a17947278b6105c61c4471e82092d26046417f807685c738341718e0526a639740208cfd1c460adc1eb8e65147a276a171c04119fa4d4c72e801b05c30f8c73e81a58b620b8a0cdc4111bbd025600d9353000e010467e8e231c7a099c0d286051359006e332804119fa067473f8e23012a36bc00d80e7033639f4346859f07ba39941f18e5d185e219c734419b9c4602546d7804119fa039c9a989c30336249a15dc3d70fe639920cdd353138616c4711804119fa09741338e051a4e38f204ac9ef033a39fc04a8e691c46010467e86651cba169c86482a311ae3834468908307ae) (q (ReplayFast.packedGroup 6 0x24641508361106a345215bc2591a6644ec6948265006a50dc15d8d3506ca36c48a1886d10e221bc47088db056e022669985a11a02171c34b80891a2a0a8474387530d7e17ac319436585562a1468642bb9a52123c15bd25d1a5d099669b82651d1d0a3614b8016828f09cc5bd8226812702bc01780590126051c03e81bd03f909e632a92f71bd108d652d823519da09e472583d51c8200ac026814300e909e613c8235875a050c02d83d707c60f847208e4b1c8a1744a5087f30b6238b411a8025165a18047088a99258a32cc2748456846b02bc2d887f30ba209dc0d294ad0f1e299c8cd9065152a1a1c26c91e306ae208a0a1d3531c7e0aec7258f3d015e0aec72581431c9a384433482b700364d4c71f85a7000600ac01382590446236413a8e2d1bfa1bf450185c7063217c446788d311a2209c46d828d046a281c70482b51c860a749c642bb857630c467693531c7e000c1eb81a51c82174439394a11c5a5a9455242bb8b620d9215bc5bb056e0aec7258365986233b49a98e3f00060f5c30085d11c810aee9a98e3f1e7a0adc00181431c9a278c7168e110cd24dfa15bc0030286393415d82211c221c747258669056e33b44f18b1700de38b450186ed24365a3cb52801501660324a3281ef05660b3c6c642bb8b7647e4676953f056f4d4c1f18e3e82874d4c0a182bb056e391215dc1431c7e1a0c72582bb07aa390215dc1430d06392c71f8f3d0286000c1d842b79c7e0f8415d83d319da0e449af8e40828738fc0a18e4507c20aec13ccc3119d9050e71f8e110286390c15b8365074e114c71a9151207a4b144a8824116fa09e4274905f1c590e9e71f8c31004e1124725806f000e38b41ea8df1113239021b2c44f08b2102c06e82a501fa38246d2938700462d3a15bc1431c8638fc7088ced06ca113c20582a51c124e1c443883d10d60f8c15b8e4b034a37f21b2cced1c7e0d942da83e307ae392c72085d107ee13a48c943659c22114c8a88363854a47820a1ce3f028633b41b283a706c6114a1d3c61d0b6a330c9d188fc86cb113c1b1c41106c5050e71f8143089e10446188364828702bc0a18e3f074e30c401381012bde01bc7258bfb131e38b46f883d5213639021d3ce1108a638d48a8841304ea403a0a1c0fd2076050c509845887031d64209853d089d0d9672083d51c950d8e1eb8e4086431bb464296a506720bb4311431fa6a63ed218dc291211e1eac0c942eb85222952174c641030504de1a78136853b0a6414b8a1a84670a441c081f91091064e148829d070e062c1108233002d063e057818f0b7e0e2c0c987a30f62267c159418f8b7e0e2c7e08031015e1eac0c98387031e062c0f683830f461ec400b823313fa0a046424233847e3d9a0c9c2910532577a084c09300624cbc06780f703fe07c40fc8109032608cc00185c10e4244e468f87e0846704240188093265e07fc0fc819301760a8c15580f501ee2b74119428f8a5a187c7f14233912a1c8489c932b1b7213f2084c0af0062225407a80f70162089c89d858f021108ae3d08c1c8213033c24b4093815e00c4997811f01ea03dc06481f10126042405882270b1e26741aa88df0dda2912084c0af012616ec236409385462bd404980cd00624cbc08f80cb01ea033c07b80c903fe0aac7af80bb00fa08ac0848233050d04260668108846703dc07a82ab019a0a8c018932f023e07e41c080bb03fe032406780cb1ebe01f411582330b62000c8d486008467163c88e82870ba24d4c6dc8b9a845702bcba7822b06e6245c83a858f21ce3122115c0030f4227743f04093854600c4997811f15ea0aac1dc8092840b3c147a3830f1c3107ee79385a71ea107ce05788d9050d066e32b9444830b292422c4109800625aa057d353046604241158185021208145998109045608cc1ef8bd10bc22f2402692d70056009c0f98bbd03f60ea492e905f04463a5485184bf10ce2c3c9f9819b144a5d140578a6f17ad081608481f3177a08149e683011771081608481f3177a0c3c5f341f3832a0424119822b030b0f8c55e4109846617841158109014606144f981f3032a0aac1f18c35157e0c1455841f383e60424051818513e60a8c11985e10f721e9c1d483ab05560abc34587eb05d20a3c60b831b17e107ce08480a3030a27cc151823300060aac15782e905d5042618f8321074e081415287b90f4e08cc2f0868b03f60a841758109093a36e2084c233063e081415287b90f4e1784345832105420bac08483a70af207cc8da8af285d70ea460b8c4f0cd2280a0f9c2330bc20e9c3d381f303f60eac17596c301d6424c7e68bf7053d0c861d58205054a1ee43d382330bc20c8218fc195063d0c863459150863f0ea41ac83ab074e08149c68233051e097c2e3822b0b461bec15283e315d22b5c3348a07245a17c2102c20500060c7c11985e1051e0ea41908a0320be19a474a93cd06c60ab41b282b7173a0bfc5cb436587520eac1a089c886c70a3c1d483ab1762152c15b89c88643081406e831f04660a3c12f8b99160e0c841568ab318650c8614782b7074e0eac60b832127920d8c5f54321982e2c1c0f981fb07562cec0e8819f12d9081618f8321046608ac10283d507520eac5938a99009a307a102c2330bc21ee43d3868b063e0c8411583a703e607ec1ea82ad0c8208142df87811d9e) (ReplayFast.packedGroup 6 0x227c635878f13a6058c1e282ed216e02848db40e9815e1bb41a980cf00b603f4080816b0fc6053436c8c030672240c98d884305ca28c46dc90ef1431037e376921f1cd60ecc27782e32c12136caf140a9815e454451a821d015210cc2758a2b145a033caf785b502720c9c61882af293502a68a88a35012602a406784492bde16d427591590166285c6188bb3055e39b2054d15113b6024c27480a8815b02bc76d40a99456031c1d28a2f02aa5a641de81dd2db62234445889306a6176448388a911625144266878d0f26116c0548a3909d6116c10e8a2d0a6a11744bc8a31017614fc0c4916b1aba074a054c1551456158c43384eb12f201f45d98a2d041a27bc72f881d146215e40ba91b122d5024e4d4896a810b04bcb6e40818c8259140c289d6807b02bc333845f050d007e11985be803314742964005a71a3182000c259004e0064040801f004600f4042800104be0014156847d0cd2429c1508cfe800b0064000825f0102168c042803d003e008c12c83d1000a11f43349143216a5074436887110de429c2c58d09112e238446d8cff041e18cc31a8757239e4d3c58a8ce7001e12ac6858c3b08cd001600c800104be02042d18085007a007c0518259286e0a948bc836519fd0006042803d003e02041d6801904b2343c12d9185012600046888007054a42041d689a9000d00061e88d0f014609648a1886d10ea209c3fb80a90c6a473c9a78cf9231e003c5668001000a0b5416d90b5060a162469f823b06324162054d14310de236c43a87f710da209c011825906224314892830719f20b6c16b85891a7e44740548593000a418418c823a812700640428d0f007a007c04082ad08fa450c43688d117c60a8469040858032099c8c280850c6a096489b4085803209ac12e8081003e00f407380851c06024c18883d08127008c1568ebd228621d43fb939305423a0a042c02304b200d4a1b91cf1d7a18d48a188750fee4e4c0008e83032e0a841e8830714d23a4201ec0810032096401e826704d609748c280851c0600d48e78635091e497475b4085875a04bc24d91d7011218d201ec081003200f4687825b230a021467c849b092218d40448d92810b096401a91cf0c6a123c92e8d92807b020400c825904d2097c8c2803d19ce00d48e78635091e4974685403d8936124431a80891a15007e040801904b200f400f809304be0214669849b00624d3c31a4093803e020401e8487003209646718031269e18d4049849b19f1007e00f808180320964040826b04ba44ec758408180320964040825f2276341a040c259227635d201ec01904b2007c04083d1007a02146718cf9239e18d454290c0810b006404083d104b2097c6698ce7055e106c151847d000602ec3348fd32bb5020600c808104be0aac66940818556338a01ec01f0032096401e8ce3055e00c423e934f0c6a0a8c3a98a091a4100f600f80190b46097cb9c8cd310de0abc46d82a308fa2a8c67f401f803209646da826b04ba0abc01882ab1d523af49a782a30c6a3a0c3a983070c2a3a445428d591c05006612c801922763a24079801f1b8e0abc15582a300623d547438ecb269e18541328a650ea62a146ac8a6c803f03cc00c825901be461489d8e89010208b4743803d1eaa50dc57882a514da3b2c0cf8085003e25cc46487ef0b0a23448a983612b0500f61168e87003203cc746803d04b244ec7448081003e169c8a1886d10ea21c443788270fee238446d80ad04c229b401a911d239e164c1328753224a18cc18385890b16183c77c86bf20c2047c3e383190476098c07487ec84c71fdc541800084c3067cba6422d81e63a3400c825922763a2404082ad1eaa450c43788db10ea1fdc43688d10b4e00f45ed8bdf003e0a8476590d1106a185489090a7278e2a741b0872f057a08b43e1810f2116209434d869505f63be2107c753224a18cc2c585eb0d7d03ce00c825922760f8c74440898d463952040c4870032037c8c280f314da126c248826501020222079c01904b200d48e78265091e497404440df84da098474640899d163d2a00cc2591a0234cc1319185227634a40448d37239e29b400c8487092234bc040c6a30b8100666998259011234dc9a780311b62473c536913b1a52168c00c83a71a69006669982591a02022469b934f006236c400c91cf14da44ec69485a3228621b443a886f11a21fdc46d80811d0e0a8468a8949106a429c8909393278e037c10781a10e5e451c06187fa8103096489d8d29228621d43fb886d104e21bc9a78019001e168c2e3819f015a2b340008213000a02041828d2320b20c6411d82b70c1e0afc420880107be03ca15bd0b507be48845a6408984b234cc89d8d290d660adc536849b0112003c0188db1075234d48a182bb10de162c34a86990d2e236c6918d2f05f60d8441a8d151582449474343a99a661acc15b8a6d011200c46d88259227634a424d85a3074f0ab41528e871a2a067c1b2c08511910aee69986b3056e29b404480311b620964680913b1a52126c2e39143057621b2044c259227634a411385b71a6a022466a82a30556345474387531411022612c8d011a66089c2db8d35227634a424d85c7228621b404482bb8a02345415083111d0d022612c82270b6e34d489d8d29228621b443888e110de236c0448d2f0b161a648928d231d0e))) (q (ReplayFast.packedGroup 6 0x82451991e10aee0a4445d8db91012038419f8c8f145d02a602f82a323f5020e4d68e35127e02bc02f96bf00d628e431d863f1bc6592431686572c2210bc3e98001004e084c04180a906aa092490a93c32d261e943c4958314624ae451984eb0af228b49008b6a815302bcb5f863b0c7e59243e9865714860abc88e82ad0f1220bc9ec408380be5afc4bc8a390c7618fc6f1872b0c5a195cb08842f0c3e4e9c09980831465024e04980a90f9e190434540a9812628dc71a805f2492009c06695a71b72326c8fd89ad146a038405486c10d8e28841aa40a980be47ec92480cd2b4e36e407080c7015103861508844818f0334ad380af23f60a943e6871519121da40488737253e47ac2739017089d02a615282a10f0d024e51b805f0cb6197c73d914500be197c32d8e7b067e195c3d5891d1b4638d4013852107160e6c0488a330a2625e2048c5792205021e818974a810b0fb490b4081832e01f40998ae50da6006a02fc0af010a02048a8805f146e024c07789db146a28e4043813f0fa225e410680a9145e139451681350122031c0f181e702a627e437b81f50e561cdc39c8a31143236e429581ab102e204c47d92ad067e1aec8ed40c78126017c0408a3722a2276c51a8087010a28e40548a2f012204fc4bc84e5145a04d410683a501c228c42af817b1be24aca048c21d0572031c0a58a2b13f2112404885b481c302bc049805f01de020451b9151146a021451c8087015228bc09f8979041a1f444ed83a50a7a1cdc49984e503ea112451686f709aa28ac09a905f028a158c0638175256502a62f4813f12f208343e38df101c1021e057805f010245446f88b31146628dc51a87c713b619340428a3901264c8443393970bd2535c42c945f25ea07544bc88b713f21b7c36e8a2f0d661ae4099910b2196499ca2a861500b6079446f86ff058502160408a35010a28cc3a3805f146e37c487193210bd20752042c08122a20214224842f00be28dc3e087470126276c51a8a2b0c9a17a40638a3b145e021c4bc80bb1be2438c38288ff10d2103c1dd84e5145a1b4c38481390036016cb128e591f49021e0409151010a10bc4ed805f146e11245158a3b145e1394043408580be28dc04289790152021e3a3805f0da6021a070d3e3215631fc51540a9841a1f043a38df121c604cc9d48a40810b017c0408a3722a228d42f487c10e8e024c05d8843020e37c402d90e30e1205cc0428a2c810f1d1c02f90e31be228dc3e081972b9e08340998a3300364ea4520807c8103000c05480e114661f2402f893f0426276c0618081090e024c12c8069264a10fca5c930d117622dc43d88fb2216222407489790ae628e40798df1266248cc010814f02a2060487187970dbe1c1409882c3243a20b443b88730fce5ce404383e724b20efa098ca9d2e3503ce3e4813681d3000c05480e114661f2449f93251176202421f80690aba084c4ed80c3074a03a45178155033205aa074c197000602a40708a3300be24fc21f8069261a27e404980ef0dee018c2378eba81c3276c04080a90126017c07787d70d2210bc2238a2b1476290206fc641266e018a054c05f146d020607080811472000c02f8069146e276c51690e30f8237c436981390e1205bc998801b0bc22014519962527364b5c44496410db6022cb848a2a8103024c02f80ef0c821f3c1c8868a80c702bc32087cf2ec21a2a02fc05f13b6024c03180811465020e27580af145a01f492b86bd033902062ff96411456000c49f84eb0105018e02f8003127e018c4bc80930ada10fc03494eb010228e2031c05f000602a4519893f012615cc51c87c513b6037c95089f900c602bc001893f042e5cb42ff87d302aa4b4c9198a2b067e1954642872926821e2402182452429037e2b9972d0bfe1f4c51685c902721af410a88bb101222844e2849f13f2116c1a9872909de0d4ca5e93ed2cde114432a93408153017c001893f012617fc4ed964109d628ac041ca2d130e184202fc9db146a02a451987cb00be1f845158083145a522445d88b71012228444489c524b248644fc83ed0776037c51c85c9071e517450c845b27da485c46340df815228cc0418a2d146a1f2c02f87e1291222ec40489c513f2024c1a98a2b13b622dc444921907762cc40758979118228641cb8739204e4b4c51794bd15c24de4a0f408380be28ac0548a3514661f2c59889db09ce4b4c517406389ce28ba02fca35015228cc3e591511662276c32680dd0126033c06f9321291222e488380e90bc217dc2fe89fb246e25e4316813301e628e430f846f29d606bc0d5813100be018c041943e81e71f3436485e508720e2c5ae8a3081d31f2c06780e900b62cc41118a9309ce28bc0aa933b19b22a94187812f02660c2c37695e312f24e7c6588a39017632e44dd85210e5a4b2a074d5a712f2515c4fc83530dda32141439353144e09148e2889e81bf28b48a880cf146a02a451987cb01264c84a4488bb1172202488389c513f20d4c37680e901be17f44fd8c3112f2084450c80f30166513c6c683fd064103ce64280f30442005a079c00f05da0dca074c35300fa357410c95a70fc61b6206fc0af012602a45198a2d22a24c8451a87cb291222ec40489c513f20d4c3768c851172441c45b885f0272033c59880df01d2569c14389790442084450c935315f6) (q (ReplayFast.packedGroup 6 0x3f7c0ec4137815e2a9402f87d908aa066c8f0829111ee443c5d1413180be5aa40748065021e08f45528241047e03cc07584eb026208849398c9508b2017c7c194332b06226c148924a8263017c032810f047a2a9408780e900be5aa4032827705560a8415691e108aa214ca53895a821f03cc074805f01d65aa40cb8065258a0a1c6be894b044219141759583026249cc09b8487027a17dc275889b11c64d4c2299041201240845cd82ab0542043c1878912827b04dc032822100be04c493980eb1afa0bacac1894b01d2191496280f32d5237c40878d451f1602542298f82821f088496296a905560a84b6e82cd1ece066c820810f1daa3a6c6ea8d4d02ee3eda09bc05f00ca03ac6be822105d6560c4a580e90c8a04dc6f886d315ca033c6ab8fcb1d460aac1508ddd1ece3b740878176826f0194263813100be03ac6be822105d6560c4a58287258a03a4b5489cb11c6114c5cd82ab05424a9c1668f67209e13440c684cf154a214a098c05f00ca03ac6be822105d6560c4a5828701e600440098a1b05ea3d9c150892902621c74067413180be01940758d7d04420bacac1894b0022286c00982f501e63d9c1508929054620ba079c0e900be03acb54806501e64b141438d7d12960884175958302620a4c1508a1b259a04dc00980d52736020cb9087b10f5654a4b62942a826f41fc26388e308a62e6a067cdf1019d04c602f89470596594449c40f3815e017c03280e901e604c411e823f01d6088c1108277098e3574041904726c2046c09b82332b0604f416292fb036a11ec6328aa5120904f61a38064826f02bc02f806501d25aa407981310442020c9b0823f24e63574823813d04ee088c12080eb0ad60ab40e682a101b2268409b862b17ee2efc0a541378b3604dc0828c19029737c44034137815e180c3694131815e08fc07596a90cc20b249bc8223044201646ae9573002e15ac15940f380ca017c11f96511f7a41fc89f866126f237ecb2f951f04464552074c0e900be019407580f30722131c6f886d315ca3f247cd83e31aad03ce0578ad90bfe59ccb969257148503a6032805f01d22b64b3984eb06c6113a074c05f0cae0194074821b0a9203cc9688221010503ce02f80e90a92086c32b8065017a020c155926881d3017c32b806501d202f404182a323c2478c51e844f03fe08ac34840e9a6a6017cb548065004a08f482f80e923c2113c62240e980be0194012823d20be03acb5482910542560c49a893e81c3243438940cf8da644ba051c0650722017c9a98287047a0ab415283468127005449040839ada4b1a032c0a3019e009c049806501061bec07089ac814703a4051805f23c2113a070c60901c103a60328e35170e03a415180830df6019471a80cf004e024c02f93c1135a2c8442240e980ca38d41558b86819f009c032805f0716033c71a80e9252624ba067c027019d03a602f80cd2b4e36e2067c0a300ca017c2278459019e4784ad382911b71028e049806501061bec02f8e35019a009ca9895a7136618240518f891b720a4451e80c7a6a603c2051c0651c6a017c10e8027019a0aac0814091834e56e2032c05f01061bec032809101464b148f094a9054a46e2051c657089e472486e906723365b02048c9ad0122019405180828123024404140a394661f3c51c8003127e17bc21f86b703a9019604186fb00be0194b2092c5171a279a032c027015e4d4c02f80c70c8226b43eb865701061beca98924301460004032966f15ca1b9407840c780be1f5c32b868b01061bec051c35f1095024e5db808281231beca984083935a024449f8083146e024471a85f30bf21f4c02f86570bc201ac049869d25de5a4c05180c71456238c062872701d228bc2738ae081d30fa443c81552db5031e05785f90be61f4c32b869d2d261bb48f090030e4e0d5a051c05f0fa6195c34e9693085e10d4b198a2b2da216e480b409380be024c217843516da28aa049c05f012238d432b8083146e17cc8af82910bf20a546f19693146259a4632872b207e1aac144806b0146024c0638a33004e2c6c3938d4b1a9e35342bc84fb1aa1031e50c817f042e4c9c45b885f2b060db2051c093147102460418c3100be031c04880a2818f02bc07480831862017c06680032b4e28dc051821d09d24734053871d09d63744516958b048d028e00180831862017c06695a712f2083451a80e90146024c51c8209146602a40798a19035a031a079c00300be482c33087e1035d03a604980031472020c618805f019a569c4bc82092af6404c9ad842f166228cc0548575117621444d680c724160a443d586610712063c1a582e52a55031e40a8a18815311bc51940938106024c0019565015e024c0418a3700be47ec64d82950ba616c45c84093946e020c02f8e350cae17e42f996171bc6409c14a915e810728dc0498083004e26b407480a9018e01f42ac80f313262634ae3813914bd03ce2ac813314be2a1cae396fe815302bc0498083135a03a4000802700be033410e85b509d6404cb37958b245602cc054959f058e000c02f82b500da33c4612816d135e13e42ab8133132a26644c685ed0a52365a074c0272d52017a063c083004e000c02f84e7018e02cc05487ab0cc2567c22787e12526539c28e82ab051d031e0418027135a017c0668003170e040c47e842f0416) (ReplayFast.packedGroup 6 0x64031893f13f2187c030833f12f20d64099815302da1e7c3d580d1073a286447b82e717e60392068c7ab00be1d0c9048e9f146203042af881e814728dc49f840d13f1018e00c897900c2019402f861f026608f44a5822302a234741ce8e8504690066032805f0cae05cc0c68193033214840518951047a018c5e5894b21023f9c0fc81ff01a2069c0d5863f033a587400c41ab815e148468e9469123245ac29687d70231069e05785f50bf61a1c4628d1d023251a20cec5fb0c7e2432051c199031a36e40b9805f0cae01941c880df06b202a402f80650cae088404180130722028a0ccc18d1b7205cc02f865700ca0e4411080df0106004c0cc83591d76028e48680750145066602f80650cae088404180150722037c1ce82231b7208f40ad894b21020a947f389ab13b251a4486961d128a246433a419380ca017c32b86910fae4a340b980a91d75063602f865700ca0a44904908103f209040c68b65055a063e1c8868c831b019402f829123c2113c3eb818103130e448dc41818c7618fc32b8291241242040fc82410b364f0c3548e7882f702bcb9685ff15b21f4c32b87290f12485412082a5210105ce057805f00ca05dc56c863b0c7e591cb9685ff0fa6195c0b987290f12485497d84b10482177c0fc81f101b238044b14179826e26620bbc0af15b218fcb9686570fa607d41488ff9048242020b9c05f00ca05cc139908082e7017c03282a515b105b6057806500be05b432b87d32e5a07d20b6c13707261d1c03280611af604cc0b68173073a08d403e915b056609cc7f38281229613ac090894508e614b433a417380c201940a8805e82db1c84030415184e6088c11082ea829702bc644413780ca017c51c814b072e04da0a5ca191472052c0a88169826227e20a8c9f900ca017c031809180ca017c11e81331be228d4048893f2782326c14482930f6205441c6817906ce218c42883128123019402f89511456158c11e8133041a0e340bc836101ca05340aa8a2f0dee321c48c84e307762e54446888b1012441c048415185ca29140388c9080c708f44a5865701be018c2fd8d1c827b0b9c0998153068204f46c08a3682970b9c1c68179041a04cc0a98341027a0c943c992de827b0b9c1c68857109e0c4a098c06500be0d4c376923901e60182087c0cd063503ce953823d14f2326a067c0af00be018406680650432033cad39207121e01c493c97570cc2020c0fe815d15be405c2a184ee819f02bc06784eb00be019403080f304320334ad39207017601bc93c81c7089213a464989b915bd03ce032821900be0334953823d0fc6302408740cf815e017c03080cd00ca033cad39207248a01c493c975701e64a9c149906a81e704fc4fc8a37147203a623b8a18819f0184057805f019a019407595a7240e016c93c9757085e05346f88464810b13a4519406180be033c03087ab0cc204c455280f305220e54ac08979026628d449f89f9145603a41d181530ac6031402d8169102220140ba817b11120e24518873b21ca0212079ca35127e084c02f8061027a052c163822902622a9433080cf07160ad44fc8a1914560e8c0a980f305ce158c0628979064603ac42d8857147221a40f588610e7605fc4d795048297017c0a582cb01aa2c9a0a5c2a1019d04c602f80cf02620192030c0cf00ca017c030813185424a9a030c93f00c203ac51c8131154a033c1c5805f056a28d44fc8a1905ce052c114832310b6215c43488612a0a4b3c0a7c289135e478439d8a2a8297017c06782a1059901860988aa5019e0e2c4bc839d127e02bc09989f91432054c173879501ca28dc59e8bed0f9a0182098c05f05220b34098813d81d224fa098c27500c9033e02f893f01d2033c4bc813302622f1c09e861f249236e209ed2d7046904c6032805f0f6204c4110814e8263017c33080cf12f204cc49f80e900b6084c5528a2b13f2158c06283a302a620440bc817b143235bc51840cf826203ac49f80e900ca017c09e802902a22f1c0a580831f7a046c08f80cf04663d6c3f48a1905ce27e20a8c06500be1ec43d589611432053c4fc92cd1591053e11e92a70526486a09ec131127e03a402f8235027228b409e865f0cc2196c75584531f0637c4187889b1fd104f602f8bc7027a28cc221814b08b23e0a0a5c06500be37c468c8aa4826303ac49f80e900ca017cac18291248a4a9c49e80d529c639c2074c09500ca017c074915b02620254074915b05420254032805f02960a446dc89351be22a943768a792551052e032805f026347849538aa508a6214a074c09512f204cc032805f01d204c411a8db9026f1ce40c9413181d202544bc838b072e286415080f38266019402f91e1254e28ac552954f13f103a604a89790266019402f861f01d208d46be839d04420a8452a40e980ca017c11e8aa5127e01a4675409580ca017cb5480eb01d228e4079810f047a09045528131026e28b435e8094826f04e40988a2c812b017c675801b193e1b4c71d80951c6604dc71c84c707c638ba09bc0af29021c5a098c13700be5aa4074813108a60a848f0413780ca017c087823d2d5204c449f8aa50556214a098c13100be5aa40748065021e08f4552823f045203cc075813d026e052cac18291146a28dc4fc8a3323c210eca6d414b9a8a3e0c076893e827b086c2a4918724d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8a103c0af2485080e057910e83fb02bc4de41f5815e42da0f5c0af1ab5078e057871a83ab02bc55341cf815e2aea0d7c0af188106b6057899a835702bc53d417d815e05f2004c0af0011069e0578936833b02bc498419b815e247a0ccc0af0981064e05788f6831b02bc42e418b815e21320c0c0af105105fe0578bac82f302bc3d94177815e1e920b9c0af0f1105b6057874a82d302bc3a44165815e300a0a8c0af1701053e0578688828702bc3334117815e045a09ec0af0b7904960578124826302bc257410f815e4432076c0af062903a6057820681cb02bc10140e1815e07f206fc0af03e9036e05781ce81af02bc6f040d58e4e0e7a068c0af058e24da067c481012b02bcaa887a4812702bc1fa8015124502461c68234810b07fc99f4081842648d203bd15523f50196057939b01b620a2031c0af104501863d48fda80bf43ec2f4843d0b190176032805f00c2018c2f0808d147201dc040894b012207fc0428a3700ba1f0406785fb0e06028a042c06300ca17fc042405d80ba27e40308063011a28e451b805f01c2019202eca37067e017c04092c51456252c032806100c601dc49f805d0bea17ecb2e859b29f25474517405d80c2018c0468065147228dc02f809101aa02049628a2b00ee24fc51a8eab0c96054450c83a100ba28bc5a3891911c64fb2048c0af00be02049628a2b0ac601840318077127e023451c85e1248a28641d0909f05a23aac06782090c8e0cfc0428a37012227e4871805d03aa28bc5198b470436317453a4091946e0cfca428a38810b0184067872700c50206031806100ca09ec13e809480ef03344fd406380c2019402f8085010228dc0488063127e03344c895a680c701940408a37012204c44fc805f02a228640318153067e28e403b9593145e13a4b918a3280ef01940408a37012204c44fc805f00ee054450c82e700c628e4397958315b228d415a885b10ae21a443096ef029e0da203bc081146e02446bd80af010228dc09889f902a60194048833f010a018c51c805f000605dc3e99673127e286447b82e72e4628cc2758a2d24ae1af403b4081810a0184032805f0102033c04a8003178e24fc04996430086035c4fc40938102018406786fb00ca017c8dc868d121a20642178d768103019402f808104e6252a040c06314720184032805f0126034451a8081127e037c4fc80e182a203a206fc6fb010a018c51c806500be254411e8a2b059a192c06282890522560c50c83a100ba28bc5a382e5123254149f694b710c9034637d805f00ca0214087806314720184068890d266e58745198961143211dc4fc8951047a4b9c2029583123255e49fe852481a31bec0318a3900ca017c06889f901be1a140c080e881bf018c51c806100be44644b080e88127018402f842f240e24fc0498977087e28ca049c06100be10bc903893f01da018c0328a350cd63aac4d18d8a810b018c030806500be195c330865b019e19ac0428a3701023aac049408580c628e402f80610f56258450c872f0cae033c19f82090c8e04c44fc81530f3a28bc2738a2d0a720212049c06301be28cc049805f00ca018432b80cf01021eac4b08661146a560c254409380be01940308657019e1bec040893f14721eac4b08a190e5e0e843308a2b146a191c1c590e308ee27e411e8093210a4ad402e8a31145e05fc2728b47145a0b94981906306d5037e02f806500c2195c06786fb010224fc0318a390f56258450c872f067e085c06f838b062e438c516878b145e332c292957881bf017c03280610cae033c040856d033628d43d5896100c6560c639406380c2019402f813f073647bc0dd8a33143215741d080df019e28d4003833f00c61f2c49f8c97042e03843d886470f461eac32f86610cb647d454b881b1b4628ac3598521146228dc062878b224e35ac0bf8a2f116e230c1dd881d115e0534a7884fe81c3017c03280df00c204fc51980cf00c6325c19f81bb000e28d41cd80e113f2043c0728a370f9a588440d8a2d0a46542a087c00d002a020a072c061027e28cc02f806500c624fc10b80e50452536a072c061027e28cc3e5805f23de28642ae92c5210a0b4451594fb0182192c518817f0e62523a070c05f00ca037c030813f1466033c0318c97127e28d43e591ef14320e844a8823d026228ac0499085059a28dc06294fb051210dc51888b702fe1cc442f915706de28bc1728b4681bf195c06f40d1847a42044a882a501c102a61cd961e81270034049409180c2019402f817b019d0206066827f2b4d018e06695a71346243a030c0a902d202a44fc80610006018c04080910412019402f8951047a326c32380d110c228dc1d08a39145628bc39785630dc22332068c06100be019411e93c1051202440318979247e05e2048c06100ca017c048823d27820a4450c4091815227e2040c0a900c60184032805f01a2024450c8291278208f44b88a0f0102573c0b28a0d0a76282a048c97901520184001809113f102a64bc820d00c6054c18c80e500c2019402f8aa5026602a45b4810e815328e44bc8a19073a04f4338814309d602a20a1c13300fa050a09bc2b304461912087c29124164f043d58229047e0c8c17283892636062c909935a81cb0184032805f0716043c6dc40d1826e25e2031c06312f101864bc806100c71d1c09b4061815e) (q (ReplayFast.packedGroup 6 0x3c6a0f1ca9b12f107363e89598839337c48b1417989ea2444277409385562c6402e8093039a428c06e81e30d4a52c43bd876f0ef21d1c53b817903920514138940904d60eb436686c9063607ec4cb834f114e0cb40dc8ba904c90c6ea048dc91b7e36dc2d3913d0c2a430a0fdc1a103f63b249318f5084d729dc7108e071b42384c2d3926283930e5c48c41798d4a52c43bd91f102f2129c9f3417982f2003c1cb946482f31dec04981cd21461a94a5891f10ef20ee436481e30e8e05e419686a50d9a06e45d48093039a428ca58876f0ec62a4c44a8107089e073410e81cf113d024e0f1877b0ede1d8c352804b03920e5c4c5891905f655fc007801501260cb418d826b00ba0ee43668a93112a0e64a1343b984e20ee20bcc05d1be2383c77f8dbb1e1a3c0c0998bfe81271de4352839705f6003c09180130392078c3b787630b760a8411392a70736024cb5281790085024e35287790ede07242dd839705f6003c113839b0096078c3b18b1708be0ccc13b859b0372196402e809303b6509a1cdc9c305150e6635285bb1752466422941e3872e22120edc581043d0726352839705f6003c77041bb83423862019c033162506e63b7876301bd021e0b38f0480f309c4516404b80ba021c075804b011a06ec1cd81b9039201e405e80b505462b9c1cc81db152e499420187372afe078c2cf440393c6100c7da8411284d076e2a2854d0eda43e4135870f250d07260dc808700960e6c0e6803500b24d8c1598b892811021e07581b9084a01e405a80bd01d6012c04681bb0372073409f85bb0546278c573808706b241ac2ce92f10a9a1ef42b2408781d606e44f1804b011a06ec1cd81cd027e1f3438780870392076cb3b876101bd076e1cd813f152e2f0c9b541c988aa072203cc0eb073606e403c8e970b761c841af92f1250e0d6413981db067910ee17f830b1dee12b470c4437890e37c44534433a08e0dca20dd07f09e10ba60268286849b1f3412641b9837203aa166c30f1e09060e1c8818283730b340dc82810c820e6c0c142cd839a04fc22c81b9050209fc9a982c580ba509a0e4d041297d071600089ac8373073409f839b0376023417480270372228c2b241c1923237ba0dcc0eb06aa012c1cd835f179a070404687390e661e1c8fa802705d2073409f81c9016a02f40dc81c520d6036c06c845520820a8c166887f1c51072604681bb0736073409f8e7105660b445d784591829070639c839b00961ed4b0f8787039207046ae82b3006a49340c082c51bed09c680082712c4d073605d8219027e460c2198437039a153420d802701f2071a21bc437262a106c09f8e9c886f009c037821907365a9a219c4331af2437a219c54d043204fc8c18c31004e01c403787dd0ef61dd41b18fcc884f4fec10a441b8176219c5c341c98392253a207c05d1901103620c80da850b0a14369440180fa04fca7b84f087ef0ed401243ed8b5a05cc2cd436b8b5a174438e86010722223a15ac4a715a100be02a8013005e06c40de82b4862b0c54654836a862b47cc18a436b86d61d7c0764315995216b4b2683150b350fa644785ad0e3a0e4e1c8860086fb066436942cb8822013416543158c3603b20f0c22d07261424b4985050bba0782165c44f18b215f40f541e98f520df419c41e780620b2a0f0d3ed062900ce2b18a2b0aba28cc2b08a2f0abe28c4019879b0f3207840f381e90f2201741f68a3507d228e409f897909ca28b409a83f5127e112449943f580d20204914816a87db158c515855d14661584517855f146200cc0f081e703d2017400187d7088e24fc27291a100d2020451689790ffa04d4a6843e98e8e15745198561145e00cc02e84e9146e23ac2f488e511f6438c38043e796361fa4a9843e18006280c45f974487bf1f8c0d4921285770aec36943d38f564d0c95a43d1a50a53bc23f418780120f240b6818722610f2e4648f2c801300241e543c5996e1a421dfc00911c50ef60ae921287730eb479741c7843249e407e81c6875f044c00b43ad826626321d5c22325f50aee8fb87cf05750e9e24983a71c36122c00d43a9a266006c3378cf6874f124c24684991e990e960998234815f02bc33643a3815e288a1d0c0af11dd0cd6057833486af02bc1ab439f815e27da1c9c0af0cb90e3e05794e4871b02bc349436f815e59d21b6c0af11bd0dae057863886d302bc4404367815e329a118c0af04610d9605783ae86c702bc46c434b815e179a1a3c0af21350c9e05785e2864b02bc2594323815e385a058c0af01610c860578a1e863702bc4f04317815e479a127c0af049d0c560578940862702bc7e14307815e470a08cc0af02310bb6057842685cf02bc86d42e5815e112a171c0af22810b6e057911a812f02bc04b42d7815e1d9a16ac0af0c5d0b2e05787ac838f02bc0e342c9815e3522161c0af190506d605781b4857f02bc4f242bd815e401215dc0af2e050ae60578bba856f02bc4da42b5815e1432148c0af133d0a3e0578a56851302bc38b427d815e29d2136c0af16a109ae0578fb2822702bc0894073815e01ca134c0af1ba106de05781b684cf02bc3124265815e1002131c0af1d71098605787be84bf02bc4df425d815e1dca12dc0af2ed508ee0579756846702bc92b422d815e3f62115c0af174908560578768842302bc878420f815e) (ReplayFast.packedGroup 6 0x23427b84f509ba150425a84d901e25a7c4f4823a811b292c1de808d07a301f45d9824e877b51cc2a387650efa1ddc273806309720ef41e886cf00ba15c21e8c3bd0cf65cd464a9432877b045c0c243b98cf606c21d6c95113b5071e93c80f901fa5b0c0e343159bfe08d209bc003026d006e186830b00350aee05d88430939095618a8c5d0d822802068cf951f763e4a029c2770ba6014c12a8331240618dc0ff917b01a22d5c49482a123c60692068c1ff0b620aec02980d124050aee8bd85d300a6095419892030c6e07fc1d682bb0cae48321d6c5b116ae24a4150908f23c6549a15dc5d305120aea068d19b0b5a03443619028837f06cc0df80da837706ec6e1406d80da333a1cdc5950b220ada1cccf7f056d0e4e031814382860ada1c6c7cd08710da6393839106bd0d5e03182b6868b3794a98432589d648aa17ac2f519a20be218dc2192e190ae6a3d815b82b618c215bc3930c0d09be02e8db91e3106a62ec81a884d707644bc42698ed6037a127c05d1c1d077e0fc851483371c2c13383ec82f7068c4bc404f867e088413a8b08805f37c4017804f0b32165c19f81cf0fa6164c60c96b1033626940b9805d15ed013e01787d3039e012c19f90fd0cfa077c2c785950dd2306406f817b096e013a0bdc02f02f60abc0f341dfa42a00ba0bdc33f0096073c0bd81de841715e49ff417b80065cb40bd8a43097e59541108d5d161e4e6cad98257008500be3e981df039e0cfc99b975122461a2c328889b154a32140178d5d044210ca017c33f039e4cdc0ef8aa5190a5d4489187d30d16194444d86550d1a00bcb0e89b903b232e41ca87e912321a94681821b056d07ee02e8fb483bf0cfc0e7804b2a621f4c0ef93372ea2448c8dc868b16361944b35953283bf54c43e9833f039e012c157863f0c76306458d81df046612fc25b81e7855a07620efc6ed1486446487e8de30d4a1bc20e7c391169505960aa821300d205920dec26f04522b2a0dbc50f064906c6b0b806282cb10d462d4161854a47ea08bc05d0006559405e844f082e059408b80f701fe058421785cd0c8e30c42f08003016235f41558601055e47d405d83df0c3e4bcc1f08efc82cb000c0d241178006045c05e844f1862513c9ad81650416105c393935300ba4d1405e842f0c8e1ec42f0800307c2069419d40bd800602f402e81b1017203dc05d8161000606dc2758116836f08741c688328363058410e8449085e30c4001944f2b5e46b4ad4946f09d202c40d28b2d03b905860019276825b513c0b083bc822f16c4a9440d5945a09a453540bdab8216bc6ca40b58826113a047cbd306b5019613383fd0faa113a027c57913722dbc2a7873f03c100be01782af2682000c03293d70722035432a95890f56013c22789b909d6160428b922b05560a8c01881e71a3607dc23f838702310196157802f26821954001804f016a02f456c808f0fa64d4c111839b00ca1c840968e6080cb4d041c8800315b22454ac88042809f0abc01783910006004c0ef93410caa562402580d5009e01940248047089e0da4275858107a6045c94885690231013e157802f0722000c06a81df268219543d5801315b21f4c15582a326a6088c97e839b0362013c14383530e420bd465f8185022f13ac1e9847e809f077c3d582a325fa012cac48273009e20acb7b811723fa1b0c08c41b183be04b610d818482330174ac18f1680cb077c024831a805f0abc7e096bf0fa6000cba893370d1619440178729068a226c915807b004a5cfcbac9532805f3f0415796bf2ea2000c01781df1d0200048ad87d30d1619543908a5d137213aca3e92a2805f0abc3e98fc10d16195401783d3089d00be0138721055e3f0406a80bd016a1f4c34586552d7e00bc0018a5d09d61604915806507a240bc1ec8fb481ab1f4c00184e914b9013e027808e80ab1ca45df86ed04a101461398a94805f000c3e98051211223c40178055037a06c40e787ab01aa00943c7966f09b6103206ac2af0fa61c9c345405583f60142017c6e906f200bc0ef405180a20abc3e9800309d6139c0c2878f0d164d048e680d480a30abc001922b00a2004c9eb93c52bf24d043e9801306f2037c00792732ea2012c34594a10bf21c9c9b39693004a04b408c903480a3014491587d32bf20de406f93c500aa0e442f985f911c61c9c9b294a1004a093c1ab903480ab1f4c02895f913e101469158003055e0154028804d00ae077c0db82b9004a015c02687d30e421e1c1cc84e904d50e662778581088e284c0c343798f521bac18b42e98722000c174804286cf024c591434f8a8e3272196c54307e2107c10f850b01b50cae01492d706ce0502042c4e30832021218dc047036d099602e934483f7000c8ad41f58fae1a420acc283233a25d42d6871d18c504262dd81090d4a1ce417d800f0126012c549831a821304240f680930096056413287cd06be2a4c140810705460e1c0fd41598216024c0ac810903da07bc0fa8093009650d43b6805d03c50c6e44a81fb958e07ea132c09302160566540878482130424085c0031af50426352809302122424089827d02b20cac39c80db06f209949ad810b209a484c1a986d5039a1442135cc0d089d0996a43802682130424065809305660994390835906be088493f426581262a4c9a9804b151a0a040fdc05d1b72))) (q (ReplayFast.packedGroup 6 0x5a121f0c39722cd0f5e02e8f1a83d70e7c9a981ea865b58441af41eb8d1a18fc31d86412232000c0f58a9520ca40d4b3794ad0f1e015c21489771bc60a4c5108b4702c631941af8b23122a00d419641eb8d1a18fc88c83d70fa626940f5800b044d0f5e01383e0873f4d4c20742a98b7e3bac4e389832e1e0aa415e89b086f31f5c1bc429da6a63c6a010c5bb2eb200841cf905928ca321414e88ca85fb0f5c17e8d3e87af0f5c1f18f7088ff410401b444b80ba114c225447d843207e406480cb20fe074a23cc6e70d610cb627b9513065a1322195cc43065511de98d8927045511c606d812511a90fc6001813312c908465ea88c50a5a09ba0dfc1d902f506760018133130905e60df892c82db17440c641438f521e840a184d902da0fc427a41438f5205e43d08df10286031cae4846e82f308443d487a109b206745be816d0b6a05e2108cdf12312499425d8003042211be02e95fc88db13d437b905e828f051c0058cde88cf4b0c982434986921b8a232c1e5234d1106220892888bb1d842a942778e3a0fa422285cf0b9a06e20cdc5bb18d62d4c13b81a50ba6466c343867f0335115e11d84d716dd11465579530889b02ec02c444b9d560072221c64114c10066001801884f30e4413c40618f3e0182220c01b16ad0c8e0f78322813b099c04e42818e820a021c6c6c907190cd625383348877164c37741238006048a1b9c59708e10b961728372887342544a142e782ee0b9a219c0032159108e3dd883e86df10fc682409981320dba20fc33f168910363e68e26864707fc19142db8c860b6a16ac58f1b4d035e16a80d6866b07fc19a43039e6e0c0c77a44038c7618fc6188c5488032a3c00043f792aa30c430e83f7080e19540018c4300f60ba4b20822117de181434282e287ef000c006936907ed0ff615582a3283d0e961d2897887e3112455443ed92a2417a1d2c07d07490f861af80248583017416043d9885e10c4b468c9483c70174025877903c509ae02e8a9b04d50f4e51a8441127d0f2663a8d85080d0ef602e844f06f310c400e430588b20072180d16f2d1d0bae2ec88b4859b05cc9ec4289810a13d2142c5ab05b909ee13d80b10e3e00a41ac844502124ca2140c2990705081637485f3015506ee3e9964114b9067e2fb8288832b01f410c818082930ae4b52412f8dda486a091c6570caa53ba003c003000e023208fcf5d1f350456025897882071f343c7837919163b9a074c0e10ace1b6408140b7a8e60762043c02700de263a01bc05d003900a62d682b680431a9404986d6803b007425280371c3200840148d2d02463d0c140808681134d4ca134037984e0072010c0211c32022405b803724ba0072044c02122f63862010c01d005234b40b38f0500421c9c04485d109a60f2427a8609031a279a044c029227634aa010c0291e8644ec091401d805234b400e80891e8e12fc70c8087003a00a40448f470976048c7a1828100410226359802926a6048c7a182cd1c3200a40918f432e0a3c1401a85b10606089cba78ef70722047a00ec01d1e8e00a40448e19006a03a40918f43022a4a2477b4115ae0a0c0c78240e98112422470c4089803a022426382cc803b3cfc00e80e903763862010c4251c3216ec826819f0041007600e8e1901d3472c05b871d084a3c143db86a5029102de01494be803b3cfc0148d2d003a0454044871d23ba4dcc3528ef706020c147828f150556595c0cf83d8811300a47a184c7024500a60ca8f0500523864102802901123862014c02918623d0c0748f47025e12f405b412f805230c40748f471e86131c05bc02704fe3c1405b83031ded03a600184bf0b7601f41cf804b240e59fc1428bf7161e1c640744029805201d49cd804d004e12f41418c80823f3c142d88c311a5604bc2d885d107d20adc7a38723059a386401a811f259a4184582836105d6166419486631e72102c18688e91e2a0a84762414988021b4a097cd2b159e2cb2091ced31e4502de0448e19023e02dc24390bc816f3c8c0448e19023e00ac782914b24ba5d4c79f8f410d2e0ef482988f510e616a46e18059029202da044c123004d00866e180210e42022479f811507a63d04246812f16320f667a085bb1b863c8c1568f45227a25244bc886d1d8a012c4ea86d11e722034a04412f87a604bc13543d38b762a0489a8ef7060a3c520ddc491098e3c8a0cfcdc3025e06ec0cf8f41226a3c52166cc311e8e0b34185cd2b05ef16c42e882b6859b1c9c166420586023bda091c27f1e0a048c13f83d91e09048e13a827f040a0f4c7a0812f0d4a0c2c78a82ab055a0a846e181bb1e8a3b140108c7b06c20bec17b81232d49081609782052b36024c1858f1487b30f4c35284b7183610ec78a43d3861e3d1a1dec7550ea23c541568f448703121cade917714d509a63af8268845b012c3be8777236a01742c1418d8b560ada046c7650ee2050c0468a4b1be1050e2d58c310726045cb9a408d8ee21d94046818d0b56050a0c6c18d0c8618f43b887650eee51cc7ce8ee5033a2e0c5be8ddf045a108c1c08547027e15eca91853287030634a398f9d0eca1dc40ce8ee516fa2e0c2658777011a51cc49d805d077906363218641011a26e4a38857908b2063415287b10702105c5d484f5295603c423c81f7272230f401343bda0de47620c6c18d08b2) (q (ReplayFast.packedGroup 6 0xd49b04187868225ba0bdcb23215205120acc43d2e89051e01a80e481a303441274145966a417a08cc2f1211d00c601881190e3a000c3048c3107d2174c1b5936f057209ea08cc2770062000c12a871d07d217342d6839918620e6c2cb83270ba6173c1b59205088a046421781450892497c27289b7066e07720a2c71d06d60fa42e6839b0b2e0c9c0188c31000609dc90284450232129c3db85ad2d3e13d45ec901920be07dc191814521f205ea08cc00316322aa41ec84f517b22082018c27707d2165c3db814707d2173438e839b0b2e0c9c1b5818702b200c408c87d700121a3a018c5cd04d600c49eb8bef089505660c383e90b9a1c741cd85d30b9e0dac2bf858102b2403c22981df031a1c7412a860907d217341cd8597064e174c2e7836b0442481422284a709ca0fbc92f89b7066e22cc04b8a910859063638e8159219d061e0c3815908b1061e0ac8c95006d05661b48118828f0fa438e804b088904661f485d3023104f62ad83128223115423f40bf848e535205bc1110ba604f405b80bf00521944076413d8772063205bc39100ba044405b87cf028e466c2d7813d0d1d051e1c8805d0222174c05b80030bf2585c5a180630cae543409e801d00160edc32a834e827b0e44afd94ad1a55014e0e780528233056458c802481db585c076411182221c9c4ba80b700121f3c3478653056e16bc02e8651017e29c45c28537016e1f3c34780030ca2194c05f8b8521420074695834f15fa2872088c641016e1f3c34786510ca602fc5c28c311842009205fd01d005102de05b93530722009c1b48024816f02dc1c894a8816f19fc0d840aba1122dcc1d44061872e497a028d6770371006610b843f2912119466c400980120184028844f043626e4055844d006a006415690a481570abc004806100a226e40f34051a6a602dc0288d7b07224464030800906b202fcb3782af054a0ab400c814725fa32941e68c8703ea165c2c380aa817f35ec0288391081d02de0288d7b0722446403082af02960064652839e80c301741578009055a018450880b680c3014413f8d7b02221a1432a80190a0618ec02883911f6a0d2c20c8411055a0a7400481192c82012cac180611b1a0f0483f803f0e4a4dbc18880be82330ab46bd80090c76140c088868500a20e44b2086550032012c09e81d920ae00d492e8d5d24e613bc302901928c6118c28c93c3023104f60f0854e822300646bd800300a2044428190e707224b5c162411180a235ec1c886552da2590400482ad0157076448584f6803335ec0288009015600641528013055a0bd40058503076a0e44b45804b00ba560c78d40ab8016140c1da8d7b001218ec00c801100a20d4c121906b28d20ab40558147181a0f1c90a813d089e044402e8378827b01446bd83910fae04f433e8cb715ed051e0258391007e1f5cb20821b0247462c0c340ab8026002c6269051276e39c200cc27f00a100260288273001235ec00180350032087c07281470282048cb68844f083224b408d82bf023a0144b9687d30a0619041c880ab20d20ab410841478032002401a8d7b000618ec28180510722087c5348ad302820d64072811b024234746488245242a0a2488c84250d6104462278431078a007200ccd7b00a20e4400480350006140c873801903ea194c03e92bf125a1394b8e401980a235ec281863b001200d41c89641000601f4275858114d22b4c0a08359023a347410382e4801335ec31d850300a20e44088820f0d0a19f400c84eb09ca0024659835904be081a00cc05104fe35ec107844f0cfa1a1408886410a06000c0288391028e5cb427387210296087c9a98233047a1d0c14785550a5a106400c9312847b35ec320805107220e742494147828e083e6bd801900a209fc6bd935300a20e44a1342079a3a08f497340099af619f4342863b0a0642ec0a38581022213942bc8d7b00a20e44b2086850c8219f410380030f52083c9a9800909922c2c173420f8f52051c2bc8d7b0cfa1a14088805107224d4c139820f08c1051e9a98d7b089e1a14320867d040e044431d850300a20e4430284f5046648540a383588467037c3568373041d061612092c4822328b46bd8641022208cc900937d00322e82088cd7b02220614900805107220aa43eb83c50e8906166bd8051072248043209613134a260c20795e5055a5082088cd7b00a20e4490086410222584c4d28cc7081e2564a4c8aeb048d04466bd92010c82140c0288391030a10743eb8421078a2e846f781110aad0aa66bd8641229a15640018953130613120c2c4430da5051e2cb824505a9042e1c08a2c80a335ec156836903d606143208027028e01443eb810b0cfa111c2bc8d632cde0d7c89b84eb240201f41eb82a91f69051e0a3818580a2086c0f5857906be13ac1578707006a07620a3c641004e0144000896706be37d41eb405180a2042c22c832d006d036e026831680a34d4c281810b0922089c006844f054a478488e82ad00f606142478355065e01440a3843901b50cbe24781c481b71a14281863b030a2de468e844f054a478415682af00a20cbc0ef8497082a31b406d81d9043d125e320842d1ce2124e2df83d683c30784277449183d6123e1b48d7a865b042c64a83690862042c64a842f0caa0cb2246c0271f69122e39a873313962efa214c7cd1556) (ReplayFast.packedGroup 6 0x2462047c4a3011e1552011c10101f2009c0228c31177e0194089800501fa008c61e82ed03ee5aca047c51f07f6113a039c00700c201146188fcd0f9a023c2ac84ef27f60014013806f00e203f407c810124f2071c039810f0142136c0d8854e811f001c030804518623f343e684ef177e009c037807101fa03e4080970d00ca0d6c26b86af08e10196013804503421102030c0f9008a30c4b7b802700e2040459484eb0faa15e40ca80d706b5016e0138c31020203e43f186d90dda01145df96f7000a4c6c1c4802304760bbc198806502c631c41118aee8047001401380fd01f2040498d89271879001e022802706c6009c011804b0e8e0174002804500e203f407c8101186203749a980e514ee001c1568fd71be236ec76092631e19001e159800704d5008e4ae805b06b2016c002805d008a03f461880dd26a6417c7858dbb1e1e3b0477f85a115ca008c24385072725016e07e805d000a009c02d82ad04fe4d4ca5e806106c213cc24381c880c352f407e8005073a065c21b84f280b7009c07e8003000a01c407c8101056604dc0048a010b6e186c30b909d290e0bea002c045004e01bc07c810100060014224857900c2016c0749089046201740a68a6b145a13ac272808f146e276c51a8a2f19f628aa047c02700de040407c806100b60a4c0744061820203e40138071000a11240a190970afe15e40378c310006049436c823109ae55a4030848505260252030cd1b0f521eac31386ab0446166c12282e280b70114002802700e2016c1d9814480b700142bc8045005a1322002c045004e01bc03880fd01f2040402d82cf013e50243148a51002e03a40a8812502ba13bc27a89bb00c2142423c9409004e01bc08080f900e20b3c04f862914a20184284800504464bec0d08af880c303e4013807100de005c080815102ba04942ea851b0f3e018202dc005008a009c037807101fa03e4080808f00b6210c0c8809b0aaa03a49a980be80b7000c052969f008a009c618805b06c65bda02dc02700de113c00180a52d3e40f402d8071011e1eac28f840b000a0a9402280fd186203bc04b852d1e623d4479d8f531e9e37147a485c50b4a184c1f9869724a5025e013806f01fa0404071405b80060294b4f87ab089e40f411d814d011e001407e842f00b6539c10596c3012e139c0b1820920be4af204bc44f0cb201140138101186213d4b7b803f072a025a052c23b011e113c0028045004e01bc03880fd01f2040461893532942029426d85950bba06142318105097205f404b8cb1212105f601f8bbf29ce0a843ee41058992062c01f968f286a038e15096a6811f0114013806f00e203e40808c310006049436c809b0462038c26b822b09ea00fcb7b8bbf2d3e346c0d74005854a011401380f90202000c0e78105271a001409286d9013608c407184d7170a47c40be81af0fa25a7a002c1cf020a03e4080804b004e06ac0228071000a0ecc0a293fb27f24e3404795eb06fd05168178a2c800b073c082938d01f20404025802703560114618802d099215e44dc8005028a277c1b18f8e828b073c082938d004e01bc0388101047612848708144800b011407c81010096009c0d5802d099226e42bc8223039e04149c684f502fe08ec2508231000a53a426c95ed042a0d64220417f89ea02940b182ed0561041607c81010096009c0d5804500de01c41498017022604940ec93530446132497d85411372041423a873302fe405a0ecc10101f2009c038806f0526005c0928113009606ac02283b3145a088c817824725f6154421d84ee839f009c037807101f2040498d83e1052e0eba0d7d63709c22a2a0a1cba7035d038e251845680c3011407c8c310f521eac1688ab701c501160a1802701fa03e40808045057606ac1354045804e01c4037804500c244e40a186a12b3603f48df831b03430e7498d856e828701146cc80618286009c03880f9020201840c0919d1862017451687af027238520a1c02700e203e40808061030201148ce806f01fa0c6c0d0805d04d628b41ce82710cf2050a0d0c02700e203e40808061030203f4037831b008a1c640e7839d263608ec19a93330341073e07e826a80c312fc07e80270e4201bc03884b7063613ac36186cb090e0184022919d00ba113c1358ba9073a06641b0837506ee458c552895d2d1d06c601380f9020226e45b783fb04b506863ac81732ca9051600195d72d3d01e602e88a680c301840018045195d018600180450b661914ab9861b0331011602286c100f203e408086c927ba018203cc02700e20114364923b01f20404025806f028a1dec0d0805d00f1068636086c9066a11c203cc0f9020206ac03c414581fa03e4080804b0356009c038804512ba1b1c3608489028a01bc15981a1051a0a5c98d82990226410a0d0c0450d822574013827f0d9203e4080804b04fa5a3c55283d0828b1d843b1826a828704948224045804e09fc0a280450d9a1b1401380f90202012c0d5806f00e203f41da81b112ba050c25b826a8287121c3bd82a10286093c02e81a08287417c0a18336834336ec78481a1114d06c61b3827d02260a34159414581f20404004822d00c3012c0d580fd03c501160259287008a00242d986d50d4a25740a283d0808b0114025802700de13dc2798ab5089201841e6860d1be20f4455b8cba831b)))) (q (q (ReplayFast.packedGroup 6 0x14038809b0052016c14380a109c6113c02f86c90d8e1f34b3b969b036e0d92050d66f082e0f0c1e081028137017c0188029000a03ac02f807300b60a1c2dd84f5013631acb37841707822f940dc80df0eda428c27b826b204a0a8c315409b80e2016c51484e280e30014096402980b601c4236805f00e21e8400287a9007a1a7c9a9805b005213d414386f70b760f3c83a80f080e31c3402fc0711be2017a038c05f067e028404d8071204e122c02d844f046e139c039838d000a029480b852708a10286552805e813701cc050804b0135028602f804b00fa0cfc0399353000a0e5c050905f0402029405391892ade091a053c05f0142417c19f953101e600140528201072e012c03e935300b613b410a833901de0702050c0a100be0cfc02d8071084d028602f833f00e6016c00184ef0142093458d40a1881a52f4126831c80bf01cc02d8005014e017c02580a107160e5c1e8836d015258e439b8a7f017d02a61cb838b0a4202fa050c04b00be01cc04dc05b0f0e47d41d1405f80e602a4053807300b60014979805f072e02843c3836d0972093c0ce805d0135017e02d92f3014e01cc217800300ba25e46dc8a35017a017c2908e472c7628da05fc42f000625e405eca35148e2862053c05b146502960af815a81430e5c539409b80be28da04cc6c9145902367c786c900960f4203cc031016101ce0398117011a05842d5800926a6001400182af0a4e513c59680790c7a0c842fb85d120be099203cc073000601e42ca96ca80f301cc2d5800316560014157807926b60ab4152805b1c920842046c073000616acba08ac526a600140048285022e1c8c0188149286e0ab45b8844080e70abc046800926a60014a278073013654c458d83e708a2026403c9435014233c41f8816121a6202c59f40a1854a2a3a04dc073054a00249a9800501e210044d64073800a4d6c152800926a6016c001828700f23c8404d80f118d601cc83a409b80b6113c0028009055a01e414385b726b60a94001809b048a392403984131656104416d894d09e901ce00485b7055a0a1c1228e49044201ccad994cd0421026e00282a500120ab403c82870b6e4d6c02d800320be0d342ca863d0c3a492c1084099978a3ed2046c09700b6000c9fd80990e460a4404b805b27f6026408b806300120234075825d0e6e1ce453f826e8133016c9fd8097001202647c786430d8209a45d4844e8133025c004809b01321e7c1668bbe8137025c00480030c3230e204cc09b02c2016c2778009054a00141579437055a4d6c5fe838716722c6c04c409b82c2016c2778009054a001400185b7050e2cac15782ad044234e49ad838701365be4122838f0421026e02d800320ea5a7a04cc00907a1025e02d84f6812b139c88b408f843201fe02d918280f3086402d8005230501ce56a80a080e3045cb7b40618432569c05d81f903a5016e0398061017a016c27485fd0bee1f549a9805d0af200c403184eb2d2628b415e8a6a80b7016c002935b043a112403083bf26a601c402e8df126890186224800500e601c40304073969601c4002805d154226b2038c00500e602c42bf80710892000c03c84e5060d01e60388449000a01cc05880030afe098c2128b190e4215e4018805b00ba44e447e8fb505c209aa039c35f0faa01c422480030af213a4275872100e642241d9800f019e01741d38a2c80e70d7c39084eb0af201c4224800500e601e402e883280f31c9c39084eb09d21f5410e800300fa06cc1a3807f106e28b2039c35f09d613a42bc87d500e2016c10e8449000a000c039807900ff0484067407989d628b400487210f0e1c9c27487d52212048c41b407380b609aa038c05b043a0014ad740659442326a02dc05d00ca016c001938b000a0c7c224805b2cde0712032c05d00ca01c42f0832500b6112400280732a8d01c602d8449000a01740388f0b00e74d4c492407180ba019402d80f7043a000c05393530af213a401884eb01a90196001805b0c121124002805d26a63ed4175954c80c30a1cb37935303f5016e07b8449000a02cc05c805b0162018467482ab04461c84004800306b204f483589d91b36042464840618172016c0028ae70161016e2bf857926a602e405980bb01ee08742248003028e018402d824f00ca0494909807109e628b406b906d09a6357c9dc95a080e30aac03284a7000a112407b821d024a484c0d490e50176051c2204065800a4d4c2bc80bb01ee08740a3805b01a228b4264803109ca0a1c3c780f080c313ac05d83d100b70014224821d01ee0cfc6f88aa50bb20f7a00cc06900310116025807c8047016419582b2800f056446e4005804e01141b18007008a30c4013807101f20404011818109ce01bc0d680fd0356001483f8dfb18e249745df84b9198a012c070944b00c2016c2928a3280b730c402e960080474d4c07c8005008a30c4013806f00e203f4080800300e6121c0118197009649e40e3831b072a016c089827d0db230f4500807f059601e47eb805d1c2a370418783ca80b7001c01380730046071c0cb8487000a03f44ae82ad2d1e2a9403c4023800e0114618807309ce03e40028bbf004e040401187cd046e036c23b82ed00ba3e7c1848fed07aa0c0a011c0451862139c0308bbf004e01bc03880f90202019408986d90046026404784c900b6) (q (ReplayFast.packedGroup 6 0x2bc3d080550389004600587110016016c795400d8052002c25387b10f520df2005c00500be023c005802926a6016c0028003001a02d42aa80410a12037c3ec805d00c63ed2006c00b00be00a4039935300b60374006800b0052016c2ac400d890e128c02e861f1bce3c4478e8dbd28523c4a005c05f005201cc9a9805b01ba002c02e800d002200d403e8141090e11cc2968f3b1e4e3d44a148dc4802325e4014805d00b601c433c8092801b00149ad944f00524d4c02d80030432569cb54838f03a611f40c68a2d14d616eca7680ac8017019402f800526b6513c014805b00160864ad396a9071e074c24e814f019211f42048035208e005c0c6847b282e13dc014965500b600140068bbf09de02bc05896d6801b272c8bd400b80ca001402f935b289e00a4039800b0b1e164c00682230b62006c159839d010a0234b7b8bbf23f60e24a1a8011080e359c03b833a80230044958874c811b001400680af00be4d6c032800b0b1e088c00d807305660214014839d044a016c790844f27d6104c0468407079246340958b7b2a5d0236002805f289e004456980d304a6025419e408580e600141b693532a6200a4159839d06c2016c27b848700ba458a00dc00b001a088c2c9858f000a017ca27935300b6502400d84f509ee11ac264933309c60214496938d18d64124208907080370a84a04800b0b6200a49a9800500361eac3a1938d0b7e025a00dc2a12812002c2d8800d000a017c9ad944f00524d4c28d801b1ade16fc48c808d012f326c6358b9e811b001416396f7067a02ba00dd409000a017c9ad851b0542027c00585b1044a088c032944f00e6000c14f904321ca49fc046947b0652006a046d43500ef2a5403b401b82960cea006c5bb0017001402f8029011a165c005809f2812006c00680970142359c58d80a5073a4e342df848904965a24053d4a513590296002935b0052029a050c065000a017ca279015067650d42e982490bba01da04bc0290b2e5b1a006c59700521b44032800500be4d6ca2783cf001a025a00dc00b2812027c046859700ca001402f935b289e00a400d83cf0142025e14f8d67014d006e0059409013e023403280050052016c001801b015e0db40528249053e1d0c04b40a5800a0234005809f2812006c1b680af0b2e017ca278489067a0deca1c814a8037165c032800500be4d6c014801b1ace0294244829f014f1d0c2b78468814b4d4c58d8029000a174c2eb8eb324160e7404dc5bf28d5006e032800500be513c0019015067650d4124829f06e2160c4b283f10346006c11a4077a6a6001467883f11f69002e046859700be01cc1598029073a026c6c293331ace01dc0328005289e002c25386d6801b0d4c7d0400b8b2e00a49a9805b000a000c0508227001600342028ba9082243a4750833b24062d2c07840a181623e8204dc08d00be01cc15980650052016c203800d15a6089c04d852d01420014058935b005217dc04a8bbf0add0286014805b1d75026e032840715a600a4046859700ee1b5c36884870052017c03982b3073a0014a27805b000600c4a768721013633747ff409b805201cc159839d06c24d4c00280dd01360a1c83a8cf11852066a04dc02900e60acc1ce836126a62c6c12783f122c50236032807300be00149ad80290b36023435181c3281237cc159408d80ca01cc02f859b000a4d6c0149353011a43dca0482b3073a39e4a8d943509910236032805f0119025e750814b08260b22046c07d00e600149ad802900b6025c159839d011a39e204bc59b000a4d6c01482a1012e16fc1d2409780fa00a402d873d070a0236a8d84df0135019602f802900b6000c032808d1d42099a046c5990b221654002935b00524d4c02d88c500ba028463b9583011a569c23e8bf7012d02361ce808c80e300a4002807081430174002935b0b22165446285990052016c050858700e3018403840a18b324a5c1ca95d312f2024e2968e5080cb1664002805f26b600a402d8093252e31dc1ca95d300ca19e402e852d1a6238740b38f0880cb019402f8093044200149ad8c7701420ffc9998d6702561f7a050c05f0b32024c3a0800526b631dc94b95d30052016c00182670fb218840cc8095a6a6026c04a84c881374d4c9f3835a812716642c8859500e6017c002935b00524d4c04982b3073a0864ad381d308fa59540c681c3012f017408540938b32164403283cf000a017c9ad802900b60a6c314924d0a3a0174ac182a1093a02362968f1880cb164488e859100be00a40028061044e0194038c39d04d50196007800b0b3216442ca800500be4d6ca27829918ee01dc95882f880bf0aac02f80f7017603fc0a3831480bf02ec014861e807f16642ca80bb01fe03dc02d9075024e095c140826d089e0fe42194029805201941af835900b6017c37b803e80bf00a4032835f04e600a4032835900be042400280a50679019602f872100530194014805f012e54c403884bf049d01c60758dfe80cb03ac02f86c907a2017c36086c700ca45540148073000a000c58d8071012659dc0528a8926f21142038cb1b0f6254cc2eb841e80cb017c38680eb00be1b2403e86c10d8e1f34014807300b606e406f8a890e6a1cdc39c845d00e2326c03281a716360232038d39504d500a602f805b01361b24038802909dd01c608b819e8053) (ReplayFast.packedGroup 6 0x27344799219112628141098032810f00ac0038075009a323402e807f1e02001c646802b00ea01244ae87b1245d0216037805d000e3234014857900a901fe1ea805d000e3234015807500f600b403bc283009201340238eff1e5a0c3c1868e1502f23c42039c007238101c60038c8d00ba00a402a406f800e01ec141802b00ea0134016840e80cb246c9d28a1902760242031c00d2681018617e8f6d1ed60f7469d405fa91622f43ff846680b70034a3e4057801a262202acc950609014e000845880830d9cb529058800b0104002805d000e00041854005800a01042fb805d000e00045718041000607bc021c1a52d4900160028041000602cc05c831d025d00160038004808301740038001284d001e005805d186200b4043906f010e000401680411862001c20740418016017461880fb01ea2e2c016808712ba484c30b8aa520dd001e4ae802700de0004a9e800b280a001c82f403f801a5afa017c00d224500a6001807b07224da4016800d0056257499b82e924362a94237402589e652f41a1401f801a1a3200dc00d07224442009c42f031e0036006842f00260024320863f0c764d4c00d83910cf61a040188393004e1ea401282dd04f2108c2e98261207e1f9421882f102ee13ac8f182a71736007c53e8053247a06d41ed401ba6a600342178013081d0036320801b0caa004c014842d03fe00dc22386850d06002431f863b0c0a003401a8cc902423074b3e84bf1831003600d8655006e1a14223863b0c7e18141578009002600a421681f103fe07e43418041001a0ab40e8802f1832296455281be805f10b40ff94ab20be06fa014c0370006006c004863f07ee1a1432a861d0026111c30281df0052010c02082ad005e076c0ea8221057e0a948f093530d063ed45cf85bf007e49bc42340438012006c020863f04ea0fda020c013006e1a0c9a9805d091900f66b9902307c6570a00dc01b0c7618fc0098009054a4d4c0128029007a010462483910cf61a041c985d30846315c3d48be9023101060178683137200fe157935300262d4c1568b9f054a190400185bf283e3a7c77580e71ae500f600996b9003900a69a9801b006e0024009868301e1006e00980092b9200dc341846f0cfa1a144ae801b0012000c31f863b0056005c82f401b80260024102840302e6485200bd3691435004e0018009002659bc9a983b10049004e009895d0026009c1c88003009a002402140138012004c1c8828700261774a508057072219543208009055a0a9490a93530d6a4a9c3f8800d20961a14a1085bf005e3b92009c655002600242d58681072605b430d8261060241944aa40138012004c54a8954802719540048cb3258a0f0483281eb0d0a16dc2dc401180120a1a003c0072bde2262006c0090c7618fc80a822f0e05002e0008036800b041c000c00b00021c4400580010b9e1ec43d4800504460d5a002d1d30003002c3d887a9005201cc0068017003600440008013007a482c3ad80350282447408e811b15b616442b790428003004400b800d00161ec43d487a10052001437680af163600fc000825124160e742df94a4807f00344d6401b801a002c3d887a10052006c10185bb0dda2dc200dc017286a003400587b10f424d4c002803d0dda02bc58d801b032500f600b800d00161ec49a9800506be54c4009801b849e482c1f8954c802f086400280bb00fd0036006800b0f521e8402d80050442004405881f3007a015400b82190176569cb54944f26b60324065816923663ff437b841a802f0154002800b002202c49a9801700360104127803f023d0156002800b0f521e8400880b1007a07cc11186a9066607f41e79398807f001400587a90f420044058803d04461ec4014803f071616fc261838305464d6a01fc00b00220014058801700360154155803e80ab002c3d48029000a4d6c2b7803f807e3512020c00b0442088c00880050f521e84058803d002e006c0149353286a050408e856f05e6026a01fc3e31f11006e02d846c802f001400587a90f420044058803d03e6088c9a986e70dda0f3c12b9075125a005c045830f19e1005e00586ed000a00440f982230dce0f3c0589075018d004600587b10f521e840148199040500360088017001a02ec00586a70f621ea43d0802905560a8c89c801b0026257c1fe83830dee445a00dc00b0f62003415191fb0d4e0aac008801b01ee03fc09280b3017602e43d487a100e6001401e81fd050e088c1c18bcf0b3604a4315401b802e002c3d887a100520014101836c802f002c3d887a90296002c3d8800d017203dc07f8125002e020c37687a9000a0aac111964900c600fc14340178016003407f80f70f621bb405d81470f524d4c00283551636093c00b83f11dfe34941f180631e15005e00680f700161ec4151908e801b002c35387b100524d4c002800d019a5aa4905908f19360e742df82950bb6166c2dd82230b62004c37680af163651aa009c0290b7e0e74002836d2a62029a006c00b09aa004c00b805b001a00141b6953100161a9c27882df0946093c0308dfe802f0034002801306da002c3d487a100b600f46f586a70df1004e008800d00e600149ad944f00161a9c3d487a100521bb437586e9015e439400b8287044646cc009814f090212142b784a3142a2bb4b174017801a0044002800b0dda))) (q (ReplayFast.packedGroup 6 0x28bc0b28838801b001402e800b145e059451583ad000a002402e800b145e0594515801b008e0554061806509d6008a005c00909d2003c0068979041a002c0b186f70012001402e806900221f5c00d806f1456276c062843521d6193c3fc910b008208a419d833f24d900460078047002d003e0098a35008e004451b9531001d004e00484e90012001400586f702c626b451b8013002b01b451540138bde54c4035805d018a10d404087fd106206f2006c00909d2004c00a800d002f28d451b800b000a01740198003067e40ca006c009002600540068a2d146e0014109805d003628ac03490eb0ffa20240b7401580120014023801b2abd004e0048025135a28dc0068a2d027e28e43e085ef0e11003e002805d0005002e00484e9000a00240058069042604fc51c89f9146e1f04871834880170034516800b12f2001400789db018627e402e80168017005451a80130015005633280470cca003c00a80330002001200ac979000a003c4ed80c313f2005400c84eb001100664bc805d145a005e0a9813500c9005651c89f9001228dc27295751459003e004800b001e28d44fc8005002235fc51b401189d20022007c7d700dd00362728008801727e40048b1b001613a41ae400b82a60014109802502e2201442a800909d2009c51b8d7f262e28d4114895480130174024800b077a19540318008801700145198a37087e559c45e87ff117622a43e4821700ba0024034805f0102055c19f905f0182030c51589db179640cc330805327964cd2004c0051466085c02e8025001210fc51b953100bd00260028a3300ba000451c8b4b00c1000e2f487c7000623b4480964e8007200c407808103ca4b92000c05d009600043e6800309d213ac007842f005a15e4004897f02ca05544bd897d00fa2ecc03280c1018625b433080d7074d0026001800f085e13a4006805d000204cc004833f0682002c032814d02aa27fc02182368017030c00389db13f225445a540098006003c02584eb0af213a4005800107a2002429796390e7228645168a2f0c1628c2001c0031465003e006805d008e0072006c115016e00fc006805d0006000400f802f0076016c217833f13d649b2001c05d0ada28cc034811500964bcc02a8001000602dc007833f00ae0042007c0b7007e003a008c33f0689003e21f926d0186276a001c0030716541c09980190f9628b4273838d149a294c0aa91ed16b9000e000800300e6003c001827f009a000c007800100121e1c555804b236a2f341a884e9098e319c027400f800600043e68429091601d43c14003800613ac263800309d60174000800f00962c02007c003004e012c275807d00ba00042bc85830e4e509a001c05d000201545e680710091000601886c9098e000c363800f044e005c01486c10f9a1c341d080010f0a117c008400180061f3401486c70d821c341d08721006a003c1138021002e0264364804b0f561ce439b8001002a00dc63382c309d203c4ba281870a6200f201bc7ab0f9a1ce439086c7000600a4360870d0742012c3648099002e00840078227006a1cdc0008015032603441438be500b100060418483000209c201ac6c90089000e364804b00fa1b1c0078763044e008400b802901321b04364870d037201448aa87212b1e440402e800304e213a4857400f806a00e40078017009625e401b82b51d5d00de014803900ba00d4138809880531b04363807723322ea40038029006d01de3b0819880431b04363919901da00340104075801208b2039c00d0305006e223801a80e300340eb406f801a0622036c00d13cd019610983f480c301a41b7405980c20bfc5cf40158dea003c00a875d044d0156006804c809f28b44e094f307c60f944ab404d80ba0122000c00100c901260008054808f00041e9404180020b0201dc001037500ce00082d8805b00040ed402b8002028a014c0011d550096000806c80170004ac040078002114a002c001127d000e088800180ba000c00380010111000e0028007000601e49c540058006002c990935300ba08740038001000a13a4aa4929305ae34aa002c00520be009417b800b000e354a012c05d000e00046954023827228b2010c7d30515005e016801700de01740038c8d005200ac03a807b18864da44ae802100aa013414195fd0b76011c024802b0b0213ac82f804f02f607a40e595b30dea0104a6681cc8043001c03d828300ba00ac03a804d1886005c64695fd12ba00840e58aa4802f00b4015800700ea01bc038801700ba01ec14185791e9e3234011804d1e66257474685cb1e163d5c01d82591e5200cc11c882d10e60092019c31920bd009685c85a91c3e01646e340238056001c02e807b0506005c4ae8c8d26d204bc5528f0a802f01740038c8d005601d4026936912ba01fc7808017025e2a9200bc05d000e323401480550056001c03a804d00fe01740428f31191a3c0479b86fd00de011c024857f0b02005c2db8f3520be07a43a8877f14c5005e015800700ea0134646805d00fe3c0482f895d0056001c03a804d191a017403f8f01010e02147988f3700f601cc0378bc70b0204c40ba8033005a01dc24a80250afe011c216809d18864da4ad980170dea45fc30e83f90046431a019c007005601d4026805d12ba323478086fd00de10bc01994bd147e0594527403393da) (q (ReplayFast.packedGroup 4 0xc4d68007146e000410485c313b6198406c85ed00121f5401380670856003c27585790b02035c51680ab2d6d003e002805d001628bc0b28a2b0426003451a8003135a001c51b80010412170c4ed81a525890036002800900ba002c51781650029001e002805d001628bc0b28a2b000626b400485ef2c7e520c51a87c12c8202dc51c4003801628bc004800500ba003451b800f0e8e04fc4bc820d02aa004451a8003115622b4452887d11ce203c47c8069008e17a4475896907d605ac33986491ab1000e0078009001628bc0068a372646116c00183ef266a0eec0088a35000a017401981651afe28ac4fc80d90cc240f4a0482d28007003451b8011146a0024007800500ba07b40098a2d1a3e00cc217800707da000a009c00b001a2242008c00b145e0024002805d0021003e0058a2f0012001402e800f00230e44b2081651455003e0068a3714721f040058a2f00ba28d401986770bd228ac4a8802a801b00140058a2f001201740b28a2b0036011c00689f9001e276c06180810ffa20245529270801f0034004800500ba002c51781651456003c008878f207a1f5433087a9013a4bdc11f80d900ba0434287850909d61604516818b074e2dcc1384011800a01740058a2f02ca28ac33080d900121f5406f86e70755003e002805d0016) (ReplayFast.packedGroup 1 0x28003135a084c0058007146e00040068a350412170c4ed8cb3000a01740058a2f02ca28ac109800d146a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41631 : (runProg 6 (evenMask 217) (s41631,get4 s41631 0) p41631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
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
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u12 := (R (R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96) u102 102)
  have u26 := (R (R (R (R (R Z5533 u32 32) u38 38) u90 90) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100) u102 102)
  have good : Claims4 f s41631 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,Z7739,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R (R Z5604 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6434,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2694 u100 100),Z7062,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3665,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u82 Z1011 82),(R (R Z5808 u38 38) u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2133 u97 97),Z6572,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2896,Z7295,Z2896,Z2896⟩⟩,⟨⟨Z397,Z3864,Z397,Z397⟩,⟨(R u26 Z1291 26),(R Z6048 u88 88),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2319,(R Z6765 u88 88),Z2319,Z2319⟩,⟨(R Z3092 u44 44),(R Z7503 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z643,(R (R Z5143 u32 32) u96 96),Z643,Z643⟩,⟨Z1494,Z6268,Z1494,Z1494⟩,⟨(R u108 Z2498 108),Z6853,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3225,Z7635,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,Z7781,(R u1 Z40 1)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R Z5659 u32 32) u96 96),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2019,Z6459,Z2019,Z2019⟩,⟨(R u113 Z2738 113),(R Z7093 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z3710,Z244,Z244⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5907,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R Z2160 u44 44),Z6628,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2943 113),Z7341,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4771,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z6092,Z1356,Z1356⟩,⟨Z2348,Z6790,Z2348,Z2348⟩,⟨(R u108 Z3113 108),(R Z7522 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z689,Z5184,Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6310,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6887 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),Z7657,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z950,(R (R Z5731 u32 32) u96 96),Z950,Z950⟩,⟨(R u36 Z2049 36),Z6500,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u86 Z2794 86),Z7119,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨Z1154,Z5980,Z1154,Z1154⟩,⟨Z2179,Z6702,Z2179,Z2179⟩,⟨Z2992,(R Z7399 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4851 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6126,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨Z2380,Z6816,Z2380,Z2380⟩,⟨(R u127 Z3165 127),(R Z7548 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,(R (R Z5283 u38 38) u102 102),Z710,Z710⟩,⟨Z1808,(R Z6358 u88 88),Z1808,Z1808⟩,⟨(R u49 Z2595 49),(R Z6950 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3265 63),Z7682,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3591,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z978,(R (R Z5751 u32 32) u96 96),Z978,Z978⟩,⟨(R Z2104 u33 33),Z6540,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 Z2852 127),Z7141,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z356,Z3823,Z356,Z356⟩,⟨(R Z1205 u22 22),Z6016,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2230,Z6727,Z2230,Z2230⟩,⟨(R u63 Z3024 63),Z7441,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4888,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,Z6166,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6833,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,Z7574,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5460 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1831 36),(R Z6394 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2647,Z6989,Z2647,Z2647⟩,⟨Z3321,Z7712,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3434,Z7752,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z757 79),(R (R Z5618 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1923 u97 97),Z6440,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2698 u100 100),Z7071,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3680,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1023,(R (R Z5812 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2141,Z6590,Z2141,Z2141⟩,⟨Z2906,(R Z7310 u88 88),Z2906,Z2906⟩⟩,⟨⟨(R Z403 u88 88),Z3874,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1298 26),Z6056,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2329,Z6771,Z2329,Z2329⟩,⟨(R Z3097 u44 44),(R Z7508 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5147 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z6284,Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6862,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3229,Z7640,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z7795,(R u65 Z63 65)⟩,⟨Z917,(R (R Z5675 u38 38) u102 102),Z917,Z917⟩,⟨Z2027,Z6472,Z2027,Z2027⟩,⟨(R u113 Z2745 113),Z7100,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3719,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1112 86),Z5943,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2166 108),Z6660,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2953 113),Z7350,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4782,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,Z6100,Z1369,Z1369⟩,⟨Z2354,(R Z6796 u88 88),Z2354,Z2354⟩,⟨Z3119,(R Z7528 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z693,(R (R Z5238 u38 38) u102 102),Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6336,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6894,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3253 127),Z7661,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z961,(R (R Z5737 u32 32) u96 96),Z961,Z961⟩,⟨Z2065,Z6520,Z2065,Z2065⟩,⟨(R u63 Z2808 63),Z7124,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3771,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1174,Z5988,Z1174,Z1174⟩,⟨Z2187,Z6707,Z2187,Z2187⟩,⟨Z3003,(R Z7407 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4855 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u12 Z1404 12),Z6132,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2387,Z6820,Z2387,Z2387⟩,⟨Z3183,(R Z7553 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z714,(R (R Z5432 u32 32) u96 96),Z714,Z714⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6366 u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2609 49),(R Z6957 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3270 63),Z7686,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3613,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z988,(R (R Z5792 u38 38) u102 102),Z988,Z988⟩,⟨(R Z2109 u33 33),Z6548,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2872,Z7151,Z2872,Z2872⟩⟩,⟨⟨Z366,Z3830,Z366,Z366⟩,⟨(R u26 Z1238 26),Z6022,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 Z2274 108),(R Z6734 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3049 127),Z7458,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u12 Z586 12),Z5070,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1469,(R Z6238 u88 88),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6838,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3213,Z7587,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5480 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6400 u88 88),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u36 Z2664 36),Z6997,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3326,Z7717,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3445,Z7758,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z5627,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2004,Z6446,Z2004,Z2004⟩,⟨(R u49 Z2705 49),(R Z7084 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3686,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1051 86),(R (R Z5816 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2145,Z6599,Z2145,Z2145⟩,⟨(R Z2910 u88 88),Z7329,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1307 26),Z6064,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2339,Z6777,Z2339,Z2339⟩,⟨(R u108 Z3105 108),(R Z7512 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5160 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,Z6292,Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6870,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),Z7645,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3510,Z7839,(R u82 (R u65 Z67 65) 82)⟩,⟨Z935,(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),Z935,Z935⟩,⟨(R u36 Z2035 36),Z6484,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7109,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z275,Z3735,Z275,Z275⟩,⟨(R u86 Z1122 86),Z5958,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2171,Z6671,Z2171,Z2171⟩,⟨Z2961,Z7359,Z2961,Z2961⟩⟩,⟨⟨(R u26 Z465 26),Z4812,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1381,Z6112,Z1381,Z1381⟩,⟨Z2361,(R Z6802 u88 88),Z2361,Z2361⟩,⟨(R u63 Z3140 63),(R Z7535 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,(R (R Z5264 u32 32) u96 96),Z702,Z702⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6342,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6918 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3257 127),Z7667,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z965 u81 81),(R (R Z5742 u32 32) u96 96),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6528,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2834 127),Z7128,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z5994,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2214 u44 44),Z6713,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3013 u90 90),Z7424,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4868 u38 38) u102 102),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u12 Z1414 12),Z6148,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R Z2396 u102 102),Z6825,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3194,(R Z7562 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z718,(R (R Z5445 u38 38) u102 102),Z718,Z718⟩,⟨(R Z1817 u97 97),(R Z6374 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2623 113),Z6973,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),Z7691,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z179,Z3637,Z179,Z179⟩,⟨(R Z996 u18 18),(R (R Z5798 u38 38) u102 102),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2115,Z6559,Z2115,Z2115⟩,⟨Z2880,Z7159,Z2880,Z2880⟩⟩,⟨⟨Z375,Z3845,Z375,Z375⟩,⟨Z1277,Z6027,Z1277,Z1277⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6739,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3057 127),(R Z7490 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R (R Z5118 u38 38) u102 102),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1478,Z6248,Z1478,Z1478⟩,⟨(R Z2476 u44 44),Z6842,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3217,Z7602,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z744 79),Z5503,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6406,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2669,Z7019,Z2669,Z2669⟩,⟨Z3373,Z7728,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3456,Z7767,Z35⟩,⟨(R u79 Z786 79),(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2010,Z6452,Z2010,Z2010⟩,⟨(R u113 Z2727 113),(R Z7088 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3699,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1058 86),Z5864,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2155,Z6618,Z2155,Z2155⟩,⟨(R u49 Z2921 49),Z7335,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z6080,Z1341,Z1341⟩,⟨Z2343,Z6782,Z2343,Z2343⟩,⟨(R u108 Z3109 108),(R Z7518 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z676,(R (R Z5164 u38 38) u102 102),Z676,Z676⟩,⟨Z1536,Z6302,Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z6880,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3242 63),Z7650,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3521,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z941 u17 17),(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2039,Z6492,Z2039,Z2039⟩,⟨Z2781,Z7115,Z2781,Z2781⟩⟩,⟨⟨(R u86 Z285 86),Z3759,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1135,Z5970,Z1135,Z1135⟩,⟨(R u108 Z2175 108),Z6692,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u26 Z2980 26),Z7387,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4837,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1390,Z6120,Z1390,Z1390⟩,⟨(R Z2373 u38 38),Z6806,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3154 127),(R Z7539 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z706,(R (R Z5277 u38 38) u102 102),Z706,Z706⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6350 u88 88),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2575 113),Z6934,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3261 127),Z7672,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z139,Z3575,Z139,Z139⟩,⟨Z970,(R (R Z5747 u32 32) u96 96),Z970,Z970⟩,⟨(R (R Z2082 u100 100) u102 102),Z6535,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),Z7134,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3811,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1192,Z6000,Z1192,Z1192⟩,⟨(R u108 Z2223 108),Z6720,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3017 u90 90),Z7431,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4872 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6160,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2400 u102 102),Z6829,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3199,(R Z7566 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z722,Z5453,Z722,Z722⟩,⟨(R u36 Z1824 36),(R Z6388 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2634 113),Z6979,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R Z3316 u96 96),Z7698,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3652,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1004,(R (R Z5802 u38 38) u102 102),Z1004,Z1004⟩,⟨Z2125,Z6564,Z2125,Z2125⟩,⟨Z2885,Z7169,Z2885,Z2885⟩⟩,⟨⟨Z386,Z3858,Z386,Z386⟩,⟨(R (R Z1285 u81 81) u90 90),Z6038,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2295,Z6745,Z2295,Z2295⟩,⟨Z3068,(R Z7498 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,Z6256,Z1490,Z1490⟩,⟨(R u108 Z2491 108),Z6847,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3221,Z7631,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,Z6411,Z1911,Z1911⟩,⟨Z2684,Z7035,Z2684,Z2684⟩,⟨Z3392,Z7734,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,Z7740,(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R (R Z5605 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6436,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2695,Z7065,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z199 1),Z3666,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u82 Z1012 82),(R (R Z5809 u38 38) u102 102),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2134 u97 97),Z6576,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2897,Z7304,Z2897,Z2897⟩⟩,⟨⟨(R Z400 u88 88),Z3866,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1292 26),Z6050,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2326,Z6767,Z2326,Z2326⟩,⟨(R Z3094 u44 44),(R Z7504 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5144 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z6278,Z1495,Z1495⟩,⟨Z2504,Z6854,Z2504,Z2504⟩,⟨Z3226,Z7636,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,Z7791,(R u1 Z42 1)⟩,⟨(R u86 (R u82 Z903 82) 86),(R (R Z5660 u32 32) u96 96),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2022,Z6460,Z2022,Z2022⟩,⟨(R u113 Z2739 113),(R Z7094 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3713,Z247,Z247⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5914,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u108 Z2163 108),Z6638,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2946 113),Z7342,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4773 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,Z6096,Z1362,Z1362⟩,⟨Z2349,(R Z6793 u88 88),Z2349,Z2349⟩,⟨(R u108 Z3114 108),(R Z7524 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z690,Z5210,Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6311,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6889,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3250 127),Z7658,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3545,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z951,(R (R Z5734 u32 32) u96 96),Z951,Z951⟩,⟨Z2050,Z6504,Z2050,Z2050⟩,⟨(R u86 Z2797 86),Z7120,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1155,Z5982,Z1155,Z1155⟩,⟨Z2180,Z6703,Z2180,Z2180⟩,⟨Z2994,(R Z7401 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4852 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1398 26),Z6128,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2381,Z6817,Z2381,Z2381⟩,⟨(R u127 Z3166 127),(R Z7549 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z711,(R (R Z5284 u38 38) u102 102),Z711,Z711⟩,⟨Z1809,(R Z6360 u88 88),Z1809,Z1809⟩,⟨(R u49 Z2596 49),(R Z6952 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3266 63),Z7683,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3593,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨Z979,(R (R Z5752 u32 32) u96 96),Z979,Z979⟩,⟨(R Z2105 u33 33),Z6544,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2855,Z7142,Z2855,Z2855⟩⟩,⟨⟨Z357,Z3826,Z357,Z357⟩,⟨(R (R Z1208 u22 22) u32 32),Z6018,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2241,Z6728,Z2241,Z2241⟩,⟨(R u63 Z3025 63),Z7444,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4902,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,Z6167,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6835,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,Z7575,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5461 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1834 36),(R Z6395 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2655 36),Z6992,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3323,Z7714,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3436,Z7753,(R u65 Z19 65)⟩,⟨Z758,(R (R Z5620 u38 38) u102 102),Z758,Z758⟩,⟨Z1977,Z6442,Z1977,Z1977⟩,⟨(R Z2699 u100 100),Z7075,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3682,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5813 u38 38) u102 102),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2142,Z6591,Z2142,Z2142⟩,⟨(R Z2907 u88 88),(R Z7314 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z404 u88 88),Z3875,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1300 26),Z6060,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2330,Z6773,Z2330,Z2330⟩,⟨Z3099,(R Z7509 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5157 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z6286,Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z6866,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3232 63),Z7641,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3501,Z7816,(R u82 (R u65 Z64 65) 82)⟩,⟨Z922,(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),Z922,Z922⟩,⟨Z2028,Z6478,Z2028,Z2028⟩,⟨Z2750,Z7106,Z2750,Z2750⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3721,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5946,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2168,Z6663,Z2168,Z2168⟩,⟨(R u113 Z2955 113),Z7351,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4802 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,Z6106,Z1370,Z1370⟩,⟨Z2355,(R Z6797 u88 88),Z2355,Z2355⟩,⟨Z3124,(R Z7529 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z694,(R (R Z5247 u32 32) u96 96),Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6338,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2568 113),Z6895,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),Z7663,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3551,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z962,(R (R Z5739 u32 32) u96 96),Z962,Z962⟩,⟨Z2066,Z6522,Z2066,Z2066⟩,⟨(R u63 Z2814 63),Z7125,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z5990,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,Z6708,Z2189,Z2189⟩,⟨Z3005,(R Z7408 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4856 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 (R u12 Z1408 12) 26),Z6136,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨Z2390,Z6821,Z2390,Z2390⟩,⟨Z3188,(R Z7554 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z715,Z5440,Z715,Z715⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6367 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2610 49),Z6970,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3272 63),Z7687,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3620,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z989,(R (R Z5795 u38 38) u102 102),Z989,Z989⟩,⟨Z2110,Z6555,Z2110,Z2110⟩,⟨Z2875,Z7155,Z2875,Z2875⟩⟩,⟨⟨Z369,Z3831,Z369,Z369⟩,⟨(R u26 Z1241 26),Z6023,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u108 Z2280 108),Z6736,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3050 127),Z7471,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z5090,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨Z1470,Z6242,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6839,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,Z7588,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z741 15),Z5484,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u36 Z1844 36) u44 44),Z6402,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2665,Z6998,Z2665,Z2665⟩,⟨Z3327,Z7719,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,Z7763,(R u65 Z25 65)⟩,⟨(R u15 (R u12 Z763 12) 15),Z5643,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2006,Z6447,Z2006,Z2006⟩,⟨(R u49 Z2706 49),(R Z7085 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1052 86),Z5843,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2146,Z6600,Z2146,Z2146⟩,⟨(R Z2911 u88 88),Z7331,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z6067,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2340,Z6778,Z2340,Z2340⟩,⟨Z3106,(R Z7514 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5161 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),(R Z6294 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2527 113),Z6871,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),Z7646,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3515,Z7841,(R u65 Z68 65)⟩,⟨(R Z938 u17 17),(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u36 Z2036 36),Z6486,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7111,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z276 86),Z3746,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5960,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2172,Z6672,Z2172,Z2172⟩,⟨Z2965,Z7361,Z2965,Z2965⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z4827 u32 32) u96 96),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨Z1382,(R Z6114 u88 88),Z1382,Z1382⟩,⟨Z2364,(R Z6803 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3151 127),(R Z7536 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z703,(R (R Z5265 u32 32) u96 96),Z703,Z703⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6344,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2572 113),Z6920,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3258 127),Z7669,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3569,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z966 u81 81),(R (R Z5744 u32 32) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6530,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2837 127),Z7130,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3795,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1181,Z5995,Z1181,Z1181⟩,⟨(R u108 Z2217 108),Z6715,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3014 u90 90),Z7426,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4869 u38 38) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1429,Z6156,Z1429,Z1429⟩,⟨Z2397,Z6826,Z2397,Z2397⟩,⟨Z3195,(R Z7563 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z719,Z5449,Z719,Z719⟩,⟨(R u36 Z1819 36),(R Z6376 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2624 113),Z6974,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),Z7693,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3639,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u82 Z998 82),(R (R Z5799 u38 38) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2116,Z6560,Z2116,Z2116⟩,⟨Z2882,Z7160,Z2882,Z2882⟩⟩,⟨⟨Z378,Z3847,Z378,Z378⟩,⟨Z1280,Z6028,Z1280,Z1280⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6741,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3061 127),(R Z7491 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z5126,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1479,Z6250,Z1479,Z1479⟩,⟨(R Z2477 u44 44),Z6844,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3218,Z7604,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z745 79),Z5507,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6407,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2678,Z7021,Z2678,Z2678⟩,⟨Z3375,Z7729,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3458,Z7768,(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R (R Z5655 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2013,Z6454,Z2013,Z2013⟩,⟨(R u113 Z2731 113),(R Z7089 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3701,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1059 86),Z5866,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2156,Z6619,Z2156,Z2156⟩,⟨(R u49 Z2927 49),Z7336,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4757 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z6088,Z1343,Z1343⟩,⟨Z2344,Z6783,Z2344,Z2344⟩,⟨Z3110,(R Z7519 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z679,Z5167,Z679,Z679⟩,⟨(R u86 Z1546 86),Z6304,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6881,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3244 63),Z7651,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z88,Z88⟩,⟨(R Z943 u17 17),(R (R Z5728 u32 32) u96 96),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2040,Z6494,Z2040,Z2040⟩,⟨(R u86 Z2783 86),Z7116,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u86 Z287 86),Z3760,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1136,Z5972,Z1136,Z1136⟩,⟨(R u108 Z2176 108),Z6696,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u26 Z2981 26),Z7392,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4838 u32 32) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1392,Z6122,Z1392,Z1392⟩,⟨Z2375,Z6808,Z2375,Z2375⟩,⟨(R u127 Z3162 127),(R Z7542 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z707,(R (R Z5278 u38 38) u102 102),Z707,Z707⟩,⟨Z1765,(R Z6352 u88 88),Z1765,Z1765⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6947 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3262 127),Z7674,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,⟨Z975,(R (R Z5748 u32 32) u96 96),Z975,Z975⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z7135,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3813,Z349,Z349⟩,⟨Z1201,Z6004,Z1201,Z1201⟩,⟨(R u108 Z2224 108),Z6721,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3018,Z7432,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4873 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6162,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2401,Z6830,Z2401,Z2401⟩,⟨Z3200,Z7567,Z3200,Z3200⟩⟩,⟨⟨Z723,(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102),Z723,Z723⟩,⟨(R u36 Z1825 36),(R Z6389 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2635 113),Z6980,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,Z7702,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3654,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1005,(R (R Z5803 u38 38) u102 102),Z1005,Z1005⟩,⟨Z2128,Z6566,Z2128,Z2128⟩,⟨Z2886,Z7170,Z2886,Z2886⟩⟩,⟨⟨Z390,Z3860,Z390,Z390⟩,⟨(R (R Z1286 u81 81) u90 90),Z6040,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2300,Z6746,Z2300,Z2300⟩,⟨Z3071,(R Z7500 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5140 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,Z6260,Z1491,Z1491⟩,⟨(R u108 Z2493 108),Z6848,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3222,Z7632,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5600 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,Z6412,Z1912,Z1912⟩,⟨Z2686,(R Z7054 u88 88),Z2686,Z2686⟩,⟨Z3393,Z7735,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z7748,(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R (R Z5606 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6438,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z2696 u100 100),Z7067,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3668,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1016,(R (R Z5810 u38 38) u102 102),Z1016,Z1016⟩,⟨(R Z2135 u97 97),Z6580,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2899,(R Z7308 u88 88),Z2899,Z2899⟩⟩,⟨⟨Z401,Z3868,Z401,Z401⟩,⟨(R u26 Z1294 26),Z6052,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2327,Z6768,Z2327,Z2327⟩,⟨(R Z3095 u44 44),(R Z7505 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5145 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z6280,Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6855,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3227,Z7637,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,Z7793,(R u1 Z44 1)⟩,⟨(R u86 (R u82 Z909 82) 86),(R (R Z5661 u32 32) u96 96),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2024,Z6464,Z2024,Z2024⟩,⟨(R u113 Z2743 113),Z7095,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3716,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5915,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u108 Z2164 108),Z6640,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2947 113),Z7343,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4775 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,Z6098,Z1364,Z1364⟩,⟨Z2351,(R Z6794 u88 88),Z2351,Z2351⟩,⟨(R u108 Z3116 108),(R Z7525 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z691,(R (R Z5211 u32 32) u96 96),Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6312,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6890,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3251 127),Z7659,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z952,(R (R Z5735 u32 32) u96 96),Z952,Z952⟩,⟨(R Z2054 u38 38),Z6512,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2800 u102 102),Z7121,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,Z5984,Z1167,Z1167⟩,⟨Z2181,Z6704,Z2181,Z2181⟩,⟨Z2997,(R Z7404 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4853 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u12 Z1402 12),Z6130,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2384,Z6818,Z2384,Z2384⟩,⟨Z3175,(R Z7550 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z712,Z5304,Z712,Z712⟩,⟨Z1810,(R Z6362 u88 88),Z1810,Z1810⟩,⟨(R u49 Z2597 49),(R Z6955 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3267 63),Z7684,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3595,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z980,(R (R Z5789 u38 38) u102 102),Z980,Z980⟩,⟨(R Z2107 u33 33),Z6546,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2859,Z7144,Z2859,Z2859⟩⟩,⟨⟨Z359,Z3828,Z359,Z359⟩,⟨Z1235,Z6019,Z1235,Z1235⟩,⟨(R u108 Z2269 108),Z6730,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3037 63),Z7446,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5062 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1465,Z6168,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6836,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3211,Z7577,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5462 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1837 36),(R Z6396 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2661 36),Z6994,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3324,Z7715,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,Z7755,(R u65 Z20 65)⟩,⟨(R u15 (R u12 Z759 12) 15),(R (R Z5621 u38 38) u102 102),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2001,Z6444,Z2001,Z2001⟩,⟨Z2700,Z7081,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3683,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5814 u38 38) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2143,Z6592,Z2143,Z2143⟩,⟨(R Z2908 u88 88),(R Z7317 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z405 u88 88),Z3879,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1301 26),Z6062,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2331,Z6775,Z2331,Z2331⟩,⟨(R u108 Z3100 108),(R Z7510 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5158 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1506 26),Z6288,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6867,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3233 63),Z7642,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,Z7831,(R u65 Z65 65)⟩,⟨Z924,(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),Z924,Z924⟩,⟨Z2029,Z6482,Z2029,Z2029⟩,⟨Z2753,Z7107,Z2753,Z2753⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3724,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5954,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2169,Z6664,Z2169,Z2169⟩,⟨(R u113 Z2956 113),Z7356,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,Z4807,Z455,Z455⟩,⟨Z1371,Z6108,Z1371,Z1371⟩,⟨Z2358,(R Z6799 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3127 63),(R Z7530 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z695,(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102),Z695,Z695⟩,⟨Z1712,Z6339,Z1712,Z1712⟩,⟨(R u113 Z2569 113),Z6898,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3255 127),Z7664,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z963,(R (R Z5740 u32 32) u96 96),Z963,Z963⟩,⟨Z2076,Z6524,Z2076,Z2076⟩,⟨(R u63 Z2815 63),Z7126,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),Z5991,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2211 u44 44),Z6710,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3008,Z7422,Z3008,Z3008⟩⟩,⟨⟨Z512,(R (R Z4857 u32 32) u96 96),Z512,Z512⟩,⟨(R u26 Z1409 26),Z6140,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2393,Z6822,Z2393,Z2393⟩,⟨Z3189,(R Z7556 u88 88),Z3189,Z3189⟩⟩,⟨⟨Z716,Z5441,Z716,Z716⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6368 u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2621 113),Z6971,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),Z7688,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3632,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z990,(R (R Z5796 u38 38) u102 102),Z990,Z990⟩,⟨Z2112,Z6556,Z2112,Z2112⟩,⟨Z2877,Z7156,Z2877,Z2877⟩⟩,⟨⟨Z372,Z3832,Z372,Z372⟩,⟨Z1273,Z6024,Z1273,Z1273⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6737,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3051 127),Z7473,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R (R Z5091 u32 32) u96 96),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1471,Z6244,Z1471,Z1471⟩,⟨Z2454,Z6840,Z2454,Z2454⟩,⟨Z3215,Z7594,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z742 79),Z5486,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6403,Z1871,Z1871⟩,⟨(R u36 Z2666 36),Z7000,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3328,Z7720,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z7765,(R u65 Z28 65)⟩,⟨(R u15 (R u12 Z765 12) 15),Z5644,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2007,Z6448,Z2007,Z2007⟩,⟨(R u49 Z2707 49),(R Z7086 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1053 86),Z5851,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2153,Z6608,Z2153,Z2153⟩,⟨Z2912,Z7332,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z3883,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z6068,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2341,(R Z6779 u88 88),Z2341,Z2341⟩,⟨(R u108 Z3107 108),(R Z7515 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z669,(R (R Z5162 u38 38) u102 102),Z669,Z669⟩,⟨(R u86 Z1534 86),(R Z6296 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),Z6873,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3239 63),Z7648,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3517,Z7850,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z939 u17 17),(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u36 Z2037 36),Z6488,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7112,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z281 86),Z3756,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1129,Z5966,Z1129,Z1129⟩,⟨(R u108 Z2173 108),Z6690,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2977,Z7382,Z2977,Z2977⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4829 u38 38) u102 102),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1388,(R Z6116 u88 88),Z1388,Z1388⟩,⟨Z2367,(R Z6804 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3152 127),(R Z7537 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z704,(R (R Z5266 u32 32) u96 96),Z704,Z704⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6346,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2573 113),Z6929,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3259 127),Z7670,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z967 u81 81),(R (R Z5745 u32 32) u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2080 u102 102),Z6532,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2840 127),Z7131,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1188,Z5996,Z1188,Z1188⟩,⟨(R u108 Z2218 108),(R Z6717 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3015 u90 90),Z7427,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4870 u38 38) u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6158,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2398 u102 102),Z6827,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3196,(R Z7564 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z720,Z5450,Z720,Z720⟩,⟨(R u36 Z1821 36),(R Z6380 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2632 113),Z6975,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3296 127),Z7694,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3641,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z999 82),(R (R Z5800 u38 38) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2119,Z6562,Z2119,Z2119⟩,⟨Z2883,Z7162,Z2883,Z2883⟩⟩,⟨⟨Z380,Z3848,Z380,Z380⟩,⟨(R (R Z1282 u81 81) u90 90),Z6030,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6742,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3062 127),(R Z7492 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,(R (R Z5127 u32 32) u96 96),Z618,Z618⟩,⟨Z1480,Z6252,Z1480,Z1480⟩,⟨Z2478,Z6845,Z2478,Z2478⟩,⟨Z3219,Z7617,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5587 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6408,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2680,Z7026,Z2680,Z2680⟩,⟨Z3378,Z7730,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3460,Z7779,(R u1 Z37 1)⟩,⟨(R u79 Z793 79),(R (R Z5656 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,Z6456,Z2015,Z2015⟩,⟨(R u113 Z2732 113),(R Z7091 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1063,Z5867,Z1063,Z1063⟩,⟨(R Z2157 u44 44),Z6620,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2932 49),Z7339,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4765,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1349,Z6090,Z1349,Z1349⟩,⟨Z2345,Z6784,Z2345,Z2345⟩,⟨(R u108 Z3111 108),(R Z7520 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z685,Z5175,Z685,Z685⟩,⟨(R (R Z1549 u90 90) u96 96),Z6306,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2541,Z6882,Z2541,Z2541⟩,⟨(R u63 Z3247 63),Z7653,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z948,(R (R Z5729 u32 32) u96 96),Z948,Z948⟩,⟨(R u36 Z2047 36),Z6496,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u86 Z2788 86),Z7117,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z290 86),Z3761,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1142,(R Z5974 u88 88),Z1142,Z1142⟩,⟨(R u108 Z2177 108),Z6698,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u26 Z2984 26),Z7395,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z492,(R (R Z4840 u38 38) u102 102),Z492,Z492⟩,⟨Z1393,Z6123,Z1393,Z1393⟩,⟨Z2377,Z6809,Z2377,Z2377⟩,⟨(R u127 Z3163 127),(R Z7543 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,(R (R Z5279 u38 38) u102 102),Z708,Z708⟩,⟨(R u36 Z1770 36),(R Z6354 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6948 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3263 127),Z7675,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3579,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z976,(R (R Z5749 u32 32) u96 96),Z976,Z976⟩,⟨Z2084,Z6538,Z2084,Z2084⟩,⟨(R u127 Z2849 127),Z7136,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3816,Z353,Z353⟩,⟨(R (R Z1203 u22 22) u32 32),Z6008,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u108 Z2225 108),Z6722,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3019 63),Z7433,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4874 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6164,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6831,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3201,Z7568,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5457 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1828 36),(R Z6390 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2636 113),Z6981,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,Z7708,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3656,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1006,(R (R Z5806 u38 38) u102 102),Z1006,Z1006⟩,⟨(R Z2130 u97 97),Z6567,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2888,Z7171,Z2888,Z2888⟩⟩,⟨⟨Z392,Z3861,Z392,Z392⟩,⟨(R Z1287 u81 81),Z6044,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2313,Z6747,Z2313,Z2313⟩,⟨Z3086,(R Z7501 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5141 u32 32) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1492,Z6262,Z1492,Z1492⟩,⟨Z2494,Z6849,Z2494,Z2494⟩,⟨Z3223,Z7633,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5601 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1913,Z6416,Z1913,Z1913⟩,⟨Z2688,Z7057,Z2688,Z2688⟩,⟨Z3394,Z7737,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3433,Z7751,(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R (R Z5607 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6439,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R Z2697 u100 100),(R Z7068 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3670,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1021 u88 88),(R (R Z5811 u38 38) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2136,Z6588,Z2136,Z2136⟩,⟨Z2902,(R Z7309 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R Z402 u88 88),Z3873,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1295 26),Z6054,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2328,Z6769,Z2328,Z2328⟩,⟨(R Z3096 u44 44),(R Z7506 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5146 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z6282,Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z6860,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3228,Z7639,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7794,(R u65 Z62 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5662 u32 32) u96 96),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2025,Z6466,Z2025,Z2025⟩,⟨(R u113 Z2744 113),Z7096,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3718,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u86 Z1111 86),Z5942,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u108 Z2165 108),Z6644,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2952 113),Z7349,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4780,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,Z6099,Z1366,Z1366⟩,⟨Z2352,(R Z6795 u88 88),Z2352,Z2352⟩,⟨(R u108 Z3117 108),(R Z7527 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z692,(R (R Z5236 u32 32) u96 96),Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6316,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z6891,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3252 127),Z7660,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R (R Z5736 u32 32) u96 96),Z960,Z960⟩,⟨Z2064,Z6518,Z2064,Z2064⟩,⟨Z2806,Z7122,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3769,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,Z5986,Z1168,Z1168⟩,⟨Z2182,Z6706,Z2182,Z2182⟩,⟨Z3002,(R Z7405 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4854 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1403,Z6131,Z1403,Z1403⟩,⟨Z2386,Z6819,Z2386,Z2386⟩,⟨Z3177,(R Z7551 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z713,Z5431,Z713,Z713⟩,⟨Z1811,(R Z6364 u88 88),Z1811,Z1811⟩,⟨(R u49 Z2598 49),(R Z6956 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3269 63),Z7685,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3596,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z987,(R (R Z5791 u38 38) u102 102),Z987,Z987⟩,⟨(R Z2108 u33 33),Z6547,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2871,Z7149,Z2871,Z2871⟩⟩,⟨⟨Z365,Z3829,Z365,Z365⟩,⟨(R u26 Z1236 26),Z6020,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2271 108),Z6732,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3045 127),Z7450,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5064 u38 38) u102 102),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1468,Z6234,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6837,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3212,Z7581,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5463 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z6398 u88 88),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u36 Z2663 36),Z6995,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3325,Z7716,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,Z7756,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R (R Z5623 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,Z6445,Z2002,Z2002⟩,⟨(R u49 Z2701 49),(R Z7083 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5815 u38 38) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2144,Z6596,Z2144,Z2144⟩,⟨(R Z2909 u88 88),(R Z7319 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨(R u26 Z1304 26),Z6063,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2338,Z6776,Z2338,Z2338⟩,⟨Z3101,(R Z7511 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5159 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1507 26),Z6290,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2525 113),Z6868,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),Z7643,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z7837,(R u65 Z66 65)⟩,⟨Z934,(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),Z934,Z934⟩,⟨Z2030,Z6483,Z2030,Z2030⟩,⟨(R Z2775 u22 22),Z7108,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3733,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5956,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2170,Z6668,Z2170,Z2170⟩,⟨(R u113 Z2958 113),Z7358,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,Z4808,Z459,Z459⟩,⟨Z1375,Z6110,Z1375,Z1375⟩,⟨Z2360,(R Z6800 u88 88),Z2360,Z2360⟩,⟨(R u63 Z3128 63),(R Z7532 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R (R Z5261 u32 32) u96 96),Z697,Z697⟩,⟨(R (R Z1737 u33 33) u38 38),Z6340,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2570 113),Z6900,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3256 127),Z7666,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z964 u81 81),(R (R Z5741 u32 32) u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6526,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z2826 63),Z7127,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3793,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z5992,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2212 u44 44),Z6712,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3012,Z7423,Z3012,Z3012⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4858 u32 32) u96 96),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u26 (R u12 Z1410 12) 26),Z6144,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨(R Z2395 u102 102),Z6823,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3191,(R Z7561 u88 88),Z3191,Z3191⟩⟩,⟨⟨Z717,(R (R Z5443 u32 32) u96 96),Z717,Z717⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6372 u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2622 113),Z6972,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),Z7690,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z173,Z3635,Z173,Z173⟩,⟨Z995,(R (R Z5797 u38 38) u102 102),Z995,Z995⟩,⟨Z2113,Z6558,Z2113,Z2113⟩,⟨Z2878,Z7157,Z2878,Z2878⟩⟩,⟨⟨Z373,Z3842,Z373,Z373⟩,⟨Z1274,Z6026,Z1274,Z1274⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6738,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3056 127),(R Z7489 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z5116 u32 32) u96 96),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1473,Z6246,Z1473,Z1473⟩,⟨(R Z2475 u44 44),Z6841,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3216,Z7596,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z743 79),Z5500,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6404,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u36 Z2667 36),Z7006,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3372,Z7727,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3454,Z7766,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z767 15),Z5650,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2009,Z6450,Z2009,Z2009⟩,⟨(R u49 Z2719 49),(R Z7087 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1057 86),Z5863,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2154,Z6616,Z2154,Z2154⟩,⟨(R u49 Z2920 49),Z7333,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3885,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z6072,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2342,Z6781,Z2342,Z2342⟩,⟨Z3108,(R Z7516 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z671,(R (R Z5163 u38 38) u102 102),Z671,Z671⟩,⟨(R u86 Z1535 86),Z6298,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z6878,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),Z7649,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,Z7852,(R u65 Z70 65)⟩,⟨(R Z940 u17 17),(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2038,Z6490,Z2038,Z2038⟩,⟨(R (R Z2779 u22 22) u38 38),Z7114,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z284,Z3758,Z284,Z284⟩,⟨Z1130,Z5968,Z1130,Z1130⟩,⟨(R u108 Z2174 108),Z6691,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u26 Z2978 26),Z7385,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4836,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1389,Z6118,Z1389,Z1389⟩,⟨(R Z2370 u38 38),(R Z6805 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3153 127),(R Z7538 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,(R (R Z5267 u32 32) u96 96),Z705,Z705⟩,⟨(R (R Z1762 u97 97) u100 100),Z6348,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6932 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3260 127),Z7671,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z969 u81 81),(R (R Z5746 u32 32) u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2081 u100 100),Z6534,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2841 127),Z7133,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1189,Z5998,Z1189,Z1189⟩,⟨(R u108 Z2219 108),Z6719,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3016 u90 90),Z7430,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4871 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6159,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2399 u102 102),Z6828,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3197,(R Z7565 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z721,Z5451,Z721,Z721⟩,⟨(R u36 Z1822 36),(R Z6386 u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2633 113),Z6978,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3298 127),Z7695,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3649,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u82 Z1000 82),(R (R Z5801 u38 38) u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2121,Z6563,Z2121,Z2121⟩,⟨Z2884,Z7167,Z2884,Z2884⟩⟩,⟨⟨Z383,Z3854,Z383,Z383⟩,⟨(R (R Z1283 u81 81) u90 90),Z6032,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6744,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3063 127),(R Z7494 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z619 15),Z5137,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1482,Z6254,Z1482,Z1482⟩,⟨(R Z2479 u44 44),Z6846,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3220,Z7630,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z747 79),Z5597,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1897 u33 33),Z6410,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2682,Z7031,Z2682,Z2682⟩,⟨Z3380,Z7731,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3462,Z7780,(R u1 Z39 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5657 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2016,Z6458,Z2016,Z2016⟩,⟨(R u113 Z2733 113),(R Z7092 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1075 u81 81),(R Z5899 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2159 u44 44),Z6624,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2940 113),Z7340,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z6091,Z1350,Z1350⟩,⟨Z2347,Z6786,Z2347,Z2347⟩,⟨Z3112,(R Z7521 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z688,Z5178,Z688,Z688⟩,⟨Z1553,Z6308,Z1553,Z1553⟩,⟨(R u49 Z2542 49),Z6883,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),Z7656,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z949,(R (R Z5730 u32 32) u96 96),Z949,Z949⟩,⟨(R u36 Z2048 36),Z6498,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u86 Z2792 86),Z7118,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z295 u102 102),Z3762,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1153,Z5978,Z1153,Z1153⟩,⟨(R u108 Z2178 108),Z6700,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2986,Z7396,Z2986,Z2986⟩⟩,⟨⟨Z503,(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102),Z503,Z503⟩,⟨Z1394,Z6124,Z1394,Z1394⟩,⟨Z2378,Z6815,Z2378,Z2378⟩,⟨(R u127 Z3164 127),(R Z7546 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z709,(R (R Z5281 u38 38) u102 102),Z709,Z709⟩,⟨(R Z1791 u33 33),(R Z6356 u88 88),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2594,(R Z6949 u88 88),Z2594,Z2594⟩,⟨Z3264,Z7677,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3589,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨Z977,(R (R Z5750 u32 32) u96 96),Z977,Z977⟩,⟨Z2096,Z6539,Z2096,Z2096⟩,⟨(R u127 Z2850 127),Z7138,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,Z3817,Z354,Z354⟩,⟨(R (R Z1204 u22 22) u32 32),Z6014,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2229,Z6724,Z2229,Z2229⟩,⟨(R u63 Z3023 63),Z7434,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4875 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6165,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6832,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z7571,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5458 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1830 36),(R Z6391 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2645,Z6982,Z2645,Z2645⟩,⟨Z3320,Z7709,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z194,Z3661,Z194,Z194⟩,⟨(R u82 Z1010 82),(R (R Z5807 u38 38) u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2131 u97 97),Z6568,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2891,Z7172,Z2891,Z2891⟩⟩,⟨⟨Z394,Z3863,Z394,Z394⟩,⟨(R u26 Z1289 26),(R Z6046 u88 88),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2318,Z6764,Z2318,Z2318⟩,⟨Z3089,(R Z7502 u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5142 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,Z6264,Z1493,Z1493⟩,⟨(R u108 Z2497 108),Z6852,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3224,Z7634,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5602 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1917,Z6422,Z1917,Z1917⟩,⟨Z2691,Z7058,Z2691,Z2691⟩,⟨Z3395,Z7738,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41631 ok41631)
