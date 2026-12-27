import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 57349) (lf 57349)) (node (lf 123156108116120) (lf 1116991673835913240) (lf 123156108116120) (lf 123156108116120)) (node (lf 12470404365078690807826) (lf 15033172032) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136355885383860) (lf 9932423188) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 10403029131) (lf 963859940924637212) (lf 10403029131) (lf 10403029131)) (node (lf 103366241173652) (lf 1008905283047260188) (lf 103366241173652) (lf 103366241173652)) (node (lf 121510733439179) (lf 12818571320) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 990910671452045348) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1243008891927830532) (lf 13691805772) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 103916332548252) (lf 1117005965339246638) (lf 103916332548252) (lf 103916332548252)) (node (lf 1925349) (lf 891817740988891178) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 1098981670956531768) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 12080611344) (lf 18143888187405) (lf 18143888187405)) (node (lf 118760746303684) (lf 102266795671606) (lf 118760746303684) (lf 118760746303684)) (node (lf 68727060930667) (lf 1826920) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260743) (lf 118760544075846) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 837753101896597528) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038939215052822) (lf 117661166649416) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 134150351650836) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887797112474035109892) (lf 136352529055790) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424633159703) (lf 927827290380304412) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605853) (lf 972882532268441612) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 103361072824358) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 917571) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 100067638640694) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 105015977410616) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 16375513144) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638229) (lf 136347495432208) (lf 103914654638229) (lf 103914654638229)) (node (lf 129206509461643) (lf 918834387863830582) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211047) (lf 129755190755432) (lf 7584211047) (lf 7584211047)) (node (lf 3293523) (lf 14093713490) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1155205) (lf 102265520603152) (lf 1155205) (lf 1155205)) (node (lf 1548429) (lf 112160387203096) (lf 1548429) (lf 1548429)) (node (lf 66526426882121) (lf 13691125836) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943288) (lf 107756703383588) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892706443) (lf 878304194132918326) (lf 13892706443) (lf 13892706443)) (node (lf 1405189058732695576) (lf 10469900316) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 121510666272924) (lf 990896931314827284) (lf 121510666272924) (lf 121510666272924)) (node (lf 8657969217) (lf 1098997064119549990) (lf 8657969217) (lf 8657969217))) (node (node (lf 48932092846101) (lf 1117015865977405536) (lf 48932092846101) (lf 48932092846101)) (node (lf 8412634141899923931268) (lf 12080513088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 945860937725395004) (lf 7986798663) (lf 7986798663)) (node (lf 3326259) (lf 12617318460) (lf 3326259) (lf 3326259))) (node (node (lf 221199) (lf 117656066375696) (lf 221199) (lf 221199)) (node (lf 59929625468941) (lf 1008908577555349562) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986913395) (lf 93467883945996) (lf 7986913395) (lf 7986913395)) (lf 3408225))) (node (node (node (lf 1253511) (lf 837759151089598488) (lf 1253511) (lf 1253511)) (node (lf 100617462112403) (lf 8265123213309972791320) (lf 100617462112403) (lf 100617462112403)) (node (lf 136904298930377) (lf 14630649946) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846315739) (lf 909834881834975268) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 112161125400640) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 1474606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474265) (lf 12818645028) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260685) (lf 846774593460338738) (lf 3260685) (lf 3260685))) (node (node (lf 3959644179) (lf 83570400100368) (lf 3959644179) (lf 3959644179)) (node (lf 127007486173319) (lf 13825900622) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742795) (lf 13556768842) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 909834883848290372) (lf 3375425) (lf 3375425))) (node (node (lf 1564815) (lf 819738698689396760) (lf 1564815) (lf 1564815)) (node (lf 8707854107422429315212) (lf 1008908579434659898) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 111060070252556) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178861)))) (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 352291) (lf 7379517368183718068248) (lf 352291) (lf 352291)) (node (lf 133605361377491) (lf 1117012562409111616) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 990873288056438804) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 89620667662364) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675319574676) (lf 7379517370382741323804) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003407855819) (lf 122604942049292) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 1062970465587003428) (lf 1056879) (lf 1056879))) (node (node (lf 86321931657349) (lf 963883583041880142) (lf 86321931657349) (lf 86321931657349)) (node (lf 516151) (lf 15033172014) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 105014769811498) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 990899676335603768) (lf 3522845) (lf 3522845))) (node (node (lf 51129237020685) (lf 12214255632) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233317385855918146) (lf 927841584031465526) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930637) (lf 15839518828) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162443) (lf 134153707094086) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 10201071640) (lf 58827831894059) (lf 58827831894059)) (node (lf 118211661586583) (lf 136352864600136) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 103358119854116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13758472331) (lf 102266661527610) (lf 13758472331) (lf 13758472331)) (node (lf 104465887019158) (lf 1116978477548437532) (lf 104465887019158) (lf 104465887019158)) (node (lf 68725718491165) (lf 1062972117002059788) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958111) (lf 972885277557686310) (lf 1958111) (lf 1958111))) (node (node (lf 10268893331) (lf 16644595832) (lf 10268893331) (lf 10268893331)) (node (lf 1663171) (lf 900822192135667770) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1564728) (lf 7852564549) (lf 7852564549)) (node (lf 3195179) (lf 7969876248729490063420) (lf 3195179) (lf 3195179))) (node (node (lf 103914386137229) (lf 1117002666804314128) (lf 103914386137229) (lf 103914386137229)) (node (lf 8634058123378647646346) (lf 12214730806) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449731119) (lf 666609714423037964) (lf 7449731119) (lf 7449731119)) (node (lf 3211609) (lf 14496366680) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221601413) (lf 112161125400592) (lf 13221601413) (lf 13221601413)) (node (lf 129754989936780) (lf 918817895189413912) (lf 129754989936780) (lf 129754989936780)) (node (lf 53332287234073) (lf 112158508449868) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303956283609) (lf 120952453529636) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 149534722342924) (lf 100066497790006) (lf 149534722342924) (lf 149534722342924)) (node (lf 67624059232299) (lf 9150566931048665137180) (lf 67624059232299) (lf 67624059232299)) (node (lf 778327) (lf 1062972117538930708) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 108863060230186) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028833030774806) (lf 10939760752) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 98531217821735768226848834) (lf 927851486481334344) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 13153894463) (lf 16577781959) (lf 16577781959)) (node (lf 3211577) (lf 8117540273311982485564) (lf 3211577) (lf 3211577))) (node (node (lf 1319067) (lf 810733705034432536) (lf 1319067) (lf 1319067)) (node (lf 112713566560397) (lf 8265042167208377647162) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896947) (lf 972854491232010252) (lf 7986896947) (lf 7986896947)) (lf 3514795))) (node (node (node (lf 1646745) (lf 13087473688) (lf 1646745) (lf 1646745)) (node (lf 102816619585683) (lf 1008889887736987672) (lf 102816619585683) (lf 102816619585683)) (node (lf 1117015867454570696) (lf 136354475212896) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846119099) (lf 107759119400996) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 1335360) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 927841584031383598) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005191840) (lf 122608700391462) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408145) (lf 115460666966066) (lf 3408145) (lf 3408145))) (node (node (lf 10537361547) (lf 900805692213133328) (lf 10537361547) (lf 10537361547)) (node (lf 8486466154191170060422) (lf 14631207002) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 1098989372571549770) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 120959433146436) (lf 3506497) (lf 3506497))) (node (node (lf 2214830097) (lf 1008889885857529880) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339913230) (lf 13422362688) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250681444) (lf 115458116829196) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 160531180961796) (lf 8043600154838469885976) (lf 160531180961796) (lf 160531180961796)) (node (lf 1089990970954113218) (lf 123153624596544) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 7969876226739257507860) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 113262784528430) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796951) (lf 7527109337371195686940) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029609626) (lf 882810539720867852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 11945787430) (lf 2105595) (lf 2105595))) (node (node (lf 6641530511650192507012) (lf 113262784905294) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 70922862567481) (lf 837769598329110582) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925315) (lf 882810542271004722) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 108858631045176) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280084) (lf 102258876825616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 120410416455883) (lf 100063074844726) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314408012) (lf 990907379560972370) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3490125) (lf 120959835799626) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 89620398407696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 1116976278525181976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191327264458147414166) (lf 9150593976835685220424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295481) (lf 882798990016725028) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 918820095354028164) (lf 1597620) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737953558553) (lf 9150485866255372320796) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890977997) (lf 860290892853379092) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067577) (lf 13556596774) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 981902379597906006) (lf 12282159251) (lf 12282159251)) (node (lf 11953832472922519257092) (lf 102266661896250) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676933) (lf 118760074313784) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 108864268189756) (lf 3326251) (lf 3326251))) (node (node (lf 6936696433977169445004) (lf 14362001424) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 59928551710789) (lf 1008906379606097974) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946281) (lf 76969572335628) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539291) (lf 129757136912476) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617434119) (lf 119857706909712) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 927825094444171288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12691792317210438467608) (lf 123159127523406) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905708437720) (lf 882808885621522468) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1204243) (lf 927848738104918074) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 85770229383196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 105015977410596) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 11409358890) (lf 3227907) (lf 3227907))) (node (node (lf 10805780629) (lf 98966247243792) (lf 10805780629) (lf 10805780629)) (node (lf 98531217821735768159698950) (lf 109963243290696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860044900) (lf 1004423676336767044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473723) (lf 1062952873401057340) (lf 3473723) (lf 3473723))) (node (node (lf 1826977) (lf 7379400274593406222360) (lf 1826977) (lf 1826977)) (node (lf 130306960629957) (lf 9150503897146556252218) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846332147) (lf 7969840193544191967244) (lf 16846332147) (lf 16846332147)) (lf 3260771))) (node (node (node (lf 1812045835) (lf 89620399226904) (lf 1812045835) (lf 1812045835)) (node (lf 8929061901273753084066) (lf 927827290380156956) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9150593986187843141784) (lf 16644014200) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 68727732019261) (lf 13556596772) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7748434236364146507923) (lf 119857706909760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1423172670715281436) (lf 12482723886) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 876645) (lf 778278) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 129754318340146) (lf 3522833) (lf 3522833))) (node (node (lf 14698111123) (lf 376848) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 1474684) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 14497079384) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 8117540277710028996676) (lf 3195205) (lf 3195205))) (node (node (lf 4362346521) (lf 98966247571480) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998051014) (lf 13690830912) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675407239156768868) (lf 129751768203276) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 837753097870065688) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206034056095482002) (lf 112163608428616) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 118757188632596) (lf 16712130775) (lf 16712130775))) (node (node (lf 42333143965709) (lf 1597486) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508503) (lf 837755300114546716) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057755) (lf 12818939916) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 891816085010481190) (lf 2105535) (lf 2105535))) (node (node (lf 810733704834072708) (lf 15033172003) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11806492703664705568800) (lf 927841590876684342) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 14966734898) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 14496235576) (lf 3260709) (lf 3260709))) (node (node (lf 121506572230805) (lf 113254932676624) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410282221707) (lf 8265042165009354391606) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906676941) (lf 1098997069152944216) (lf 15906676941) (lf 15906676941)) (node (lf 3162451) (lf 8707836091368343273546) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630618117) (lf 12080930832) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 7896107267041817853976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1777753) (lf 113263388508236) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 846774590507466788) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3154255887) (lf 12080930928) (lf 3154255887) (lf 3154255887)) (node (lf 1405158271937331224) (lf 918820094212669468) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 123160135155916) (lf 12819005460) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658034801) (lf 852006) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 119857707090010) (lf 14429905047) (lf 14429905047)) (node (lf 125907840344261) (lf 113261777895488) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 1004410481660166204) (lf 7449944167) (lf 7449944167)) (node (lf 3162419) (lf 8117477222917199183932) (lf 3162419) (lf 3162419))) (node (node (lf 8117414155484147122316) (lf 16643981328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59928551710733) (lf 900822184887844922) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 882782497342275596) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293533) (lf 134156257230956) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1237127) (lf 7516741648) (lf 1237127) (lf 1237127)) (node (lf 11289920815357227327522) (lf 136349643374616) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709622509721) (lf 14362214486) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389615731) (lf 990895278289027108) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 1008908582051905594) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 12080119854) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517664) (lf 1564708) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326211) (lf 846774590507515954) (lf 3326211) (lf 3326211))) (node (node (lf 972865490711134356) (lf 927825091356721168) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 127008023060679) (lf 963882482523619404) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860028488) (lf 13289119814) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3244349) (lf 7969885260326791331908) (lf 3244349) (lf 3244349))) (node (node (lf 1826971) (lf 8264843990133075312664) (lf 1826971) (lf 1826971)) (node (lf 1062970472097464516) (lf 123157785346106) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880243) (lf 7969876222341210996748) (lf 16577880243) (lf 16577880243)) (lf 3211625))) (node (node (node (lf 5033287691) (lf 89620667170844) (lf 5033287691) (lf 5033287691)) (node (lf 103915996995733) (lf 98966516006940) (lf 103915996995733) (lf 103915996995733)) (node (lf 67626072694859) (lf 1117015861212676192) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 852004) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182728842672787832836) (lf 10939760704) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107381) (lf 13422362670) (lf 12685107381) (lf 12685107381)) (node (lf 942187) (lf 122610311200806) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 972880879511109688) (lf 3326229) (lf 3326229))) (node (node (lf 8043618171440365453450) (lf 109963242962960) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 119310502125765) (lf 123157382922336) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250155) (lf 14764728412) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 1062957271447568452) (lf 3342661) (lf 3342661))) (node (node (lf 6510092321) (lf 12080840728) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 13825065024) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027414004498612) (lf 8707854071681992327180) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3178869))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 98966248063000) (lf 1335331) (lf 1335331)) (node (lf 12470512451469747699730) (lf 917568) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 93468420816916) (lf 2023543) (lf 2023543))) (node (node (lf 11476770955) (lf 981874339434151964) (lf 11476770955) (lf 11476770955)) (node (lf 134153036538034) (lf 98966516400156) (lf 134153036538034) (lf 134153036538034)) (node (lf 138003542139091) (lf 107764958093380) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 118754235842596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86321931657363) (lf 112161125695564) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564735) (lf 113258019799086) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 12819185706) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 891820483057057848) (lf 3391773) (lf 3391773))) (node (node (lf 33537319477269) (lf 100059853537296) (lf 33537319477269) (lf 33537319477269)) (node (lf 1663051) (lf 9150422830154240180278) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 15838576703) (lf 62129722712141) (lf 62129722712141)) (node (lf 3293511) (lf 120959567364166) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 900803493190172696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311441748167) (lf 119860189937736) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 8117540251321749930004) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887797112474236461060) (lf 13087244334) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 93696104730989123407855638) (lf 10469507100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057741) (lf 990896930777956364) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023663) (lf 1062952873400696870) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 1597552) (lf 5838675991) (lf 5838675991)) (node (lf 680003) (lf 1116992775226589238) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 103360468844600) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 118754235842616) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682645) (lf 8322023440) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058124478226456770) (lf 9150512902146787754038) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211023) (lf 134153237332072) (lf 7584211023) (lf 7584211023)) (node (lf 3342675) (lf 129756465823826) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1220741) (lf 107214866432016) (lf 1220741) (lf 1220741)) (node (lf 1941693) (lf 7896125281440327368728) (lf 1941693) (lf 1941693)) (node (lf 48934106505241) (lf 136353133035596) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950812216) (lf 458788) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706439) (lf 100066497396790) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 136349911810076) (lf 1531963) (lf 1531963)) (node (lf 123160135041180) (lf 1004423673115541524) (lf 123160135041180) (lf 123160135041180)) (node (lf 8657838145) (lf 11408965674) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330428900450345598996) (lf 123156242071648) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1026930679425286276) (lf 136351522422848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 105015977771068) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 129754989428796) (lf 3359031) (lf 3359031))) (node (node (lf 188431) (lf 1117015860944044048) (lf 188431) (lf 188431)) (node (lf 12249124504285601153092) (lf 102262098100282) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8255348851) (lf 97865930522636) (lf 8255348851) (lf 8255348851)) (lf 3440993))) (node (node (node (lf 1646727) (lf 89620398735384) (lf 1646727) (lf 1646727)) (node (lf 133602945179827) (lf 981868289972715544) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709622395033) (lf 136354072559706) (lf 123709622395033) (lf 123709622395033)) (node (lf 16846315707) (lf 13153894436) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 112163272884288) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 123157382692910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961569) (lf 134153237332004) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293453) (lf 107764085456946) (lf 3293453) (lf 3293453))) (node (node (lf 3959644171) (lf 1116976278524854288) (lf 3959644171) (lf 3959644171)) (node (lf 8486466157489772093634) (lf 113261778174030) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 14966931530) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 8707773037675025088580) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 83567179055128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1062970472097415308) (lf 102262903799866) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 7969903243938975268876) (lf 2007157) (lf 2007157)) (lf 3244397)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 417827) (lf 7527091320773662916632) (lf 417827) (lf 417827)) (node (lf 120410953375891) (lf 119855089664064) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 103364025614356) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 13087703086) (lf 11476885643) (lf 11476885643)) (node (lf 134153036538004) (lf 100066027552796) (lf 134153036538004) (lf 134153036538004)) (node (lf 9224371956933029675210) (lf 860280996711710732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 129749620686884) (lf 1007727) (lf 1007727))) (node (node (lf 99516339658901) (lf 1008919579315667022) (lf 99516339658901) (lf 99516339658901)) (node (lf 516143) (lf 917550) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 97862910672946) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 107759119401016) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569877) (lf 1008906378532012048) (lf 51131384569877) (lf 51131384569877)) (node (lf 99739700883462732043010058) (lf 12214337590) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623630630988) (lf 16376127604) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3244363) (lf 972886378143219782) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 10994520702000933650442) (lf 981868287690801176) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 135804116164759) (lf 13422788680) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440393817) (lf 311332) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10537246853) (lf 12080930880) (lf 10537246853) (lf 10537246853)) (node (lf 135252682399922) (lf 109961632350236) (lf 135252682399922) (lf 135252682399922)) (node (lf 12839492374438441861196) (lf 1098983321835044876) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1958079) (lf 1062957271447273510) (lf 1958079) (lf 1958079))) (node (node (lf 10268893319) (lf 1335420) (lf 10268893319) (lf 10268893319)) (node (lf 1728707) (lf 918836590645182522) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 778296) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 8117450201319434911804) (lf 3244331) (lf 3244331))) (node (node (lf 121506572181645) (lf 109959484866576) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478159274122) (lf 136351656640566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 7231790286609372577804) (lf 16040943823) (lf 16040943823)) (node (lf 3277145) (lf 129756868477016) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 113260637044752) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 113259898847256) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526963769369) (lf 1117004866096398412) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284696) (lf 6979780644) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1224996691971784716) (lf 100066497888310) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 67624059232283) (lf 981870488995971100) (lf 67624059232283) (lf 67624059232283)) (node (lf 778319) (lf 14965588004) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 111062083518506) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 136352529088632) (lf 10268893333) (lf 10268893333)) (node (lf 98530627489893313900199942) (lf 13423247432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135255904018630) (lf 13154902084) (lf 135255904018630) (lf 135255904018630)) (node (lf 3277113) (lf 972880880585080892) (lf 3277113) (lf 3277113))) (node (node (lf 1319063) (lf 6715317487938654404632) (lf 1319063) (lf 1319063)) (node (lf 130306960629963) (lf 9150485882748046737466) (lf 130306960629963) (lf 130306960629963)) (node (lf 8255332435) (lf 990868890009927692) (lf 8255332435) (lf 8255332435)) (lf 3162467))) (node (node (node (lf 109961364422788) (lf 1008913529116033048) (lf 109961364422788) (lf 109961364422788)) (node (lf 133603213631667) (lf 1116976278525575192) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008925627905540248) (lf 15033401440) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1130536563082215610) (lf 1062957271447273508) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 12013756563) (lf 548928) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311931) (lf 12214255662) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 122609103093798) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440913) (lf 118759201898546) (lf 3440913) (lf 3440913))) (node (node (lf 12550643867) (lf 10469212176) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 15033860192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 14094426194) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 13154189380) (lf 3522881) (lf 3522881))) (node (node (lf 4362346525) (lf 1116976278525034520) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717255) (lf 1008916274136809536) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675407239156768882) (lf 118756651761676) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 160535408844834) (lf 8264961083723387158552) (lf 160535408844834) (lf 160535408844834)) (node (lf 981902380672499858) (lf 136347495825472) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113038991888536552793096246) (lf 108861583835156) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1155085) (lf 376867) (lf 1155085) (lf 1155085)) (node (lf 65424767508531) (lf 7600896313666168111132) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956382669815962) (lf 1004410478438940684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 103358120001574) (lf 2105591) (lf 2105591))) (node (node (lf 702645114753925252) (lf 14362894422) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11806208975238779568160) (lf 100067638247478) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 891817741525762098) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 13556596792) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280076) (lf 12482723856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129206509478091) (lf 1116992771199598646) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788191944845590604) (lf 115461539561554) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359055) (lf 13556842570) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1089541) (lf 107212584452112) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 83571205734424) (lf 12550758539) (lf 12550758539)) (node (lf 9076798002144061571222) (lf 1008916276016054344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621122617) (lf 11408850980) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1171471) (lf 117659825102934) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 900805695703154716) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 1004406080929234964) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 1062960569982205990) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 1008923977362178134) (lf 14429642899) (lf 14429642899)) (node (lf 97926681079912863791333380) (lf 102266661994554) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 120959097602104) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 8117459208518689669180) (lf 3359023) (lf 3359023))) (node (node (lf 8117288054694580748428) (lf 14630469648) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 42336231399437) (lf 9150593966940080570422) (lf 42336231399437) (lf 42336231399437)) (node (lf 70926084186217) (lf 882782497342259212) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178845) (lf 134155183489116) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4764917767) (lf 123156241842192) (lf 4764917767) (lf 4764917767)) (node (lf 1466419) (lf 117657945423896) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987383320) (lf 13825343566) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 140754200477912) (lf 891816085010481188) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1543675923) (lf 12483584058) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 1116978477817331740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 107764957872164) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 129753781469226) (lf 3285391) (lf 3285391))) (node (node (lf 119307817394325) (lf 819738698689216528) (lf 119307817394325) (lf 119307817394325)) (node (lf 118211393167559) (lf 109963243389000) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960349040712) (lf 107764958167108) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506491) (lf 1098981670956892220) (lf 3506491) (lf 3506491))) (node (node (lf 1269911) (lf 85772107743256) (lf 1269911) (lf 1269911)) (node (lf 121509793800333) (lf 918836586887086138) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 8117414146134136815628) (lf 16443662547) (lf 16443662547)) (lf 3309923))) (node (node (node (lf 2885787659) (lf 98966986522652) (lf 2885787659) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 10469359644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1117015867454455960) (lf 9150593984532266614870) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 70926889558125) (lf 14093533220) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1220629) (lf 123156241842240) (lf 1220629) (lf 1220629)) (node (lf 1423205656265465914) (lf 112155286831150) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 942181) (lf 1826854) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 134152364916786) (lf 3178773) (lf 3178773))) (node (node (lf 12550627467) (lf 100067638165520) (lf 12550627467) (lf 12550627467)) (node (lf 57730333745223) (lf 117659824783446) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 14496292952) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 972885278631592004) (lf 3227973) (lf 3227973))) (node (node (lf 6509830169) (lf 900818891721736216) (lf 6509830169) (lf 6509830169)) (node (lf 999912930287337614) (lf 112157702848576) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641320629) (lf 134149814779916) (lf 136905641320629) (lf 136905641320629)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 30239724199943) (lf 7379535382582227583000) (lf 30239724199943) (lf 30239724199943)) (node (lf 1761367) (lf 7896125307828606435400) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 120956211920916) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887580933094851559428) (lf 117660831105070) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 30239992635415) (lf 9150422815860589019164) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 9396019212) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 12616957990) (lf 2056439) (lf 2056439))) (node (node (lf 810733705035423876) (lf 15033172035) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1597507) (lf 12215287862) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 1004418177570586674) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 14764703800) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230797) (lf 524304) (lf 121506572230797) (lf 121506572230797)) (node (lf 129206375243915) (lf 9150485880549023481910) (lf 129206375243915) (lf 129206375243915)) (node (lf 130307833233612) (lf 120959097700444) (lf 130307833233612) (lf 130307833233612)) (node (lf 3195219) (lf 8707854105766852788298) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2483200005) (lf 13087703056) (lf 2483200005) (lf 2483200005)) (node (lf 1548459) (lf 8265042148516679974936) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 117661435084876) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926621024345) (lf 11945787428) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5301739535) (lf 13087703152) (lf 5301739535) (lf 5301739535)) (node (lf 1405189058732695606) (lf 927827293467426844) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1008927827197264028) (lf 9932890132) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658034785) (lf 15838576678) (lf 8658034785) (lf 8658034785))) (node (node (lf 7896026202252887867526) (lf 1117012567442522202) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 112713432342661) (lf 1474624) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 891817742196850748) (lf 7986815079) (lf 7986815079)) (node (lf 3195187) (lf 115461338054716) (lf 3195187) (lf 3195187))) (node (node (lf 8117414157133615890572) (lf 1015824) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59929625468997) (lf 918836583665762362) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723048) (lf 909804095509151756) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342685) (lf 8707836095766389784658) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1630343) (lf 13087146000) (lf 1630343) (lf 1630343)) (node (lf 11289920813158002606098) (lf 10201563160) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136903762043081) (lf 136353804124246) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389615707) (lf 103361072824356) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422740499) (lf 1008913531397734458) (lf 3422740499) (lf 3422740499)) (node (lf 138001260109995) (lf 109963242962990) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537184) (lf 778276) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 11945836594) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 10200743952) (lf 1269787) (lf 1269787)) (node (lf 118210990497927) (lf 1008918478797406284) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 13288333382) (lf 1925227) (lf 1925227)) (node (lf 3277117) (lf 111063828348996) (lf 3277117) (lf 3277117))) (node (node (lf 1237135) (lf 9150287705672744402968) (lf 1237135) (lf 1237135)) (node (lf 990904631520952460) (lf 12483166266) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315731) (lf 8117450174931155845132) (lf 16846315731) (lf 16846315731)) (lf 3260777))) (node (node (node (lf 2885902347) (lf 918823944650850332) (lf 2885902347) (lf 2885902347)) (node (lf 134702859460787) (lf 900818891990171676) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033349713947) (lf 136347764326512) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 15838576676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243008891927830546) (lf 13423370312) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 103916399665309) (lf 109959484866606) (lf 103916399665309) (lf 103916399665309)) (node (lf 942147) (lf 134155384815654) (lf 942147) (lf 942147)) (node (lf 3424537) (lf 990895278289027128) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 112162266251280) (lf 1286173) (lf 1286173)) (node (lf 13490512069) (lf 12080611440) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 14967079004) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 1098986069003403332) (lf 3162439) (lf 3162439))) (node (node (lf 10805813401) (lf 963869286505037848) (lf 10805813401) (lf 10805813401)) (node (lf 1728595) (lf 1117005965339246656) (lf 1728595) (lf 1728595)) (node (lf 136355885498548) (lf 882786895388770324) (lf 136355885498548) (lf 136355885498548)) (lf 3195253))))) (node (node (node (node (node (lf 155653) (lf 3342711) (lf 155653) (lf 155653)) (node (lf 303139) (lf 6863008534118911098904) (lf 303139) (lf 303139)) (node (lf 12470512453668770955282) (lf 16643981376) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147507) (lf 846758097833099284) (lf 8121147507) (lf 8121147507))) (node (node (lf 13624254603) (lf 1008895937198424092) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319574676) (lf 98966516498460) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003542139083) (lf 120959097626716) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 1062968266563715108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516071190675) (lf 112161125793868) (lf 99516071190675) (lf 99516071190675)) (node (lf 532543) (lf 14362001454) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 11409285162) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 13153894456) (lf 3473693) (lf 3473693))) (node (node (lf 33537319477261) (lf 900819985864507408) (lf 33537319477261) (lf 33537319477261)) (node (lf 50033081294923) (lf 900819985864589366) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930661) (lf 15839256684) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342663) (lf 13288407110) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 918817891968090136) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 123158724870216) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 97859890626596) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246859) (lf 100067639058486) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407757334) (lf 1008892084880932892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555702301) (lf 105012756545548) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023647) (lf 909834881834975270) (lf 2023647) (lf 2023647))) (node (node (lf 3691175943) (lf 16643981347) (lf 3691175943) (lf 3691175943)) (node (lf 1614019) (lf 100067638738998) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 122609103093816) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 129749620686904) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682637) (lf 13422362640) (lf 121506840682637) (lf 121506840682637)) (node (lf 8043708269824413548682) (lf 927841587118587958) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 1099008064269221996) (lf 7584210991) (lf 7584210991)) (node (lf 3359063) (lf 134154512400466) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1613957) (lf 10939269136) (lf 1613957) (lf 1613957)) (node (lf 1941645) (lf 8265060162915189489688) (lf 1941645) (lf 1941645)) (node (lf 66526426882073) (lf 13691224140) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445145505848) (lf 115454224302116) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 113259295359110) (lf 13087719478) (lf 113259295359110) (lf 113259295359110)) (node (lf 33539064487979) (lf 10469998620) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 105013293416468) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 7305793452179133595690) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330573015638421454868) (lf 123158389555296) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1026932878448541828) (lf 12080611392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 1098983325056270396) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 134153036005436) (lf 3424567) (lf 3424567))) (node (node (lf 778263) (lf 136347495825424) (lf 778263) (lf 778263)) (node (lf 121509793849541) (lf 1116994970222854202) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 846753699786588172) (lf 7852679251) (lf 7852679251)) (lf 3473761))) (node (node (node (lf 1253509) (lf 900827138058944536) (lf 1253509) (lf 1253509)) (node (lf 102816485367955) (lf 1008889886931681304) (lf 102816485367955) (lf 102816485367955)) (node (lf 136904298930329) (lf 14630748250) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846250203) (lf 945863679390810148) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161191059) (lf 113260637044800) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 12080611374) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564942040) (lf 14965735462) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326221) (lf 108863597101106) (lf 3326221) (lf 3326221))) (node (node (lf 6107389979) (lf 98966515712016) (lf 6107389979) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 113261778272334) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960491) (lf 1004423676739420234) (lf 7449960491) (lf 7449960491)) (node (lf 3440961) (lf 115461874925636) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 927825091356901400) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 1116994970491748410) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 8117477196528920117260) (lf 68727597867123) (lf 68727597867123)) (lf 3260781)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 7600878297068635340824) (lf 1400995) (lf 1400995)) (node (lf 133605092909203) (lf 123152819290176) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896983) (lf 7969840197942238478356) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624369291) (lf 107214597963822) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 9150404801462079504412) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 860285394758287372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 134148204068900) (lf 974959) (lf 974959))) (node (node (lf 99516071190661) (lf 113260637323342) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564859) (lf 16643981358) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 860290894866645042) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 13288128568) (lf 3440927) (lf 3440927))) (node (node (lf 51131384569869) (lf 100063074762768) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291179273090748661770) (lf 981884780365217846) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314408036) (lf 16375513183) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293515) (lf 115462277578826) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318601250) (lf 1008889885857677336) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 135804116066455) (lf 8265105225299742343240) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 118753161691172) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 112710479093893) (lf 112162266964044) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974220161174) (lf 7896107269240841109532) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12839366271999406604316) (lf 122605478903828) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 9445859000902036996286) (lf 13288128550) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282175639) (lf 1597564) (lf 12282175639) (lf 12282175639)) (node (lf 1613893) (lf 12483723322) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1826872) (lf 6778560549) (lf 6778560549)) (node (lf 3260715) (lf 882808888037507132) (lf 3260715) (lf 3260715))) (node (node (lf 121508719730837) (lf 13690830864) (lf 121508719730837) (lf 121508719730837)) (node (lf 1679437) (lf 12214829110) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 81373255860236) (lf 16040911055) (lf 16040911055)) (node (lf 3391835) (lf 134154915053656) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 1597456) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 8265069170114444247064) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526426767385) (lf 117661569302606) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754200477940) (lf 129749620293668) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 149535729000462) (lf 107214598537270) (lf 149535729000462) (lf 149535729000462)) (node (lf 32439015923739) (lf 9150593952646429409308) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 97862910623780) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 118758665027626) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507029) (lf 702645106632753168) (lf 119307280507029) (lf 119307280507029)) (node (lf 98531217785703672605851654) (lf 963880283500363848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 13154115652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 9002983988851651575868) (lf 3359035) (lf 3359035))) (node (node (lf 1319055) (lf 6862891440528599253016) (lf 1319055) (lf 1319055)) (node (lf 121509793849485) (lf 900822188377571386) (lf 121509793849485) (lf 121509793849485)) (node (lf 7718199347) (lf 76972793724940) (lf 7718199347) (lf 7718199347)) (lf 3195235))) (node (node (node (lf 1138699) (lf 107212585173016) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 1116976278794076184) (lf 133602945163411) (lf 133602945163411)) (node (lf 1117015867454570648) (lf 16643981424) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 68727732084845) (lf 1098986069003108388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161240211) (lf 1597504) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 1116992771199516718) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564909216) (lf 516134) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457297) (lf 120958225186866) (lf 3457297) (lf 3457297))) (node (node (lf 14698127515) (lf 1008892084880637968) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 1474672) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 14093639762) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 129755526299716) (lf 3547567) (lf 3547567))) (node (node (lf 6509830173) (lf 819754098428919832) (lf 6509830173) (lf 6509830173)) (node (lf 113813078204559) (lf 1117002666804314176) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675405039932162148) (lf 120955675049996) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 1315106069256880132) (lf 819738702581776408) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089988771729391762) (lf 8322416704) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 111060607123476) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559947) (lf 1335342) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772698647) (lf 102265050841116) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 891817738975625228) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 458790) (lf 2105583) (lf 2105583))) (node (node (lf 810733705035423890) (lf 14631067738) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 96718788228421268288241696) (lf 900819993112412214) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 12819251250) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 972888576092618808) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 109955995140112) (lf 86322065875085) (lf 86322065875085)) (node (lf 113813212455051) (lf 100063880151094) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314358860) (lf 1098993770618060882) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3440975) (lf 129755928952906) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1409392645) (lf 89620666875920) (lf 1409392645) (lf 1409392645)) (node (lf 15772115115) (lf 7527172385566955733016) (lf 15772115115) (lf 15772115115)) (node (lf 9076798002144061472918) (lf 109959485194312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077785) (lf 972870983906312228) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140973579) (lf 119858848358490) (lf 1140973579) (lf 1140973579)) (node (lf 66524279136281) (lf 112160655638556) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733389981) (lf 882810540257738772) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067553) (lf 14496235558) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 117658683932758) (lf 12282159239) (lf 12282159239)) (node (lf 11953940559313576148996) (lf 109963242963008) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134156258156740) (lf 12818645048) (lf 134156258156740) (lf 134156258156740)) (node (lf 3506479) (lf 891816087292264508) (lf 3506479) (lf 3506479))) (node (node (lf 8117414157133615939732) (lf 15033171984) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 59929625469003) (lf 1116992771199991862) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 9395535884) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244381) (lf 15838576744) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4765048839) (lf 123158389325840) (lf 4765048839) (lf 4765048839)) (node (lf 32439284424723) (lf 123155503644696) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709622509769) (lf 136353267253326) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754200461528) (lf 12616957988) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1812111379) (lf 13087752250) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648939) (lf 100067638165550) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 122608700391460) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 134151828045866) (lf 3293443) (lf 3293443))) (node (node (lf 14563877013) (lf 83567178874896) (lf 14563877013) (lf 14563877013)) (node (lf 127007486189767) (lf 927853685504589900) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757368004680) (lf 107759119622212) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522875) (lf 7453376426261984362564) (lf 3522875) (lf 3522875))) (node (node (lf 1269903) (lf 7895909108658213191704) (lf 1269903) (lf 1269903)) (node (lf 130305886822541) (lf 927843786141843514) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 7453367388276404027404) (lf 16443662515) (lf 16443662515)) (lf 3342691))) (node (node (node (lf 5033271307) (lf 819744752848519196) (lf 5033271307) (lf 5033271307)) (node (lf 8929061900174174208146) (lf 819754098697355292) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139)) (node (lf 70926889558077) (lf 14496235556) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 15944596496403) (lf 10939662400) (lf 15944596496403) (lf 15944596496403)) (node (lf 1423205656064114716) (lf 524334) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 876647) (lf 122609640030246) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 882808885621522488) (lf 3277077) (lf 3277077))) (node (node (lf 14698111115) (lf 102266661453840) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745221) (lf 119858848039002) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 14967046232) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 8707836088069808390212) (lf 3260741) (lf 3260741))) (node (node (lf 4362346513) (lf 918833290231250968) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998050958) (lf 1117004865827602496) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641205941) (lf 8117540246923703418892) (lf 136905641205941) (lf 136905641205941)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 102264782405656) (lf 56628540203047) (lf 56628540203047)) (node (lf 48934106587207) (lf 8265060189303468556360) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 9932963860) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887797105876965343236) (lf 123158389325870) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65424633258023) (lf 900805692213428252) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605901) (lf 14966423564) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 972880879511109670) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 963870387895713846) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 990896933328093234) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 852024) (lf 3326245) (lf 3326245))) (node (node (lf 121508719730843) (lf 123151745286160) (lf 121508719730843) (lf 121508719730843)) (node (lf 129207314800843) (lf 112162400469046) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 1062970471157170268) (lf 1957999) (lf 1957999)) (node (lf 3227987) (lf 118761349382226) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630683653) (lf 100066497314832) (lf 4630683653) (lf 4630683653)) (node (lf 1400973) (lf 9150485864056349065240) (lf 1400973) (lf 1400973)) (node (lf 66526963769431) (lf 119860458373196) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 972875381952888868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154239495) (lf 12080930940) (lf 3154239495) (lf 3154239495)) (node (lf 11511308769138242404376) (lf 119857237147676) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 123160135155868) (lf 14966489108) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034753) (lf 16375513126) (lf 8658034753) (lf 8658034753))) (node (node (lf 1253401) (lf 119857707188314) (lf 1253401) (lf 1253401)) (node (lf 1026932878649893058) (lf 117659824472128) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274567) (lf 12819333180) (lf 7047274567) (lf 7047274567)) (node (lf 3227955) (lf 118759872987196) (lf 3227955) (lf 3227955))) (node (node (lf 270363) (lf 1008923970718318608) (lf 270363) (lf 270363)) (node (lf 51132458639373) (lf 927843783054721082) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200706664) (lf 9395552268) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3318163) (lf 1099008059235991656) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 10939760656) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357025861650) (lf 8265105198911463276568) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441666201) (lf 14362312790) (lf 119311441666201) (lf 119311441666201)) (node (lf 8389615675) (lf 1062952873400696868) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 102265521045562) (lf 5570453523) (lf 5570453523)) (node (lf 7010609527555859234970) (lf 112162266251310) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 1826852) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178765) (lf 7231970451485188653106) (lf 3178765) (lf 3178765))) (node (node (lf 3959660571) (lf 963853888912556048) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 112162266546252) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449976939) (lf 14966898758) (lf 7449976939) (lf 7449976939)) (node (lf 3326269) (lf 7969903274725300846660) (lf 3326269) (lf 3326269))) (node (node (lf 1564823) (lf 702645113075236888) (lf 1564823) (lf 1564823)) (node (lf 1062962225558880396) (lf 136351925076026) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846315699) (lf 8707745985290935238668) (lf 16846315699) (lf 16846315699)) (lf 3309929))) (node (node (node (lf 5033517067) (lf 10940022812) (lf 5033517067) (lf 5033517067)) (node (lf 134702322573461) (lf 918833290499686428) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357961242) (lf 105012756471820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 16375513124) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1243006692703223812) (lf 1008916280780783688) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12685107357) (lf 13690830894) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 105014769418282) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 103361072824376) (lf 3490073) (lf 3490073))) (node (node (lf 15944730714125) (lf 1474576) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564270279) (lf 837769590544482358) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023324234301610) (lf 1564776) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 111063962566726) (lf 3211591) (lf 3211591))) (node (node (lf 15100813469) (lf 1008905282778824728) (lf 15100813469) (lf 15100813469)) (node (lf 63228026216531) (lf 113258019799104) (lf 63228026216531) (lf 63228026216531)) (node (lf 1117027414004498612) (lf 9932406804) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3277173))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 319523) (lf 819738699360550936) (lf 319523) (lf 319523)) (node (lf 102158438020456222074355730) (lf 1015872) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147495) (lf 9932570644) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476787339) (lf 89620667564060) (lf 11476787339) (lf 11476787339)) (node (lf 134152566751380) (lf 819740898383806492) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733373595) (lf 860268902083624972) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 1098997064119549988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99516339626131) (lf 13826023502) (lf 99516339626131) (lf 99516339626131)) (node (lf 516155) (lf 14630469678) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 14966669354) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 972885277557686328) (lf 3490077) (lf 3490077))) (node (node (lf 33537050976269) (lf 927841584031383568) (lf 33537050976269) (lf 33537050976269)) (node (lf 58829979623499) (lf 918834384642506806) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129722662989) (lf 15838576735) (lf 62129722662989) (lf 62129722662989)) (node (lf 3424585) (lf 129755660517446) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 32438747488267) (lf 927825091357048856) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804116164807) (lf 13422690376) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 3758407716) (lf 2039929) (lf 2039929))) (node (node (lf 112710479093899) (lf 102266662314042) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968418967) (lf 85769423683612) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057693) (lf 1062954524816015372) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 13153894438) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 16643981379) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 102266661503034) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 516152) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 107764756545596) (lf 3162411) (lf 3162411))) (node (node (lf 121508719763613) (lf 1008916274136809488) (lf 121508719763613) (lf 121508719763613)) (node (lf 8634004080183119200394) (lf 123157516910646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927727) (lf 666609713080860684) (lf 7449927727) (lf 7449927727)) (node (lf 3424599) (lf 120960775323736) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 109964249595920) (lf 10000375941) (lf 10000375941)) (node (lf 15906349197) (lf 9150503878454858579992) (lf 15906349197) (lf 15906349197)) (node (lf 66526963769417) (lf 8265105227498765598796) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775554777) (lf 118753161838628) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1224996691971784716) (lf 1008913531129298998) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33539064422427) (lf 9150548916650155622428) (lf 33539064422427) (lf 33539064422427)) (node (lf 778331) (lf 1062954525352886292) (lf 778331) (lf 778331)) (node (lf 17249009888) (lf 107763548586026) (lf 17249009888) (lf 17249009888))) (node (node (lf 84628054252200188107210772) (lf 136352529055856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 47834058006599) (lf 918844287226576968) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 1004413780731969604) (lf 16040911047) (lf 16040911047)) (node (lf 3178809) (lf 8117513251714218213436) (lf 3178809) (lf 3178809))) (node (node (lf 86441664369572614215221262) (lf 136347764326416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 130305886871749) (lf 109963645616186) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679219) (lf 9395699724) (lf 7852679219) (lf 7852679219)) (lf 3490145))) (node (node (node (lf 1646725) (lf 927848735823216664) (lf 1646725) (lf 1646725)) (node (lf 133603213615283) (lf 9150593950447406153752) (lf 133603213615283) (lf 133603213615283)) (node (lf 136903761928345) (lf 15033303136) (lf 136903761928345) (lf 136903761928345)) (node (lf 16846250171) (lf 972885277557686308) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 524323) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 100059853537326) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764448) (lf 103360468844582) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375377) (lf 111062620389426) (lf 3375377) (lf 3375377))) (node (node (lf 10537361555) (lf 85766202163216) (lf 10537361555) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 14362771542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266859) (lf 1062960575552520266) (lf 8255266859) (lf 8255266859)) (node (lf 3473729) (lf 118760409858116) (lf 3473729) (lf 3473729))) (node (node (lf 2214830105) (lf 10200924184) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339945998) (lf 918844280247222336) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867109) (lf 8707773006888699510796) (lf 68727597867109) (lf 68727597867109)) (lf 3342701)))) (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 133605361344659) (lf 1117015860944044096) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896951) (lf 107762072190996) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624500363) (lf 109964249595950) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 7379535384781250838556) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 105012756152332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 1099008059235991588) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 99516339626117) (lf 113262784806990) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564855) (lf 1015854) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 846774592856358962) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 972886377069330488) (lf 3473695) (lf 3473695))) (node (node (lf 85835946946058649289785356) (lf 1116992771199516688) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291233316286277107722) (lf 1008906378532094006) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429734148749317144652) (lf 16376389748) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3342667) (lf 118760812511306) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 10939293760) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 83570400428056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798002144061571270) (lf 9150548940839411433544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295513) (lf 93462246801444) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13758603405) (lf 113261778591822) (lf 13758603405) (lf 13758603405)) (node (lf 135252682399894) (lf 8265042150715703230492) (lf 135252682399894) (lf 135252682399894)) (node (lf 105181121531399715726917660) (lf 105013293023252) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105473) (lf 972886377069330470) (lf 2105473) (lf 2105473))) (node (node (lf 14429659287) (lf 981902377450422358) (lf 14429659287) (lf 14429659287)) (node (lf 11953940561512800755778) (lf 1008908583192756282) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443613413) (lf 115461539381304) (lf 16443613413) (lf 16443613413)) (node (lf 3309867) (lf 8707746011679214305340) (lf 3309867) (lf 3309867))) (node (node (lf 121508719730829) (lf 13825064976) (lf 121508719730829) (lf 121508719730829)) (node (lf 51132458688581) (lf 9150566945342316298294) (lf 51132458688581) (lf 51132458688581)) (node (lf 131407344877774) (lf 7969660049559096819724) (lf 131407344877774) (lf 131407344877774)) (node (lf 3490139) (lf 14764802140) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764852231) (lf 117660831105040) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 9150512885654113337368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12691900407449987498056) (lf 119860592590926) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058410315284696) (lf 134148203675684) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 149535729000460) (lf 102265520652346) (lf 149535729000460) (lf 149535729000460)) (node (lf 67623924949035) (lf 1008892086760243228) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 12818251812) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 120957688315946) (lf 3219847) (lf 3219847))) (node (node (lf 14563877015) (lf 83565970915344) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821732469624815622) (lf 1008916279774150728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 14966882372) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 990895279094595644) (lf 3391803) (lf 3391803))) (node (node (lf 1564833) (lf 702645109048705048) (lf 1564833) (lf 1564833)) (node (lf 130305886871693) (lf 112162668904506) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 103363488743436) (lf 16577896691) (lf 16577896691)) (lf 3228003))) (node (node (node (lf 1006739467) (lf 1116999920173121560) (lf 1006739467) (lf 1006739467)) (node (lf 6863008549520194945170) (lf 98966515859484) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1117012018962432152) (lf 1015920) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727732084797) (lf 13288128548) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14161436819) (lf 117658683621440) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311901) (lf 927843783054671918) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 1564710) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 11946229810) (lf 3490065) (lf 3490065))) (node (node (lf 12550627475) (lf 1116978477548142608) (lf 12550627475) (lf 12550627475)) (node (lf 48933166964805) (lf 16644472952) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 14966997074) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 134153572876356) (lf 3178821) (lf 3178821))) (node (node (lf 2214797329) (lf 837768496938434584) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717199) (lf 109959484866624) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675407238955417700) (lf 9396092940) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3441009)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 1315106069256880132) (lf 819738703387082776) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089990970752647314) (lf 136347764326464) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 115458653700116) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559941) (lf 548910) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424767508519) (lf 8264979100320919928860) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555817037) (lf 909832137485139980) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105567) (lf 882808885621522470) (lf 2105567) (lf 2105567))) (node (node (lf 810731505810817156) (lf 14631329882) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11806492703664705601568) (lf 918834391621926966) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 11946156082) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 14093533240) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186389) (lf 112155286831120) (lf 103914386186389) (lf 103914386186389)) (node (lf 129207314784459) (lf 109963377180726) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726093) (lf 118760074444888) (lf 15906726093) (lf 15906726093)) (node (lf 3490127) (lf 134153975529546) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483134469) (lf 13086605328) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 109961363914776) (lf 15771984011) (lf 15771984011)) (node (lf 9076798001593970114710) (lf 1117002667073142856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 97860293378084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973575) (lf 123158390014048) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023577) (lf 9150503880653881835548) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890863261) (lf 1004413777510744084) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067521) (lf 14764703782) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642887) (lf 1008926176385433690) (lf 14429642887) (lf 14429642887)) (node (lf 11953940561512599404548) (lf 112162266251328) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 134153237332024) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 111063291478076) (lf 3522863) (lf 3522863))) (node (node (lf 8117414157133615939724) (lf 917520) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 51132458688525) (lf 1116992771468492854) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 972854491231846412) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3277149) (lf 16375513192) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1171591) (lf 10939662352) (lf 1171591) (lf 1171591)) (node (lf 11289668611578869858322) (lf 10201464856) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136904298930391) (lf 123159664394326) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056315) (lf 972880879511109668) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 981886984287633466) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 102266661453870) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695256) (lf 122609103093796) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3318163) (lf 8117540263416377835562) (lf 3318163) (lf 3318163))) (node (node (lf 14563942553) (lf 900803493189845008) (lf 14563942553) (lf 14563942553)) (node (lf 113812943986823) (lf 13691682892) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044872) (lf 1062972120760156228) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178813) (lf 108864805060676) (lf 3178813) (lf 3178813))) (node (node (lf 1564827) (lf 8043483061248158040088) (lf 1564827) (lf 1564827)) (node (lf 130306960629901) (lf 119859250413626) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880275) (lf 107761535320076) (lf 16577880275) (lf 16577880275)) (lf 3178857))) (node (node (node (lf 2885804043) (lf 837759151358033948) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 837768497206870044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 1117012562677792858) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889492541) (lf 14764703780) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10182728842672787832836) (lf 136350381572160) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1423205656265465884) (lf 136347495432238) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 942183) (lf 122610042732582) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 12616958008) (lf 3293461) (lf 3293461))) (node (node (lf 14698373275) (lf 12080119824) (lf 14698373275) (lf 14698373275)) (node (lf 1477237858288345156) (lf 123157382824032) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 16846250187) (lf 14765514844) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 8707854102468317904964) (lf 3293509) (lf 3293509))) (node (node (lf 6509830161) (lf 927840489486008344) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998018190) (lf 112158508154944) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136355885498596) (lf 8707836057283482812428) (lf 136355885498596) (lf 136355885498596)) (lf 3539313)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 56628540137479) (lf 9150422813661565763608) (lf 56628540137479) (lf 56628540137479)) (node (lf 103367511432038939215151126) (lf 9150503904843137646664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 129752305074196) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797112474236461066) (lf 13087146030) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 65424633258007) (lf 918820090991345692) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398229021) (lf 945860934504169484) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 990895278289027110) (lf 2056415) (lf 2056415))) (node (node (lf 1677910023) (lf 1335408) (lf 1677910023) (lf 1677910023)) (node (lf 581699) (lf 1008906384169500726) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 105015306682418) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 15838576696) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 7516717072) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416439435) (lf 9150503894947532996662) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211051) (lf 1098999268176199772) (lf 7584211051) (lf 7584211051)) (node (lf 3277139) (lf 120960372670546) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 107214597963792) (lf 4630814725) (lf 4630814725)) (node (lf 1941675) (lf 900803496679899160) (lf 1941675) (lf 1941675)) (node (lf 53332287348761) (lf 123158993305676) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943320) (lf 103358120001572) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301985295) (lf 837769597188259894) (lf 5301985295) (lf 5301985295)) (node (lf 1405189058262908952) (lf 123155772080156) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1008927827197264028) (lf 1004418175557320724) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8657969249) (lf 118754235842598) (lf 8657969249) (lf 8657969249))) (node (node (lf 31337759301653) (lf 123158389456992) (lf 31337759301653) (lf 31337759301653)) (node (lf 918844288368394372) (lf 123157382692928) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274535) (lf 12617244732) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 120958896275516) (lf 3277107) (lf 3277107))) (node (node (lf 270351) (lf 1117010363385823248) (lf 270351) (lf 270351)) (node (lf 59928551661581) (lf 12482773050) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 1062926485121449996) (lf 1990771) (lf 1990771)) (lf 3375457))) (node (node (node (lf 13355901063) (lf 13087244304) (lf 13355901063) (lf 13355901063)) (node (lf 102816619602099) (lf 9150548914451132366872) (lf 102816619602099) (lf 102816619602099)) (node (lf 136903762043033) (lf 123159932829786) (lf 136903762043033) (lf 136903762043033)) (node (lf 8255135803) (lf 891820483057057828) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 102265521143866) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 113261777895470) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450662432) (lf 120959097602084) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3244301) (lf 8117414167024857743410) (lf 3244301) (lf 3244301))) (node (node (lf 6107144219) (lf 1008889885857349648) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 112162266644556) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255283307) (lf 13557555274) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 8117477227315245695044) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 98966247424024) (lf 1826967) (lf 1826967)) (node (lf 1062970472097464460) (lf 12483264570) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16309182643) (lf 108861046964236) (lf 16309182643) (lf 16309182643)) (lf 3342697))) (node (node (node (lf 9597722763) (lf 13087506460) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460757) (lf 12080873500) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584825608357357895706) (lf 105013293342740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 972892974139195428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243008891726479364) (lf 1117002671837872200) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12685058205) (lf 13825065006) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 1062952873400696888) (lf 3522841) (lf 3522841))) (node (node (lf 33537051025429) (lf 123157382692880) (lf 33537051025429) (lf 33537051025429)) (node (lf 14564270277) (lf 7379535399074901999670) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 852063) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 115462009143366) (lf 3227975) (lf 3227975))) (node (node (lf 15100813465) (lf 98966247964696) (lf 15100813465) (lf 15100813465)) (node (lf 12470512453668972421186) (lf 14362001472) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 134706416615604) (lf 972858889278357524) (lf 134706416615604) (lf 134706416615604)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p32571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4052840c4d121014236106908ca1130cac84450b583ee41a2822c6c3208941ee2b4907aa0b30ca482c44198bbe1062827c329209d406618e9018a167149c8175043860e410a81ec31f2079405e0249016a00b0c9480243f989a60fe27e0c3291f810d0619283408917133c245433d864a0cf21d5c32907550e9619483a487470ca41d143f389a60fca1f8c4d307e10fde26983f685570c3c15542af861e0aba208c32b08210b9618682e485bf0c3416f42dd861a0b72300c20d0c0109be107826e84e7083c13944138656104a1b4c32706d110de2688436886b134421a443389a210ca154c30f05510ab618782ac84ef083c13b4271841e09c213ac20f04e908e6106823886d70c9c1b54367864e0d9a1b1c32706c50d961938364874f0ca41d343a986520ea220bc32b082d10be268842e8863134421844e9899a13a2249c4cf0925123e267848e891b133c2464491899e12427e3c3291f8d139e26684e689cb133427244eb899a13aa843c32b210d403e268900e8377083c0dd5023861e408a858c04b1fcd42be0d68114a15b051c3e186fb90161bea855c03d066942a607f907506691d164058744a147428c2f650a782d606c2852c5ed066a428e3bb87fea1431bdc3ff47d98a621f6219ac31d0669427e187861b025a0ab284ec4c50d86136a7e1c1731f8510561958414a13707ac174909982ba0642384c76d0e11423e0fc908e89bf131426f4343808a0d0a84bc30f025a0aa2404c80b1011425618e803d01fa41d419a44158bbe1052849c169014a06c2848c4d10c420d6421a441581de1052847c4c50d86136c8238316a11b0ca42bd8516a02b012480a42e1861a0b82845c56300e613f411787d50e631d7c3984345878a0d12844c0e5082d421e26784d10821096e105825a9bf30cac07284149bcf0cac20a4de5817209426eec5430b920a7427e82230db61f52171c30d05c5376e0b581b69bab147c2aa422b841201cc1154c2d841201cc1184b43889a30b2591c445087e110c6184a0194022c8c6ed83b11bf12c8e5008b23075e3772591c3b51403379c6f283bb1ba927b64f68a0116260adc5914a0185620ad45a149ed940227b415989f0a10b1a6c3488652a1071acc3425081825e10ca397c3210ad21cbc83d4f77876e0ecc7bb507f807241e283ec30d0ba2175416f507b841201f411850798a4a0cda393c3bf0a4a158c18e820900e600e41188727066d1dde3de8776a0ef036401d9011200e03f237bc7bd0ded17e629785f8a0eb1de437cc75f0df141ce284850b0cd541c60fb906f817241b63e286ed8fe61bb4066506b8b4a0c2c05c824ea0d3131435f84dca0cf148c33d8592a0cb149c2b1820900e640bc11790638f3e1c4a830c07d045d1ce64088738a0bf417c7b685291f71417e29185251edd1066077841885470c24151505d887e2902822c305208909b60188fd504da0ab282dcf67077e37aa82cc0850749313e2058c4e8e67208c399470390321c0a7fccff90f25414682b8f6d20a23d6a82bd05707660ec46f850579f2a0efc6f050558382032a829c15f08fd41461dc83b11bad413e04283a8a09b41347b683bd1be141361dd83c11bad412e6f68fb1077e3da2824c4c503f2411426e90478ed21f1e3e487c6a08b07e418c50438cbe05941685041899e0c3433486ac8377177c0778272837306e40e481baa07f035c07f42178a42085a81ec54500aa0d3a81dc17b08ea130232ac2050e26085a328c6550d26194281cc7e30e2d40de02381ab016140d633c83c10b2540ce365876ea06319e42f74213840a084a817c205006e0862816c5630b1d40ae0fd8158a053164c813c7730fc7200c3f150218cf617ba393d0210e4d1b5e3bb86d7204b1c6c10a50238c4a04e415647898f124086408876ea03f0624050501d8f122044389501b82a2052c0f150198a5200f419b50178a26140c80ac3d30689404e06c80fea02314ac10c500f8c4a04e4219500d83da071c26d870b10461efa805c685019a205c40c86e8a01303fc803c7190deb1fa437a500580920d02406c1230c120524392c64502371bf43e4880c822b046c00c811489db1334276459586521c922c8c59509e21642801c561076a164a392c57b011e0e9a003c007000a1c92800c0e101be078a7ffc2b30aa93fd639c88110ff11c7e7fa871e867f0c9419f4fcb841e09f47e547258b8e096a1fac4d307e91b6e36d87249ffb1c8c3c1c7bd0f051f863f087269ff71a3c2dd88211ff3208c3f54ff790221e223bdc32506891b2e365877a9feb20443eb4ff387aa39ea7f3c3251fcd1e7e40887268da71b4c3cf4ff18a7a0d323ecc3d106891b3e36787d88e7f1b4c39f477d8d9e1df27f7c23d1c653fb619283428e431c84409873a8e5f0e343c6872e8fc320443f04feb8d6616ea7f4c8130e413f9e29983449fcb09047284fe381c604623c6c6d70f193f86408871e8e7b1cf4395c8030e553f7e29f85549fbb039408c4fdb8f8a3f663f986ec9faf04cc09b80309fab04d409880309fa704ac09480309fa302e40664fcf899e0e441fa4fcd8e9a208c40a4317860a0c5a300c087047117ee30085030bf53f2e07185d504e53f260e581d3036d3f1e0b4816d07513f160e681d5036d085610282149f871a64348823305c53f060248fc086630c741984fc187920d127dfc1f90629) (ReplayFast.packedGroup 6 0x17f28d7c1f520d61b043998761063146b60f486b3013245828a9c7d122a541560f486ef0e0e41528d5cfdb019545568aa80caa34b46940b8826ea34b06ec8d28270a353196c3435185a30a06428d3c69b0c3e18946fc848ea34b177424751a3808601aa8d0c1310551467e05782fd1bb5467605781b0a337038c1375199827210d28cbc12f0869465626d908b0d09464e1958329091946460b581b4a31f1844151518d873205d424851598b461b9c37787930fea45628c3c391230d462e0938611209946260b881e2a183430406651878d221a5424881d507e946163838752a3071bec3855181860e1d3436c82d1023a094c156517f83aa12428bec6cf0f991c3e1f483e70a7a1c3c1c7517b813a45e63728778a2ef15548bac6cf0ee145ce0218116a2870c348a151718086414c018516f808a0cfa8b6c6fb0eca0c628b5c54906d145a60968158a2cf05b425981b6a2bf08cc8af5165862e064c3838768a2c71ccc83582250491447e88f8334a2c3162489a515f84d200c2898c15d226145760b38169006144c61769130a2b704840a4515987d20dcc2dd51578ba637e28aacfd90e19454e3f585b8a2a31a4c157514f847209228a6d0712169452e35b82eb2205452630e86aca28f0e148a2c5a907cd450e33182e122831764356513f8b52093a89ec55522771b3c38a478d8ed21f1c26f470f8f1a1c3a89cc039014115e62bc8238a26f199c17146558d92195289ac0b90b4a412a87bc2ef21ed44ce05c80caa2230bbc88851318cba0b4a897c5331fd944b635b912b862e1a1c3fe8762a25304240818030a1db05b4876512783f2435a865d0cb0b71449615789eca2470e0c1f351218382440a88fc71d0ef144767ed84dea2371ccc3734315862a1bf637e8148a2333f541575117817e0fa288ad0e122271da437787bca22307ac25390d6a21f19a4249510d868e18440938420a21704b415651098ff202dc36450d38b46434a883c0b92205441602380b0a2070c5c86d80caa2031c2440f50ff825a0aba87ec3910919415682a8192a1f714c419e50f98246052287bc6b7062d43d60fe84b709d543ce0b68490a1e3168c1f350ef82be128423fc65b08fd43b61c88490a1d7149c85990e9a072164a873c395012143961c890e382ee19a424847b186a60fca37fc35307ee1a2635184348b7b1bfc3d845b78b7a1a242db50e183d6437e3608316a1bb033486dc6ef0ed143663618316a1af1b0c18b90d5a08e1372869c0bb07cd4346121824107c5433e3f885baa19b1dac3fb50cba18a137a37ec6fd0ed143262588410a18f1374862c7c70fe9430e37880cca1831e4c37350bf819a1bc42dd50bd8da61dd285dc65b08f942961d98e62a1171ff43e0507fa0da42d283cc7770e1d1cc63988710a0ef0f8c1ee8391097941863e887bea0a7015c02c81e2a09b071c3ea504b819616e4378c6f10fed412629490a489fb1fa427e503f86a610d281ac0bb019940c607785df04e9408600a80210231404634285230d0d4036104908a84db0c3c1364ff18a5e166a7dfc4c5201937761038ddc901b11144064f778a4640c26f2c52b204120b6291903490570c148244829a09a412a413c3b91eed20961df907e8e5f01f4397434586520d12411c30b1bc920661029076902f0c7483c48138ad24182408c4c720a5202e18f8ff0900700ec80847f38a56085210bc205042d1f2601e903e84af082c12b4211840a084218cc3050631093e185824e845b08241164231841208c2117c209045d1ef60fa8fd089bb131426e4349863e0d221a7c31f069d0a9618482a48447081c1114221840e0882128c30b04a10e36190838c84bb082c12e4259841609623d7c3051f7d0c56182831486270c141894333863a0cca3b6c03d06610cbe18e832e866f0c7419b44038646100a1a5c31f06950d3618f834c86a30c7c1a843ff86460ffa203c323080d1006191840088ff131c23f43e789960f9a3b5c76d0ed51d563b687548e6f1db439b46ff8eda1bfa378c76d0de1071e3e481c68e0f1f2438347918f921e423cbc7c90f2d1d7e3e487ae8ddf1f2437746fd8f921bf2009c75f00251d763af875c8e3b1d7c38e46e58ebe1b923a0c75f0e811b563de86d48f731ef43dc46e38f7a1b8a3d0c7bd0f411fc63f987f08f4f202c3d3478790161e1a3fec819102d1eb640c87ac8e9f20643a747d190461f4236cc8230db11e9641187a48f27208c3c9474d90461d323a1c8230e851fa63f487fc8f6f1fa43db47ab8fd21eaa3adc7e90eb51d2e3f4874a8f6b200c3da478b90061e2a3acc8030eb11b7e40186de8f53204c3d4474990261d223e5c8110f951b2640886c88f3320443cc468f90521a3a410c82d0d1d2016412868e8fab20ac34747d3904e1a3a3e8c8210d1d184e402861289fb1f4427e47cf8f9e13f23e6c7cd09f91f2e3e584fc8e231f5427e470f8fa613f20e3c711038d1c3638781c68e171c340e346d98e16071a009c6d900251b5636a80128da31b4400946cd8d9a004a364c6c9002542e61f183a8843308142918218a16f012c3bd42d1860e0b42169c30705a511f6263847c883f132420f4421899210821f4c4cb07d10e2e190838a871f0c841c7438986420e22202c3230809136e26284da89af131426b44d9898a13623ecc3250fb142760fc909c86870c941a15015864a)) (q (ReplayFast.packedGroup 6 0x320611e8cfc98ff14b401f8cef061a0c0c18782c5042a2b5c5938b110e26092c14d879f190231fc1228975198e07d42b1823100f64552640c2c5061a0c3c5888cef15ae0a6c147824b04362c9c18e82070606035c364807b190235a44ba5253879a494a95ec25d0e821c42407c6bd0c86203c3b58318a5771af418c52b98902369420b52b78776205a95ac5010a1e17da8a5c30d061e2c4458982e914e935a60fa91549a0702e40fa914a8db71b6c3bc481185da2efa1c3c38719b120367f08220870f334c920830d061e0e1c4088d03007e4adc64f8c8701b2203495a8caa901b340c4088387256e321c9208c9f01b200fc2e28215101a1c6c38c86f70fd235a295bd2411972364c95b80d9007e085438d86f70eee03f407f9019066a04f40bd83ad06da49a295bd2411b26036401f830d061e368c95ac5d504ee006401082150e361bdc3bb80fd066a04f41b6806aa5670bfc1455269808249a26f2c337204e163a6cac0d11b2935a607e8d690bd936861768b7c9ad30c3c6a9c2b5056e2e2a681c3871aa5203610a85c501b21c4c38d87190f321bdc3f48403202603f42f685ef03ce1ac44064811870e354c01f8811194b498c4004811994a0c3c186919b04f24a4c7e58da31022350a4f0c2b3056e2782408c5bf1bca09146d04387861e352c01f83871f964a4c2df82170e321fa46c58d290b7b18dc2f643879972352c01f831d19de14fc9208207042e1c4c38d87190dee1ddc3f48d0320320cd41ba8d6b0f3203642e2901301fa1f2c20184050bda17bc0f38123070e196c24f88110c6e16f40a44d03993235a411e8d029ad300fc10b92411ad61c6c3bb86f719de14fc186830f01b203fc19b817b075a35a4936c2771b4b006401380b09ad316fc2ea831d19de081c389871b0f321f2c3bb84050ac615a419b84751b4a35a41d6926c879f0f3c93652b18e3a085a416c56310594abe23b838ea55b40e42c752ab8b1e1f9e93187e6a55318f42aa52a7828203f2952c53d0aa54a8e2e98de6a4d719fc93552a18ba6145a94fcb85056a2fb294ec50f0471365606c830d061e490413b85d51b291cc62b4873120f5334e94e85210a3e334a94ecd530a5a338294dc7450e154a66145929305054a5e3678550a52b49743ef528f89fe4a3a6c8d2411b214a4e186830f2523038c13b411b8236051a947c5090b354a3629785f70a1e166a945c52f0bed4a262408410a50f1a64353864ca50300fc9408214a50b18dc5b75283802a008408b513ba2761542940c7150d9e485293fc083047149f6039809ca4f7498c38852798dae0cca93bc57b011e08e27bbd2051eed47362e691cca2fb45f42aa5275a276154a939c5630f9549c62b4838c948f291c937cb9f05620ad45fa513d8a4244f410b49bd888a112c4de49bf937e258c21f89c2a443132c05f81c69b33254c15989549b2f035c9104d319a6249bc6cc86371b2d49be31e86391b4534c66988d350c6a34da936c56f209d49ae29382152072400a934c06b24cf007c05852658dae0cda931c71d042949862c7925f8fce497638e8212a4b701d492cc71b0dc6028292bd11f0429495629e8348a4a7120482752518846493e02d8368a49b01f42b4838ea49701d40504bdf85d20bbc5ef52498c6a17b280ac53320292b9e38c87e90bd1278e57382b513c5491e1ea877aa48b1bd438c91eea487174c2fb5241861a0c3c91fc0ef0bbe09da91ec56f0b3548ee120828aa4731f8c2c65237a44a027291ac3d5068148ce001800504621cf412e4c13890213025c8cc13056a2e42918c0fd214217b2917c5d504e148b61748b32a45701cc0505229858a489e2b18c2ca44b1b7c38b52238ba617fa53bca7914ee0bac542522181fa401c10b521f8a620f4419e521d8a660d0a90dc03b01fa48668038214a42f19349078652a42b0dc429e8dd4a427108c6fc521181ca045a907c533241b0dfc1a1520b962a27cc1588b34a4130854903c5ed240b1fa438c5203814205ec18052018b8e17b28ffc5d3211147f67ed91cea3f716942dc441f888a107a8fcc3070cba1f428cec1cd03aa46728fbcb3505d62ca2881c6c103ea440a8fac76b104147ce53d8b5305da2ca2206c40d086d45062ee9140a3e3197434351ef80760842802c533200947b630484410c7d47ae2d285baa3d31a5427651e78de603f28a2c0bf22894796044807f07b9478e1ba8dd4a3c305dc334848ea32b1ad48ca51df8d8a193a8eec6c523a5476e86d8318a3b305748ebc65d05a1475635a849909b9474e0fe84e8a3a31b0c8e7c1f709bd0a9630881270549107e0918609083d473638e8710a3971fc434751c98a5a0cd28e3cfd50062098415651c184ca0b82639c4a118d52d0e15a81210c160a92591c44518ad29765918a671476110452e4b2396462d0c6394a5fa382296251cca5f147147160c5818d1b5d297e2248a5e9f3704e421b4c2f8932277251ccf9b185e112c51c4f9b887a10fc51e4a5f888e10ec52f4f9982ce06c27afca01104e3d7c1df8f9a9eeb03b407481e29bef3e646fb83b31ee92b2e25184a5092e2b2a8e1c449185147062238a36a37f128c2528ac4a37b05ac17d81b0a3770c340b581e2a37305ac17151b782da0e5c24850e78182439a8c7c127231d46d60258116a3670b4c3a7c74f0ec545de8bb8332a1b307e486c51b18baa) (ReplayFast.packedGroup 6 0x4af28bcc18d01411a7e34f8cdc9a7345d46ea4d0786ea478c8ba833299af0c74416902710491b5e2e285ec8d3f335c6c48d070d3e1b5c6c08d3907820efc6bd92ff1a9d34e601b84cd099e34e438d86e3245605ec25f91788daf0eb468380371b02148436b902524551b5e34f8d071b021b5c1d68d8122f300dc2908d7b0fce158c26684cf0b26354625084a718bd1b5e1d680370a420f146a786d7264d341e34f93051a0d34e601b932899af1a7c97583ad006e36042908d390ef24c9c66b4d39806e4ac46c04cd7899e1a7c269856f075601b497583c7263200dc6c085211aa240941d68037014206341218d3899ab0cdc8bc80a08d3f1a7c66a8d8919ae358c03a83b926464cac66e5323899a133c38d86e326454cae6c08d8919ae4ca628d8214a64702846a3c17b0979335e01b8cdc99ab1a7c65e930d1b02351c9918cd70a3e3352991c03919a9335e34f8cbd1a8e4c8c3bc86e5099a133c97384bd075a05ec050807519ad4c8e26684cf26460eb425c53239a8e4c346c0932719a9351e9868d81099a133c2908037097212f41d6817b26461de49938d4700ea0284912931ea64f0ccc992c37106ea35746b28d74a64700dc9584ccb8a7e332a990c5d504fa31fa97bc1f90d860c64823909ca5b70dc419a4d2da2f20cca34fccbd25e235bc34f8d7b1ac611dc69686970d4a133c3268c629a5b1a7c6c08d8f0c6e34b2675c53f19d5460e3cb83e6a23b460c0a24d6589a2134c97b4cf9817607dc674d11d0199330e29f8ce89967038c13a46f58a7e33e234fcd810dea32cc6bd8cc325de1a7c6b292db1add359604983da999343142dc4cc3812635946a383bd07b632fe26684cf196f30f461f8499188932ce04990b107be358c6bd92ef196611dc6b74cb39966024c0e881d9099e2af412181b6996713342678cad98be129c63246f5a5de024c0e881d9198632dc0d98cbf08ee32cc664851b0ac21bd43c7871d205e32b2659d321031a090c6595321899e2af298fc521205d4c76162907aa6371754071827d04e94c661e592ea8fa748ac8bc8816880718fc40487d2870b1b2c3cc8403080213dc1c28348a62b4c6426684d1262a316a98cc4cd09a22c8a98bc0550a8a0d32923c0490a62491a98ac43f18d12c8e2258b22809f013c36450ad824607cc21f86b5215a136a989c3b10ac21e74369878b0eea0e3c0018816a62315841da847707114c3e26884d300b60dec1b2530d87a24c2e29890b6a6130ecc19b4d699ad21de2983c4cd099e2b14632849b18d54c1626784d32607023c2bd83aaa603175413a52ff878a4bf626784d3074a0e8c00b85010ef5106626884cf0831499601f926494d30ef419b4a6381c6045a530d0a10bdd275e4eb8a6914c2129c5314a698936128453452fb8baa17fa97cc0bf227d4bde1be916481f341d407c47a988a21ea43b852f58d82168c0fa90cf06314bce86285baa19f433c3b352f189a2133c97652ef8ba6421a976c0e5082510661958418a5d7133c26992e98ade0e8a973c4cd099e12e28b2c05b06c94486254809903d21acc177912122c94b9656292e389322af2970c66902ee0b8a96fc2ef05da2862895c5290ff21ffc39c8777000e0cd26f2c6b70cb644aa617c5251bc9275e4eb8c2f13b1154e8ba8552937f0dd428f92a8937b26f44df52498a3a492296ec6f70f4203f42228402a55f015411046f580ea0edc95746e18dea1b82379c6f301fd40963719024a013402485952d1840a4b42379c4050f321bca96dc3fb092a122c23b83b718794b6623b8c3ca5af19f456252d5830e33fa969c56f074d4b4638e8802a59f15ec1d452cd80ea0ee404e52cb897205b426152c98972130c963c16d09254b16239861908d54b0e16a8274a57f01d42b092bea58318dc72146cd9fd21b3295fc3b90719486607e85ed080604f490c51b1827a46c2919c5c501b2081440c8803027a1c4c38c87990fd2100c2f69219883646c6313846e9f37158c10a9063185935a637c80fc994f0efc1994ca1811a023c1714c9f8c4a3e6a64ac05b06d51d6610a82f50eb21c5a648c23302e60b7239fc0dd04ba321c10a42578e7e13cc10987130f3e1ce412b473f84b248cc39f87190421323e13e91b0991b08541118c8b9fd21c5263ec5d30902422212bc25904ae13e4006823091530554239421b9152086c63e4c878e721c4a63ec2411921086e4548cd9070e33bc0ee81cf061e00fc2968241191a321c06b821b1916323c14782150e263f8439c825b09ee16fc2e68223193e013402a8c9518fa32840ac8141141d31f6186837d08460da46f38509004e08e25c0c3b1194d086e06b8c7d0a5a00fc18e821b191e33bc103830d06060c3c1478b8115d62e2c10a82cd0496089c17f871b0daa2a2c5d6805103d6344687b86d90ec1086e677830d061e2c6c596821b15c119560f591648437089c296803f063a081c10d865499ff486407f4cb581ba32d267ec52d007e085265ac5cd080922a64548d3c990748843ea4c7f8a5e17fa454c387039e075c4548c8d03620a04677914b051e323a454ccd9070e31fc65a8281070e344406b803b190633bc103830d06060c3c11e8cff058a22a456b8b271622092c14d821b23de1c4c364897500f635a2640c28f057d31fe1408d1519de0c341878c7f19020a3c5888b1305d62c92663c52f2445))) (q (q (ReplayFast.packedGroup 6 0x263e4c78d9913070adc15a8982931f26844b182b1131d499e4c082ef12c9470e0fe84ec9e4704f452f91c3089a30924dec13d137937fe00a926694330bfc08381b09397273c15989ca940b28641598a049b5f37fc01b8dae9e1f3c3c79183711e0d4ffe17c825f19214ff61198090a7f7022c9f653f988e63c62708c03f007638429fbcaa517820bb46084a9185d62a425eac2e917a94fd60728112951f0bac54753e38baa09ca5dad3e3168128be35d86bd1819285650a82b3145d2e465da8b90a7e707e40f681f3139d4fc69a891c6a79f13249e753ef888a30829bcd3790886113462d5379a6f229629f6c57504712f0e8cc8a388b5f13fc2d74aa7982a2a9c1768bc294bb385470f83b11c1d28e651c8a5c84db4d4413653bba2164eea757c53f1d5d4fae51681e715494fa615b89f2a5b33e3c7b38f9d25b23e9a2d7c5010b5d4f9e5bd82ef15054f9653782ef15c94f8e54182e916614e5e040807f03c5465e07582d704dd10863048347272e108222ec45d232d4f8621e8a52a7bf3ebc1b88f82a387470c63453dd804e044a9edc44b18014f66106820f11e24dc446753d7a796230a7e6cfcd23e1325664a838089774b8425d53d58a16143c2d7411b8242182c08d53d3839610ca9e8c75305a14f3e30491f8a5ff082c97f53cd82d60bec12f82e0a797083c15553c9a3f2197417688150d0946168ec82ed02ba4612953c5ad254d4f1e13382e0a78b4d749b453c3897a0f829e0c04702254efe34a86a30be619329dec433085e04dc1b3510b86560c9c217426384c6442a9ddcfd708694ee60b681b2a76f03140f153b583da259a9cfc435273e10ba9d9cde709254ec67d48f6706e23e02880c65b02be1a14880819099eb3c7478683711e09190e06c8cf48237046c32153af8dde1d4a9d6c6bb09bd4eae013802101894ea613b8286a74f37bc31b8df2a74b016c1f953a38f064aba5dac2b705622ed29d0d39d1cf14e7e09984169d933b241b88ec6a6474c8c7b7539da656398a9cdc1d305590a8e09082a2a1ab124424581711bcd1ebe36190d50f5d4e6635f84de89af1afc26b539783860fa29cac53d22794e4e21f8c58a72300fc19b538fa00204ea9c6c66d0fa14e2e2a28350a71305dc0b78416827304e4157538788ae194a406c80d0e254e16010806aa70711248e75279807e49e291cd2390e2d4abe2a292aea703072c21a537f839613b23d6c7ad0ec5409601b902524f94df601b9025013d407680e838e983f124c25e4be7946a2f9c15b8c1ea6f731b460182b317514b0e13d92c2a6f31104529431583e20c529bbc3d3067d4dd6022806aa6e7016421b537182ee0b92392c60b0e4a456a52fd1c314bd33fe305812120991b6e36d8cfe8f071c8c3c1903ca6df0dbc737536d87720f9a9b5c44521f14d7e00b935ea6d311648cb53678d2a1a8c2fa864ca6cb1b2c1a75363868e10829b0c0e304e5028e84e90470f5d027e0518003013d4d7e00f806aa6bb016c1b3535b81d609ca2a9c55306654d6607f800d01414d5e06b8d64900f201c321535582ce03c297fc32325fd341e28f8d06a4c3149c930473f8b9a1cfa804c03720111cc61908730a17315cc85c426d8a2609b22dec51d0b7945e60399178a64f147c99352d5806e4b526cbc03b1b2d4a0628f9280a2b707bc8ad510783ea441a93ac1f724e949962969264a6a700ec10a530980724c2267fc51f19fd26fe29f89be94d300e4534522186164882639c49b18e5470e22591c2a28f02fc8a3513383ea44ca86bc1f721ad4d3e296934ea6a304d4157440d8c3a10328ecc2ed23b146de25a91b6a1ef07ac87b516783fa459a876c4b521d9209618e8824902708244094803840a200a3d7c6c30f5d4d3e01f8332a69b14f429f8eaca6974d2c9a688df05d222229a6c2eb05de21da9a5c8cf11f20bb443c534980e64d1e2b1822ea68b12041d45343a00204629a0c39501820fca99fc04302aa045a99ec0430a660dec7f651998c4a466299dc2050d921c4c10842a38c160a8a99cc16d091d4cde0fe84e688131984204533580be0d92204c16d081212d424753338ae60eaa998c4b5082d4cbe2a38366a65b01740f1532b86e239ba991cf8906e23eda98ac0d719e9095e6778d351a12347c162828f04ad4c168a08274929b07ac0fa81f112994bc605d90dca5cb1bbc06652a78b56145a8c3c4b10722461c27581c9039a124434e83f4a4eb02e48d590b490571b0c41551898176168c1f450ab8baa17da831c4cf2311299e15982b114cd104e1bf84129acb171c12d4cff86e242aa67dcc21087e309267bc0d9243533d601d8cfe99d74b9455f441389a2133c84384130a0600647f64ce5883a3082665c0010669330e102880320c6204a65ed2750429322606c92a68deb00ec07e458b8fc6162a0efc53f25e233d467281df199632f434f8c89008e359467b863d0d4a1a5c32984ef09ee1334267932719864c14675931519f64c8c3fc88010f321c7410a8005080a11dc37a83d3035612ea98ac5331fda4c54994c06914b14c9e01f837524ad4bc60ef92f11979077e0ef81d11aca03cc0ac853f19ee33940a086a50d2e194c31e8a58a64713bc27b85bc9acb359429e8d5ca5b30ebc96c52358a62012491a531980923fb2982c4cf09a60f2482c4d399a720cba939c2090a3649ca97fc0dd0b9a) (ReplayFast.packedGroup 6 0x539602d94d68f67532c3d984aaa9c70db419f54e1809202c2a6fc6190c95537601081128f771eeca6dc71d2165536602d837d29af010c0aa806a8717132c263838aa9ab131c26485c507fd534e02094c28957131c26284aaa9a3021401854cf8102406c4d050bd898e13242e290bd102d12ae33c84aaa17b42f41ff54cd8f561e02a65c4cb098e15841c452558996132492a438b80ea0e2aa64c1890959531e26384c901b210023d9cff70f6553160728030a1230c9419c9090a987021405854c18b9a101a0b0c79f00f608c40b086c8a97f173412d54bd8ac20e3aa5dc67b0a4616323f7c0bf0fdd1ebe0fc87aea9730c3c30d86ac8e4b113439254b78fa219c42dc52cf811e4b3aa5ac1ff09cd52ce30c864ca9631a541fb54af8c4210d2904c52b241152b630e86ad0bb610daa55c5d10b9e1ab2a54c2e101e219a433184108f1b1b0c3c654a78d821e360fc878c8c2b185c30a8516a3d71b043de86f123d545b618c81c30eca1beca4d515b83ea0ac48b6915aa94b168c2dc51db83ea476a85fc1f501761b042d190bea94718242228644a9431864a4fc353207e52760ed83f6a3b7476c066549b83de0522a4cc6bf239d18fe35c91cf0f861f1440487f10c7e525e34685baa92b0adc82254938c3210d2530c40f09251f2629487c90b8e2982a48c2fb23711f4e1df87d2a91f1b1423084e4a73f13fc28193bd273e105c0108366a91b15bc1d5548b8a921ab2a44c3df07b6521e2988fec88431104210546d8d8a11942744b7583ea51425a6c4ff1fd92ca60fe84b71652139a599c5a517652ca62318465015e12dc0fe84eb0d5e467c5a68b2916660b9c5b7898116ea2d149e7c1f5062d2dd63b387f118562c3c5ba8c6ea397140c7f64b758a9e47aa599c46516de118c5bd8b5322ce07f427586af08b2153c5a28b3315ca2dcc5ba83050b4a47ac26486090cbe472a5a6c2ff021606e2594c4b703fa467c2318459169a2ca45b68b3b0a9e07f427586af060a2b845b38b2d0b4a47ac26486090cba472a594c4b703fa467c27586af16a247dc5948ada969b11945b74b29a8da2ca45a685a5279e1d82a42c1f50d824bc69788316a8db2cd44bc81f521bd2ece35c8bb28fdf16a48a2946d04a110862d186b90a9e16ec3f787f50f4e1082a41d1db0195384e7098e1ca90300ec10a947fa00e03da210c797084151f627f805d80ba0fc2a3dc5d3082151e625b9336a8ef175413b547586c601761b4805d07e932361588c8ca8e7012c19f54718aee0e8aa37d2f9228a51b63cb8734a7ef07fc8e0c46519ef1b1427641018a5a33da07dc101000a03ea709ce0f06e2384a5dec08f24ee47040184aa195422ef41768bfc95a30bac5684a97952e4fda60ac6bf0d6a3052a35cf0506ea3c72a27c233289d51262969448a87b06aca1e541b83de506a517c6b9145d0a8e15a82a2a22f16a488b42638c3e098a09cc62502711036099840ca36f19948db546980764cea95ec20b25794b7606c92dca6e7016c9b9542f9e3e371c1df8f0496470ef46e34acf959e50bc6344acf96462b3a610cc25185210f46105467a8be3d5c1b98f6aa8cb3d9c1de8deaa8c73ca493c8e56a8c3016c997545f86de0dd47c2545d9bd63e3c1d98f66a7274e4c633545b842648142f854598a620d0aa2bc7b50ee551561d78de0a8a72bc457a82e914e5513e0b99410999300f401f8dfc89af1afc66484d68b6b16d4a1c5393a726295a863c6bf218e16e2866d44f287116d686685b4a8a3437ca27d0cd286949c603e9270a23f33f4296803f223d51362948e8ca12b036484a544b851650cc14154498a4a147c7454f798a42149c2968f78a88f39ec1d88e70a88b00fca165443a7ea0a1aa20c5c5209150fe2e385eea87b011c9fa543b8b8a17ba506c2b31419502601e9048a7f717142f453f38bbe5022791c5270429299e9bc8a6693b3276479150cf8d82433c87053ef893630f25c4c2b51711046e15a811a9397272c9fd53eb83e20adca1c4f23a7e64faa4e5c2b713952ece2a785ba94cf28dc9f78c289427299c5d982b71425297e52f8f2314a950e63608318a4f314b493c5437886a28e2505c2b3056e282aa1ac6c10b71431686285b6976307c40a24a6597620ac4532478d8f1a4112a19c0e30225432e35f90caa7b730149ed8a28a86307e486cc6c309be411c86c45b58d8216d2a17cc5b087e2962a16c53f227950ae1c883f2a7c3433486f4acfa7c229524ecd3f303e207ac4ec4a97959e0bac1778a96959f2f841748acea853196c0af84a108f94fee54682b113b52ece5338bb297cb287c1588b8295372f9417582ef15352f9656982e917c94ea69d4828aa6b729b41588bb69ec70ecc7894f5f85c64d6c16f4a0189461372354c1d303b602447e945758d561aa42ba823927f6021c0f1482794023d7c41383c1077a3d8aa13c055044550962c491f09f9b3f348985423839613a2848d0910a2d508602080b0893f12a424f8c64a83f11640ac541d886e11baa0dc1f103ce259aa0ccf1d0c6a3c82a0bcf19282b3eb431b8fa8a82715ac2cd541185f20b8aa07c113050150360fc84dea8171ff434051aba3561372a04c0ef082d501e5b78977056e2542a02c2b315a9500e4bb8b6f056625caa00c0f3050d4ea617c93a8a7170bfc085828aa7034e042764d9980aa4e2a4d0c04100d5)) (q (ReplayFast.packedGroup 6 0x571e192832706523df47ab83b11f0d431e0fb90c692130c9c19584c50992132c485886712121164ade55c5864e0cac0908123118e327c49955c3ab86250435f8946ab871ae435d893eab830ec47c855bf90fe129c48e55bd825e10c2addc0992aad56e630c910aab6f097c14155b18966374aa36c1ff28d954ae17691f0a15b07fc2754dd382da464a458c87f1162209c192832907b654aa413c32506520f844138900916322c4049816b11aa21344768dd3125a248c17591029ba702e444c48b191da374cad88dd3125a1adc45890ad10d207c4049884d1246162489a8898a5ef112c21f92f71252186448955b5864e0cac09081232b654bde21c843f2216244a856c1fb021606d279cc4991055374e4589193122e3f240dc81b701e6042c0fe886911da24746e988d5125a126479c82b7056224a4462825f0d993ce6193832b215a244c218843925ed374e0db81fd123a464c48b8325065256d449684991ba63cac79c83b307b62402adac8ed05d624b2ad9c8c5193e244aad8c0af120156be0b38107036956b62c490c6ab5707ec8dd55a985de29da916d22d14ed4ee60fd93b8ab4f111c60255a58c921b1aad1c12f08be05623d7cb3116822dec17587ae93e727cc226844713f927ce5a7844b13e556862fa8650ab3f0bf4853559d855e566e2a48625249d4ff60b993fcab330bac8f84d67877e0ecc6b355858a92186492752a1864e0d6495095848ad715ac2b686aca76f4e5c9db55978b32165c28b559585fe06e22f0c6910bc12f8e79383bd1b9d2b4624084bc954f17d429a4a99954e2b4454c82ef17c52b461748ad0ab2706ac99b428985fe0a22ac8c3b11e25563e36291c2ab1b2c844ff82b1168104ce0999584977b49dc17c8bbcab17174c20b4f798d461a5432943a181820e82735cf79289239ac28d8e689d0f3a0c31b8e86ab1304cc21955878a9218641b5553daa7a37ba8bdc825007245eaac2c6190865560e03a809cab0307fc276557fa1560a02abec525065d55ee72586351c9d55d6aba8f8eaaf3174ca755577814a4f72abac3b31bd503560bf80d501fd0e861d083f4aae70f2c91e5571825e186422f8432aadf07b424d84dca75b07dc9d6556d89024fca954c53f255155ae2bb8485075155a693b823b05c1559e1d69472aacb14cc2ff55638ba655862408416aabf186c87f50dba1b6032294dc12125360a8aaaec1e9013244d2aadc2e921c1556615890cc8fc3164c3f0907aaaaf05741768192aa53140428785fe8fcf1f9ca91525d815e06da914d25d10011b26a949228843f1ce410385c701ae1f2c364821f1ac9448e3b487970b4602ec89180bb0ed21d9c37787f101965294a62c0930afe0f7a8a4c4d12291525e8a08276a5ab140c2cd52318b8a03649184a6b972229aa379c0d925aa13cc37941bf80865312067c37b2439032606481bf019d191635c87650ece20243f894970c8955560e982e08cab1adc0af84a10ca9554e05d9102a18307d405d90c1231146ce17490e102ba46ca9e3c663278d50963599424aaa313fc28585fea18b431485a554f8c36194aaa6c44909bd4bce2d286bf25e65262241c483082154fea9f8df2aa974fcc64f48e386fe45ba470c8e311c200c2aa4c13908dd551e5b782b713e955161d683252a564142a5fc0dd297d321e06e8c87297d550e2908212a14b429473855418b5e504aa9fcf6f077e3ee2a9ecf6b077e3ed2a9dc56f07514e3e9c781e2aa730ecc6af52bd858a4af2a9bcdc71ec73d8c782553587b652341f15533a7e647fc141544d8a3e5132a98c3bf1cf5489601b8215244a026aa97cfab1f1e0ee46f54c5d98ba111452d552d948230ec2228c42aa571444282859a8d9b186c156424b84c20aa2110d15d0361036e36682208023158c85987130f3e08c438b87e30e321d2c38d86e30e724194125824d0a4e00dc2b182cd059e171c147825b0022002c06d8ddd0b1a54ac0f581e7057154ae04d81f5150d16360e387690faa54ac5ca90df0b1954ae35b86b1057554a63cf87132165549e01a818701414ab629392ad21654d0e80080432686045c0cc901aaa4b07c40fa895eaa47158c2c95521956a31142538c3eaa3f14fc14785550fae3f8439c82230016096aa8ec20900e61b22370c6e101f932962958ca52875546e06c84058b8a1012a8cc531247953861e494e0901b203410a5195894e07b48ca5047a932411ca1c551782da07f425981b4aa2b02e48aa550b8c3210baa82c4b3266d53f60ba9504a9a30104a685457aa161a0a5c6d457095928ae239846d06a653f2508ca2b056e0acc5084a2b971a28aaa7ed4fd07ed544e11e92e0aa2317442e99338aa1b05dc88784152a19543e0bb950d8cd20b82a85c81f2a131dac18b503f8c32116c81f54efa9de0e02606c5331f8129965328c0caa0f141c28a85f697770bb45dd4b8d856a2e32a75c3290a5e53aaa4fc6950d26527aa82c1710061540e0ea83ed0925540635183f68e4b0ad439253d399ee18649e954ff87e20fcc35194fd83b610da8bfc3f107e61a748bf510f82ee443aa7dc6610cca145aa7cc52b0cfa50eaa7bc04b1fd90fae35183eb086d53d600d802d02254f7600b93dca9e71edc25654f18d8a1392a77c0450ef553b631a8c54a9d715bc28b54e980720e2c3c483328f431e843ff525186fa4942a73c0370fe5) (q (ReplayFast.packedGroup 6 0x21bc36184df0f8a3f643de888e863701a4015831b10d600ac419886d03ee21bc19383290d7e52643e288c51fb2219caf080cc8637028c192832708c20e0203ecc9f08d500ae2f380a310de20ec03c88ed08c20ac444888ed03e221bc03c80a308c200ac288823906da144c01783270652136c7f4811d03b6094c13a83f3109a23fc421807d05d6251442f88c5122101f647f81f110de0c941938329062e1d943b086fb0e9a2ec4821850500fa0c6c729824104860bfc1ee84c3104d0c6e0518627284e3f843eb92151cf101f6103831b064a0c9c194832b1cbe38c47328e611fca0154a1380d900fa36cc39180350da914161928327065247bc3898fe11fee509c28292791d8a49347aa45058a0a14441d6859b2b8d210e437884311b6231446848918bce21bc15881f11182231c46682eb21b12136426886f00f2028c2308891113a242c2d488ba912307c443786c3118a224440288ba918b02ec67448bb8f7a446c41147498e921c5244cc5c52411179e47682b10bce231243fcfdb0f7920ee012813d0e6f007403545e78bce1cdc41d45e7814623b42f3887e91171b14230865290ff222c43f813d014621bc012801d11621f1444c48b19fb21ef244cd1cf116e01e4230806a90ff1b0445d4869860a057c68847378146179e12f8fe889b7186c157421f8d6a136a0e2c86f00f1028e0e280a312520ca419589012b662354496910f0d62245c263865b10d2179c44c8923123a16947fd854f11f61cdc10f48698616226210fc87f096e087a39bc32b0652028c46a910f122e057c250865b12521ac4ad981c5120201a443495b503ce1cdc48388990616244a39bc1e72b6a0c9c19483f3113202cc1858fbe838b24b419583290146235488789172b6624a435887371246196c263889906162422051c92d01461cdc49681c5116256cc49486b110fe56c448b84c70cba0c1c44c8923121316948a948b1925a24a435880a3123a128c39b891d10de23b4acc908b21391cde2c489228147028c480421fa21622c2051c0a3043e1cda051c0a30e6f071443f40a3923a24246e9892d125221bc48b84990e6e028a484c901092a24a4496886f096a1cdc48e80a3918a028c4764805ab72243c44840a385d60acc0514737925224b4358865d060e0c9c1958c9f126256cc48e85e790de2264426892329321694830421f864a0ca4ae441c5925a05ec194832b038a1254adf84a1122e464c24581c90d2213aa0e2c1c503d623b20e2d4ff038a242448395b312521ac449d889905da19740ae8307064a0ca42d48821100a1c243fe81932ade54aa0e2d4ff2b660bb449486b10cba24ec0ae830706362264426892303d202e42d28fbf038a20849e487090e6e1d542f38193126e41ac12891d900e600d40698229043e479aa7fd5b312521ac432e893b02ba0c1c0f395b5113257644838fbf017221327dfc86f064e0ca41958fbf123a461ca7f83f11262167482655d98996244aae1c74d23b23ffe12982869277240449d817b1ffd1c9635c854f0e4956f60f89438ab6724a4193832b0c12182cad948378b4a20daadcc5a30b52227a837d06f09b155be2bf809307b9551612283daa81714f483c52f783ee41b284cc2f904be0a02498c4c9098e24c2641c0b9113924de1769098922716a464148a1815e56523e0d40b0f8121be21c886f126e228421c94b512262472885c32506520f6412383da9227244c21d893700d223ea49bc937122523fe36186b712891956177865490df0c9c19584310396442c349832509da0e0443784392b7a56e447f886484bb173412e4f5983f606c44a0c1d302b122864a0891d114210ec21c8325064e0e0447d494b8d8216ea4a3c5a511392506450893700d2228449b88fb08824fdc494493b8652551249bc93710d2110c47d493788723d62450c439122656f4aed88a12bbe4bdc43448a1864e10e488586a306520cac21881db03a61a6c24995d90612180cade95b92bba21bcaf295c3126e250449d894b128e2284262865b0faa1f1cab7493783ce0c9c19483f90612112c49b890b127e2514263815f0b46196c67f80bf113923fe47e844b11fd579619283270702219297bd2f71239576e48983ad2bb610e4193832b0862074c194910b0d36124c25c55db8872576c489486f887256e44378449089a2502437c4392b7a56e4435844710dd578e21c958eabc302cc1f95275813249d2aefc43922161a4c48090f510fd577621c95dba2161a4c193832b26fe10c2487c5a5121d5766193832b193e2312aebc1eb02be0642aeac65b0d6e1a122b4c0750ad208c2adec327065656f23a7c74f23b1574e21895d18d264dfaad4c1d90d593fa630d82aa8e770a3c39d94be8e7b3f84a13473b8e763fa4a13425d81ba0b1412e873d20f53aa60b582dc80f301e4754527b81b2520203cc325064e4ec2027c079009d48b626484c7080d3d761848305057137de10285270ac249ea6f1d5a9245937666fb8de31eba0ee46ec4ea99d52447c73a4fff805600740584f59864a0c9c1c04de38762378a754c3251cce0c9c7ac88ed1ee63c1c754853d0a42084c38987151fc21b3c7ff9426a557149c9554de3877e378a645cc8b0421555612f82ab05521a6caaa55cfa4f239d2450c5a5114157368198334a84f1514a1355cb83ee032a8d5c1f72355572625b80af07b5) (ReplayFast.packedGroup 6 0x12c90845598f06509a2abc55909de155a2a3c547291524ae7fe92ae803b00745de4929803a565a0dfc01d037d248e00e94d0923b0074a7d4917803a53f2110c01d0441244e00e915c8c2b007430a4911803a4462354c01d0d51243e00e915e921700749f84909803a4a9a483c01d238d240600e912891ff00748b848fd803a3f5247dc01d1fa523b600e8fd6806300740184517803a145a474c5c72411236e016801b022d23561dc83bf1d49210e10788431185234e107909690ab21541ee48d1891e54d2466c1d72b51231e3599160918b07d418c47bf8d6e1efa346c2ef0d1923062d2894a917f07ccaa648b7876653a2459c1f9208d145622d94a084db145413648a384fe42ba44fc6c32819120e2ed8482913b14b4a26489b8a424d4a448c1f92a49223e04294e0849704c4125488d88ae4f4a440c3c72a3105c60b88a6090ff1b0c60a43a18b560e82437c30919fd21b6295923290c71284880426d8c3e09b2398c2090e6121860b38a1890b71a6c156485587c612d41d54847856e112c3c64843a12e218a418c8cf02ba21e2402c5a528a106f641881bd11550fa632b865b0cba4f620dec3e9037a20c444a820f041a1adc4028839116622e40fa93cf099216943b487610e66211c0ad886d05ba0aac42188a6908f225441c80b90616083c42d8847038d0fa641888bc837b20c445e820f1062408c42a886107d206f435b8805062e1d84436c733041e08340ad82dd112a0c2c41c88a51172229c83585a50cba0b343e88823052e3b62430c20f117a20146878ce71a460a3c45243e9906222f442a820f204620c440283e903d643dc3b487610e66216e44a830b041e20e445288b9017216940e3825105360a5476c43e99062215440286b7041e408c44a8839114a22e443993cf0b4a0fa43b0887d23f2229a42ac8ab10632254185820f005a083400d8281050620c442d88f9108a23d446780b90b4a1acc0e282df05ba21541f488f123fe195c0ad88c310f2131c051918b11de044cab8950690b720c4107828305022254436886110fe1694360820f041a4d2c16e815b05be195c1418281038a47fc42a8895061600b400d81132a0e216cab8886f110207ac177885d126a02e48c54881912a0c2c41a8881017207d48c5487f910e0bbc4a4487d8ec21ccc3b4830b017207d441188718542071a437c4c9098e24ba430c0f3041e0fa4085884111ba2184a8381f51fd222fc158812128721d9437d814290db20c443683e911a521b6418820f0506178c49588650ec61ff443e868d11a6071448a48658d6e4f3c87b88349063083c14080f305062254106883111f2252442e85a50d8207d443293cf0ed21c1c436888902ba063c04982490afe5142436c83110ba252447c86c1041e0a041418865279e1d9437d81f501e6042c43895071fd2232c09082b10285219647c81f5112a02e4161830b041e4d2c08588712a0e3fa44658121056246bca1c82c5058e1da468581c6909b07f425b886a906323a410782830bc60a0407986b705d62134432881f0ed64f3c18b883503e2042c4184865841e0a0407982830bc6213417586b70cba0b0c10686850d0615fc12488650126225417586b7220e20d2114c2d104520b4a432c093092a02bc0cf950710d61adc44a910710ca128c424486b8d8a13aa426c2eb0d6e197410681eb21ee05743b487630e0e1ff40c7884d0d05201640283e910d5216e10788a511960a04085885a90d70bbc4394867841e3fa2432c89511b2340c429485f807248aa42dc8c305de21d242ac20f041a0b7c16e869b2735213e2bf8248909b15fc0498248845308a46ee4847823a0aa2421c60323f120fe7ec903490770b3c14d829d209920de30182ac906702ec8ed482783ea50e2402c8ab117a0bac45347bf85d64f3a3d2c65d22591a3625095d487d3083c10682fd1d5107160bb81c4843f079c8ec84a70ea646143e38141043d0d1e1a387930f4a0fa434693628e6f171c89585ec8e47191c32486ac8dfb06ac04291048de7566c87f45e78a7e14842aa40f9807a03e2289c803007651fa288c6170a9503e607c83348a0b09040da432b84760b92194cfa50b9a3bca193c2ed16890c966e78f3f0312382a0f6c1ed03d607a44ce41c5841e083433482e4814707ac0f4884480f3129c343402b96e20bbc53f4025830e1bca00ec92311da1b040e2802b003a215464191da803b0c9443780790146009400e846500d50c9619281c5838a23b2192c8ed10de01e4051846708c221ac0f895c5124600ac37e943886371b048ad41c5805621bc3c6402f84f617fa015c0a310de23b403c802b08ca00bc49f889f10b6049e43f91d0805f00bc4028126805f00bc43788ed03f24e643e28fd9064e0ca4093859d106e0fe405980cc824f00bc43788ed03f24e643e287f11fb243643df84c50d82028c195802b2ae20c14aaf812706361ef442781c510bd0c6e017886f11da07e49cc87c50fe21efc86c84c50d82028c195802b2ae20c1444d88a3038b1844a5b4127911a41c441f402f90de01e4051802b08ca215464188ed03ea22741959571126613244a386c1060a144c0178155019a557c3738fd9118e1ccc3b381270c2241ac9e788b70e1a1f4411282e70502056c32b941104ed00ae015836d004a1cda015c02b0636219447680a3038a119447e884703ea))))) (q (q (q (ReplayFast.packedGroup 6 0x7446bd9015008a14cc1a28fed193a1a7c06c8323006a33cc103836d108201543c280130df201d46448d2490eb4c946c048739452296c1758a1c90e31c5436792a490cb171c14793571fea16f242ec5c524e51b6e36d942690af0efc93c443d92be257421e896290a71be43c74851851e52fa39bc529051e1cda424c1410edb00f46b4876c8e7b1cf4389484580860442195c32b06010cc601e80ff20ea0cc2420c41d207920e601b9208906f14aca1f483584261c6438b87e90fc617bc27c9066823b047455944cf8a3e00f419b41d183a24c1c0e884cd099e20d49718abe906b13342678d5090632dac5b4849b14fd20be01d913c8e83110462b44d38b7e17142e390871a35076605781b283a3074426781d905fe2da20ecc1d103b20bfc5b841d983a2133424c82ff16d50746269849503a2076492e4731aa8e2cda269c4d3197d197e82e8c3a8c9f4fbc55a44d389a6358c1d78d4f0c9e134c6b183b7248e3272269d2eb09a5193e2698d89076a358a269c4cf09a6416497e864f1aae0f04649464f87760ef46544541896e47721f4c4a310550a7605d913e840702bc0dc41c58d461a542d685ab0146193a08eca8f1539034e96f89cd05d6273a051c5f50be6145a03cc9e708962c32016cc8f01c63f2c13e955f022d008e13b827304f64b8200dc01b10ba006c05181bd00460bfc17c88f911be22244a4815d03ea225405c81bd05ce0c2c10785a50d82438446487690ec22414399874d104641ac016893d098e410c32f81c710761f4408e8837119500b636088950b4a06f41738391230e250c86b910716ea1254a624023917a006e0de82e7041e006c41c88570d66211417f82f9106a219442081eb0ed21d8c32e815d0e0e1ff401685891092008c84182030321008e05184a70942008c429402d8cba028c0de82e700f254ac42984a909422124011d18710a1006e48f81bd0146006c01182f905fe0eb41f282e7112a00b443b88cf21c244443b4876111b21d7c399918720d6235c39790ee805b1acc44a85a5037a028c00d802305f20bfc1d680b907ca0b9c185820f0cba00b406981f521be1da43b0876b0e66208c0e28883098e05940e387d110e2047430182ad10e9071644a85a5037a0b9c0fa90df0ec21ccc41180b9038a2452114d083040703cc2f18286838b05740de82e721be1d8c3fe87610e9a1da43af865d0d6622542d2830b098e128443490ef0fa2404402883210451034e3598895017206f4173830b041e080c4178879106223c40f484c709420714383875f038e555c49b90ef2176034c04a8097053a1e3c3a0871d002608440288125297e389214ed271257e3f320e2c65d0d6622542d2830b0e6a1d4c3ea882323b2180c14e93d6805b1acc44a85a5037a028c00d802305fe0b9c8c38885005a1cd43a9876920d6208c86f83e911e500b6051801b004606f417f80a3230e22143778fd11129008e1d6889501720f940de82e7117222ac2d286b303ea437c3b487610ed61d7c399906b1046008c17e80af114e197401688b5096a0e441ef857f16e900b644a830b041e131c0b287d1038e21c4301811d055a2292011c1bd060221cc16181c50e5e43bc45a401b912a06f4173802d004600a400d8541115a240c17f887b222a23822a0c8870a821cc2443c1bd05ce225445c82ff110e23d404c86b7220d1cc644a85a5037a0b9c8d6858916ea21e22a0c1bd05fe15021f4c4c5112a02e418581bd05fe0be443c83e9119e20c439891d91076230a472c4a3224d21c6438882091bb1acc2c491fa91931b040de82e7112a0264883488583ee07a4442484b87220f7a421c6bf0b7520fe36283f507e20734276846108ae0da241ec1e9095256ea3a8c0b920d616a697287348543129493a429f83ee02e486e40a3912a0a7c2d480a3037a0b9c15088af10f1150644a85a5037a0b9c45e88ab115a16245ba42a1837a0bfc14f85a9115622540de82e7115d0a7e0518835037a0bfc41c40a3912a16a42d28541053e212c420885d0d66057444a80bf099606f4173820f0146211418b87690ec2488439991f9023a094430182a1055a20f214fc5a90a8205ec46488cf11f2239441884cb0d6619740f488950172169418588dd107e210c3a8870d0d1e0a7c8ec48dd8996225405c830b11ba230c090883f0e192376265889501720c2c107902311de20fc091870c919306f42d482e7112a22be360887da2264f3a2a0c1bd0a820be441c454182f606f417c8541115d1cc644a830b041e408c43388ef11ee10f43049061275916a660a890d1292221c44a85a909961cc449c81c511ba19740ae88f510ae221c0f488950b52132c0de82e70616083c35b88650ed21d8491087d1023a180c43e82ad11911cc642b888703d2225405c81bd05ce0c2c0af865b11ea1adc43288690ec204743e8860310fa0abc4644541912a16a4265887303d222f40de82e706160c0445582c3038a1adc87b88b50ed21d843b1865b094237943af87970e661f443fe86850a4643bc88b92f90a8217043984c15837a0bfc45c440f8cc2103c99c4bbd896a029c1cc83da94c3017c9964a19813241524a5c4a320d1216e9e6825f11fa216a4a3c0c30061251605580a511d924fe0fb907e927714ac91485bc926b1acc2c491a892671a8c34a864c9263128cad6492f83de24b68618bb28f07) (ReplayFast.packedGroup 6 0x424c654500d8b8e403280dd01b07b9479e9328f66948f291c73a51178baa445a8eecb79167e0bbc54051d1855a4f2c47e51c7837a240457651bf9f2237b41d98f68a377390c88f8f04a35b37e424951a985520abc107862292234f2c4884a178b8a24ea509c2b70566285a216ca130859465659f919393fa0ac458f518b85622e9a5cccb9914760ac45f5518581d6078a8b8c26705bd1d063a08c68a2d704140ac5161895231aa8afc26505b945766358bd905d630028a4d4651f4d450e2218c46a283569c5f44327864e2c9a89fd277278e423289dc8ed08652f361748bcca25b1124514512b811608e2894c8c31771306e26a91bf2a411a7e223869e970b29ec59a82ef16a5290e54482ef17091f0635a87c109b928d651a843b0892290a51acc1b146944762398d709d8b3b1426651199c7639cc7388e3304ba395288bc5d301e1445604683a4919b05b44664f01820e043c01848cd83ae23340b58f00a2273d0c6e783bf1e4d442e0868105006121e601b8878a20f48e410a51018a8e3be26fbc3211bed438624284b8a1b306f40db81b90086244a60ac1d71829430e0e9809111f922ae48988aaa177561432650a5922e245284ec4a71555422e89d8216a10f1344089507f97e250c461f4419883230fa830c3751af9221e44394af0a2d417601f8db09b4f00f46d350598c42152a1acc62106b1414e8528db496472c8c78d5047897a54d2821c30d03c5407627f850b0bed406e1d5848707c54006046891707553ff67c38f6d06e23ed27fac5010685306e21f8c1a973723ec01884d102b1291e9b78e62947b171c73e4a0b9cf636d41dc8e70868314cc1a049dd81a6277238fc71f284d28265058a3d14120acc5114a258bba0a0a09dc6190275282e94f82b1056e2e6a486ca47121a282c512490d921a49ba7f2c04b290d3f7e1f184b126053f6e2258b6a9faf0e4c2be4fd58c4a242a7e9c6a703ba10d27aac69b1ea93f3678286371edd3efe67f935e9eeb1a9c0ee94371ae13d562be86229ea719a49b84f018ad619aa1cac39507e93be600983689db34354208465f8cbe30fa768cdb5223e375a5e1c439178526264cd895b05622622764c56d0cc6145a762d1490c42145a752c4a714f939964bb8951056225ca730c473296611aa688cd11182d0d661ac854a9cbf266c4dc82b3131110b65c7842d181d07ce0f989549c633ee431b8fb49c4b12049814b878c9e379a486c90d056a2e1a6eed3df1ed12b462618ad107b9374e6018a5705622ea26c7cc6918e2129c56149bd8a8e0d9a311c6230c3e145a21ec9bd0879362648e8917092115de2bb84cc8b7b1fa42de4d8181460a1a6bdc265050d35d66ef8dd706e237ba216c2b51459017e02f842c9adf021c0624d1b9a3635bc7a986391e9535be31b863d1e992bb60fd81b093d72bb415889ea9ac700041a74d5d9e4e3d041b88f309aaf3b247684d5188460d926a7c6150c9934960a6815303c5348e9d38dc69a373c0477e86351df1267e2ca9050931b2634158899e9a33186c3264d11972a0ad45194d0f83aa07340da4d0b8d361a4432641a5834a066c0f14d0384ca00c22a9c51f0aa533fe0a7815703c533ce48981e299d3038c0184ce780ae4e9266ec533244532fe1868265110600c2654c8fb205532764c289a9056626524f9c9f316dd324e4768436991f245c2474bfb83ae073c0d94b91806a1bdc371935894d749641084a15972228545354ba397f60ac45d14c838cfe19f47dc4c158d42124258ec41d08ee3fdc3cc94bd001a10024fdcb3d13f60ac458e4b9f91da10c2565c0372b052acea66844e951f15849564a618ac2407250ec08d01121ab216bc2d705b209224e6c6a504e5004603980108fc3158c3f049639f3a3bac7668f3d04ba3e3a4aecebb1d3619fc75b49499e363bdc33f8f1e928739ec73b867f1ca91b8601a86e125990e6648b8399012112361cc848c927b05cc49cc16f0061247e27b85e50aa110b6216916a91e7011c0a58151110623cc058819509a5245604683a8921b0ac415b8b9e920b3c140a08e0e9207519c9d848ff88921e3247cd2e127e523de1848121223923d6846857107b923ce00d8883008e240405848f183fe04bca0f48ef8a5a4e42470c51d25b5237e01a81892025236628e8fde91af04e420a48cf804e045a465c19503c5232604581e2918719741769194917b186422d86529173149c1094013802629822a3c0130a8d1c8e0098722916b004c9db456b802615aa456c0132b5522ae009938e914f004ca4b48a58026533a444c0132685221e00994ac910b004c982488380264e5a43dc013295521d600994b88d5b004c80d46a58026450234bc0132375193e0098f748c97004c47f44fd8026450a269c01320a513460099000899b004c35641e38026078a20ccacb0c9d077e362845729bd004e0ef88750025104e2ea92c283bf337488f801283a340cc197401383a235ec6a780450fb2353c0e88d7b10f60f1420c80131b1e36246b18d750a46158420981df1add10666a780130d2e133426886a506fe193423444139a9e4c3c6ae841d1b0210e40098d8f0d2e134435286350c96316a0efd30f1aba0c7c20c841309a634646ba820b1b02077c27e924890f707449738d7a90f348dc98f4877830e489234fc43b18b5004e6a792ef241e35bc6ba930f1aba)) (q (ReplayFast.packedGroup 6 0x3b12ac8d00f159d4f664f78a0305d627c29c4d3d9167d176e97093f305be0b742ed9388aa4316948664c1b98365482762c69b0d463b12610c1b91bb632ca34fc69f1841562693c8f26aa2b0c2ca8a5585967629fc5b88b6903d600ac6f253d3a7a6398aac1cec71dc63d6c12e8f64aadf00e46da49158d361a8c3538ec48e8315bc48a469f8d3e1d02aacd11f1b6e0ef474048f991f248fa700d45d25c5106620c93f0910f221c7008dab24f250b47b55557a5a60eda605c08f05b608e259cc4a3092e302c15b8c7693ef2dbc4fb82b71671553e1759430aa9b2474249554786ba11a22f8d073003e00842f84a8995120acc558553198022e9c1598c68881346dc2048516a4672dbc59f82b3163d44de5b78b3b05662c6a27ec4fd246644daa95d23f0cd24fca464c62321fd021e04388c8aa4b2dbc58a82b3166944de27e9136aa331644a83d0391171162e2c58716a9ff382c72a8f2702023cea056c0ad014e23ea442c0e311094e1e30c938696fb0ad45be417986d23be400f8178a9fb17547f454fb86ca561c9c354e988de04e450454e18272299c237905aa9bf07f423784eca9bb2eac1588c04a32750c48c9506d851e370a5d0c35506ba11aa45fc1f720da22fa524cbf717420ac452454578d6e515a9f4d50f097128965128f52a55704e423552678ac64aaa554cb3527d22dba495c92b262d2a1e93389769397272c54389cf056a2aa23e0c4a30f8153466148a37056e2fa2617c563185d533e26183b6a187076c86154cd8112078aa38d1b925c251c2a62cb6f167e0adc4fe4c75894231d2a5fcf051e1349e47214e499e1249e47244d03a89e340c16f54b984ee48fcac454b78156029448854af910602c2948c235282148ce11a85169ea70a0c948828a897f3d4c25f4c17847644fa519d2331e09288677a92791c7d134606284d093bb2a5c069844b1535034e06989dd14660ba45104a9b9536305aa56c2c10e920852215c42b170d52ae13f85faa95314cc92154a19c8e49e478354978c460aba99ac13906c64cd42a482ae80bf0aac02f82a8a26f44dc28b548b88662b3aa3fc01529b9519e31182aaa8cb04e4567476d81ae1db2a2ac8d7247d514607382768be305e400945eb8be213cc2f5544d8b4a432a522c0e704e928d65228a3496472c8c782543f92120fc2a09c8a704ee140ca0953d9965e0bac5bc4c17a7b22f141768c16a87300ac59d5437877e3612522c36d1489507e93c8cd8a6fb301c2538aa297bf0c04a0684bc97a747849be4ab99dca3b8c1b88eee952b2f4c5fb82e9157120465ef8a951022301a839d07306d150367a9823b2a1d4f4e1ba8e78a3ef47dc5a951bf97d230ac1778aaa9fbf3f7c1ee4559883a15625efcbdf1529318e6388ac321de318a65ec5210a7e32f21dbd1bf27a60edaa04d343285a4a7274dce55105e3a6a9f8cf6924f239da9f7c03728594f8e5ff8c05088a28a273fc45b292538f673f85cd1c7928f651e8e3a9f7b14ac7de4bd585de2f529efc5a50b4629c2767cf9f1d9e3e4412e8eec94fb2cdc53e82ef16bd233646681b0a7b32a6c5545073a0e6151a9ebc6c70ad54f4e1de9454a5430d541c98516834f074c950419d834e06740f153cda53e13aa9e5c91709254ede3288cdd2a154ec6a4882769eab1a8c7aa53adaa9611b29d3c27527aa2212854c03d21514616476843306fa10da073c0e723094e9635386990ca54e6e36285fa9e1f1b14aa74f039e063c3a9cbd3450a1e5582821d3e30baa03ac073904304e14e462b983a8a71f40d437894a4a6fb4ce418053779cc654c46da45778bfe4f5443d45738ae615da67dccfb146d4dc61e28fe6a6df3e5c1d98df2a6c71c5436785e6876f375c1db8f5aa6b33dbc93c8e7ca6af390c9328f04a6873dac9a18f929e2354a47f84c1d856e2dba51aca3518393c2e0728844910f37f473e94091cc515d61f983f1039a076c2ba46898d12221a781cf031e160dbc7884f0386e60dd47814dab807e36aa9a5cf3f1bda061c70d5343876637ba996ccfd1b5608424e9ca8b1546274c560923714e5388e6fa81871c454a767538dbd07663ac216cc2d922874a7413b49078c36241a47ac5090a02143c47a4a45946a450c52253259482112461f4da78072369a6d5c037007636aa98fc16b22554c169829276a61f4b3ca879276a60f38646f581871e794c16a8793029c4b0f7471283e2a5fb14849be52ef85de2ee254aca95158a0bac55152eb839e06c2973cafd18822fc45ce923714814b967b892791d014b8eae78f66a5bf24241fb52db8d361a742a552d58c462442966c2ab0c3e17da961c50f25a94a9e6d780351b6d3dce88f8f72a543072c0d8491f8a3a247a027c31f009d21a60f58868a46f07c491b48a580fe2292110c1bd0441238601e88e0a2e3149ca914935893a24d2011c5d500451f4e01c87d28cc7198c8b8529f80924dda246c1750919472601f91c88cc30f3437e41718cc205c294dc481078a14041d4802724eb140c20b526f80ce018c92ec01b00614966950949281b7081c06d4869898e21a291cc309253548de2d29558914b007c4524161841205828b0c16f2951009601d8024921f083c4874907a796241a417c53f105d38067538ebd2812380260dcc1b22c22afa4cfc3ad133d416e82d8faaa467564478f52258af6429400e522383f6) (ReplayFast.packedGroup 6 0x914311826904d604540fe84b7036e059c99f48d996de5314a0388772c2607dca26462384d609a41d6836d048a018c033862313da2884a1c88ad83fa0882311c5990b2e0eb400d8623055e069ca1c95f484d709a41b6801b047e0914363806706fa22b42cc8597061e4b54311826b055e0aac01393411252430c9d3854b0d3a3282456c9ed237509ae18792d50c4609ac0139341274e0aaa3a0c741299a54ea455d5a716d51f7e6599361025a22b2153cfdb13f109a6134955d271609a4aae828b048a08fc985836d00364a3c96187df054e3d4c8dc8ec90a3246ec486905304264dbc2d7929d0e2a1b3c39e42a7848a1f7c134955d05160a9c11f930b021e07f400d90c3115623624f7d4271ead22ae44e88aa91b3454427648ab851a0db41be86258c4a46ea3efc26925864a64aae828b054e459ca99930b020e043c0fe801b247a571ca9d8947003e1f7c7a988ab1f8611548e147df8a320db414691bb06da18941be85af282e1f7c46c8dd71cc64fbc75348d9a23e21ce6da8e73007251023efce7d1ede511475e473d8c6e2362312c5af269a189431b85550fae1f7c7f0871d042638aca138e6e8c4b39f475e8f890adb1cf410942a7aaba0914153823f258609a494c89ef26160db4439859b247a4eec2b691b91ea61894567846d076e4b8a439d55d048a0a9c7e2823f13de09a40838873145705a493748738a020914aae82a71f923f1411f92c304d227bc7e3887325c23d4c8d382ae90e70a0c961930b06da54cc9748a2b1ea64eb48078acf1e5231e478c915d10e62ce4acc4a2b84be504434d869d07ee28ac1a98acf1e32452448642a7848a08fc9618269253227bcaae801b033212e49708f53054e4b0c947923d2776247431291ac854f4b0c25c92e11ea64a6414186c7020e043c00d82a70346251caa08b03218e4b1c26686250829431e96184b925c23d4c34d82ae8b5f3dac88f8e78854f0a9c2d788fc93df0a2c13447af815632a2134c06904d215fcad942698f5e557411f8b6f0afe27b4a0396130d7221dc8fd87f70ed6584c35c88cf04d22cec15b93cf14060bac4f742699d5209a49374877ac2e2dba3d7d55d048a069c961857f0f5e07f4acf8f9904ea21dcad950c596be330e59b82eb165521de15489ec8f5f557412281b9092a0db42bf87af0a6243123e0d5d915b2579459f47afaaba09140dc8495047e15fc2cd923d0ada46e43e08e431c0e371c77b8f211d863c4c9c4852b00e6330c3d788770b4a431a862d1bb0f832dbca6294072c261cc40fb90c5218e18dc34585a50f822b92a0cc69312294eb623683532759428685085eaa82f505ca0c96218c7218f47db53b583ee4ed2b0fcec905c52b0e7e68f6a95172a2c56182b315453626947923d1b1116be15790c3090a0e7c2d784ccaabb01a4b0f857f2aba56cab0fc0692c3b0a2cb0dc0432895508e15582a90d26508aae8c2ab2ba20aa2b0cc98f0132272ab0ac3271a355576398940716de584c35c96152aba585e56c82b713bd585653c82b71391584e5a082b713fd584693c8f04ac1f08fc47c560d88c2563ab05c9f5162e2cdc56e923716b958261778994a09707a404c904aac0f078435583f4ac0b0d542d683f082d305a40485603864e346c5b744bba37212eab00c3f507e616b41b455eb88c257ac1fa55ffab363cfaafec1d5214a0fcaae9c90907e94f5eae9842ea7774f5c2cd52e5a5ca4e1601a803b1b694b966fe80371b590c969728324973f03945cf4f7b8a9e2a62799c61927753cae0d0819709a539b67998f4f06e23caa734c019270922767bd889d1cda147473455fb837e1b1c2368915230934e628f8d38abf3251c1fb55f7861a09baafacf2724ca39528f3d1e71ce944ee9ee93f522750e56018894707295566119826524dd2a0eaac8a82abe7171c57355f19caa06346da4ae795ce084aaf7c3711ab1579e0e684ecaab329bc53c89c9246e29d2a67d5e703712bbe1748aee9e5b0eb491e94ce84d709ac7964575a4ee15d2972c18b031a36b263cd55925c931d663a8c789fb73f6c5b748ab821e22aaaf6c6b90b71467e0fe84b7233d44ae0fe81b71bb644aa794ce57223e3ca2af5c1cd19ed57a66d293c0abcf045c07081b6abcb51345a055ada596471c26153df834651fa977c0a5015600c2796cc912b592f360ea81cd03612c0e04492d28bf341f42fc49d5889a11044ea411d823a2f3497782c305da047253bc5a30b4a2a849ef82ef1605275e72d911f1e5920ae4f889d710550c9e6f1832714ed57862d287d4938f129c4e355df945e1ad435f8c7a928f03044a35205a40a17aaaeecf69223e39daaedc3f7018254eaaacd5591ee157663c68b772a422b8aaeac6950a95560e88c92791e4e49e4ac155cf86ba4162ae4c9150865068e0d1819903c5233e00b88cea6df3dbc73e936f24f1571e97492d322ce4f724c9c99b12d60ba44c955c5933626ec177896aab7f352c88f8cd8ab77024447655b98a562b9c10a55b5863a0c8c7b255b392fa2cec5708b6d03ea5482ad8c1fd09d55626ac48e548bbb17748dc4b1f967e2c7c57189fd246e2ddaad6c8fd05593dee44e852b0a423deaad5ce55223e3c9a5e6cbcd17dd56a672c92791e552da65b8849916d1569e5b4849716ad566e5b58a7f094e2dc2acccc4517e20bac5e75597967620ac5b54ec58d26))) (q (q (ReplayFast.packedGroup 6 0x4214313828122ae12ec468817b00da125a20cc06700d214bc20c446d8a424a542aa4419a47a15fc00d84190c4e0db4973934320a64a74207d3632a8510360b38cc7081e31fc2ea823f081a0eb4674440f82ce006c63f823f20fa14bc20685970c2a222c1d6806700d209141b683cb081e06e419395fe881f045c08a840f04d24fc220cd0c309b510367888167823619440b3411b86fe046a135d3dd09a2044a0b8d28d02d33fc432486470ad5046e20c846d00d205a413581710872091411f836d0a5e178c00d90ab0bee4a34140850f20fa0eb40799467081a39244e5898f142a07a4ad48a9b01a61ae408d82b717462e5220cc46d00ce01a41be806302d209ac2978171048a0db400d845b08c217cc79684190b2e0f6c49485110d3a16b480084bb0502105424793f1064a33aa25dd15727ba234220cc01b1b121062236c26b0bf605a4135817106da118429782451e5a566c9f8440da97e3b4459c9588873f17e4193416984d614bc0b88439048a08fc2bf836d003606e47e48fc500c60df4034806721b200b40f281fd05520e7c236840d020e49bc0b4856f283210dc7949579177a152c2ce84bb1646154e21690cb142912ee48694be881b4cfc20685fc873f09140b8826b0372006c03190d903fa073c0bd836d0c4e1924323856b073e041c051926f1fe214dc03683ad092f3b445358e631a7239e21cfc39f18fe5444134439f9e220eb49f8436b8516012ca25426b84d605c40b3846708c2019ca2594392bfd09ae1bf816702e2116c13584611a160a0c20a9339048a08fc8dc817b06da57741cf8be322ba125c2518c6484d70dfc122816706da10e40b8862708b611842338d0b047e46e413583ad037205ec1b592ed073d0dae99c80e5267d09ae0dc857f25864c2c6fc9339115616ba0b8c2450036368422d846104d61924323852f2ae60dac2cb84bb097a05c405185f300c60df40338511122e1a742498175882a37e414041718a5e31fcaa88cc702e255340ba926e8977006c1228da108b6118413586490c8e0dac1e88597075a14bcab98627092a10e411f857f06da05ec25a84bb014614dc1be85110b3a1a748dc87a50c4a3954731915d25ca135c2a98e788c4b36ac93c8625227a375c03a8f608f4b51ec1b6827d2b0519964c68960897736841358245047e006c22d84610c92191c1b58c7f0baa0db42979573075a0f4425a947b2b050dae29795731fe2130c25c928f25964b0c332856b276628ac0e78f9884d736842338461047e0db41b583ad07a212ec25e92e12c3a09aa312d27914d6375a25dc36b096a05ec1e883ad1b42116c3138245047e0db425d839f110e16fc20844bb9b420dac25a83d108b64bb40bd83ad048a08fc1b6839fa3763b444398a6b24f201cc763436b9b42342c233846108b6189c21c8245047e15fc1b684bb0972130c96592c306d6124c9d984151bf2006407482830fb21b34b0592e52812414a1b5c01b25864a3c3138495048a15fc1b68881090222742d7828b1ea6043c146861b26a2242c1cf836b0c4916be44e85af237621cc10987150d9e155c2aa85a109ae25fc4fe81ef16f22cfc59793890f49368611f81670a5e42ac946957324860eb41e88ce986da560a5d1c9cb056e368248ac915174520d633d8834997f5884a0a42d98b2a51c2045c08b05b131d62d695ce981715ec6054b6989aa577a569c6c5270d199e3339290959b083c67440118d92004241dc307107528ae48e91ac803b083400e49d9841e32fa41ac5231069236622d925887ab3b3c79f42a78b3e16843e5416780d2059a135c3272b1109a65b48b6a82cf3f6c13489d902ce0f1c1ea823f1d920a2c7e281071455059e13489d9078e0f547ed8167075a15fc11f88d9022a2dbc13584e509ce1a440e482e32c2909ae153826a91b305ec99b82a711b2391c6e48acd1e29276613481671fb627641d6836d048a08fc56984e528f2139c34981cb055e31d2569c2690b32165c1418fdb02ce0eb41b686c715a63f246d44ad38036525c97188f92b922b3a1cac357072927660b38269075a0db42bf8ad328f250e45b78b3b13b227e2569c3ad06da431a566c07514d52b263f485ea8937126c5668ad309322b227edc26922a23f6c8a88283051609a40b38da90d8e038c11f85990b2e0f5c1e883cb075a0db400d84b527e649bc0b481db2b922b3c971515184d212540b3857f22a251e42589584a34f430ca4b51518afe0db413483ad02ce0f44863c2a711b252825c4c0af2781059e1228166922b0adc5c44167922a059c13483ad06da3f6c8638ec927e23b449ac9589031a4b5a863c28b003607f4087806316052bde0398a6a93d727ac57b435786ae57e27edc28b096e586a794c46d2a6610da768cdd724f236d2764c33b2895381693c8e789b53019ca254ca183a6076cadd4c798c4606340c58da8922b2454b0e816698eb3b44ad594bf2bba2ce60c689ca84bb3b0c7898ef71e2e097476d48739cc639e473e863710e529ae01b8a6a922b059c134801b0b2e16642368139015e0a0c3638b39122a3f241be960f086d2ce614584b52a660f2c08785970b3202bc11f846d0d8e2454031837d2bf610dc0ed81689607244c0db49d9856e288224dcc75094e126c63b4325864a4d2a311ce051df606246e2416786fe059a135c57f0406276446c87c082cf) (ReplayFast.packedGroup 6 0xb847e58650815b05ac186801b08ca117c05692e302060424692894710e606b49f482d9082a443c25c487380364b8c081816b061a34940848947021607ec17e8ddb2abe4b9c439869d27aa4d8417052e78d2208f4171487385fa21cc11e8ea8a5c707ec17e959f02d606d405684652a2612e2056c1fb003605549718697015a567a971c15505fa46723ecc0e10fb14b5e77b8f410c6e3d1296ac03724f94b1e1458b6ea3eb153c8f54bbb823643ea54fc6c1060a0acc30591f5104d2a5622a8f1895232a545dd8a91153d2eee1778bba9a8f42cc38d86e30e263fdc01b856100ea0e3c05084751a8d4a762788214a52f4d744814ec5abb64ba2217cec5085d4a560e681db02b1054e1619276829b054c0a694aea52314cc98c50c395921dd27aad0c31eaa0aba424c0d71091498e0c580faa4b700dcadc84f921d5496602d837b00d54816298920ca3a7010c0aa93f490e314844389352a00f401c07d51c5a1664ab438a84f5252d1cae02d8045068613fc92792512ae201aa36fc0730e561b7c3f1922701420bb4a9151ad811a3efa8d3d2630f094696396875b05e9436e86d88269d4b233c84949f5966e3a944fa516da96e3f24157516b8c3652dc7e484daa2c327e45b782b7167525160de8945034d1ec64a387b0a2a30f7c93b8248a28b175413e87df14c544e64e39119931a149c7da51158a4a34b2883c10326a943660eb92eaa18f02bc055877a818f07d4063505994be4fe2829c527220d411e5208c19188626b47948bf0a04f4cfc0aa8e68a033153cb094c9fa66a327a800c03724b640ba791c5a31e452c062d185a516013a36abd863d0c723a327fcc10f12163d4a796c1bb23c2469242ec32310b93c1e7838f2c9fb7118444595a10c2921d652293ab04e904ee43a813a8c8b19144134fbd8246110ca4d480f83e2111430482b7101d3e6623086509f1702e42d2892e9ec31254a474f2d88aa0d4ca4f95e707ed3ca60f7844d0d7a0adc8b691da868f02ec81a83470dcd3c8e05d81ef056e4fac78ad0cd0ed21bbc3cb936d01953c1e1a986950d4611549c04ed1a64a3062767c1c507ed3b262b182309b4f0a1c1954d2d807234b489c4d679b56369a3a7c74f21ed2ba69f088c093cb27941588ae8992f4904a214b819ace2e0464b4ae78a562b9a649c61919253afe38c87e90bda48042e28ee89d5f48144014eab9e0e49947234ea585622c5a747cff922891a1e35b86869d173db47ad83b51ed139261dd95c09c4712cc8e940e99bce37e407481589c1b09e47f14dc980d64dcc533846f1ae1235e46b88f89b53015c0624da188464162683cd071d5e3e2a5c5c35d08692b1e2218ac681e307540784725980a2e2c601899b0e4a28a26c4c3b31d55178634985e093a327441778a22957b2af48e28e22957b38346e881891e91127624e849f15792ab65588aad088a2742683c53d0a8a3afa674cfe119bb14fc1114ca192020562648cb5b04ba31968938b3698c72d4c5a88589168d2f8e094916a977b17fc3284bad8a8e0da25d1d4471cc52e5629389c6969b09948b04b3986ca0d8c00a8b4c965f01d4a5e44a58ac61292588c415050d2abeaa59022945b28341414a2b980e2eb41598c70944f2fa45cb82b3185128869df93671211283629994f693fb06f4b0f435989261a741ac49d78272557c23449cf955e50c454e44a58a46164c813901887ab273c1ea84a4939f2d7c7528b5a939b04bc0ac4487890e44524e3c98d1d16148c746498d8a42147428d8e8e894b2a142528b788c8b153c32249619f6e3e8473c88191c39253610a8f231f79022e0f180e7011522462d8938c83e722440f948d1912223440f7899c81e3076c07889469273271c4e148d1912207cc51644df8d6a137a455c1ef2a29227628f832e910f07c40fa895a83e707dc0f94873abee27323ecc19702211e964cd878d1369189608584c286af005401083568bf325344e745af941a289a25fc4bf0601046e121811a89a33284a4944bb851e2c42254c0f103920562251c63d1a0d103634995d485bb0b74648893887ab128c2548a8086b313342a5891c8663505c5b7425d96d62d5c2518b7082eb55dc81b4167aafe0a2a08dc245047e15fc00d811b02ea14c41ac859707a20f1c19d8331234e0f540b385f72156490c2e7907d06f601a412e836d081a44644b18497a69a106631e846c881b10bc50a89630b6e12ec40893e30fee1b044a6950887ab3de432880a306f61442198c17506b20f1c1e8811b047e0cc4328908529e2337463f848b0baa09a41ea435982ea14c408d837b29dd05d608d8245047e059c0ba8359081a165c20c806900ce0eb4297836d003617dc85592430b9e174483e946709a20a041b6801b131e285424b84bb1022272c89d940f13ae07a49f180e10c7a1b0418b848f07b61da41c1875f18c51346a508a21102212ee7e494792915125e1d6836d25c5106620683cb075a05d40b3852f047e0db485592432b0510360ba928d02cd0d660ba83318bf6059a0bac1670a5e046c122823f06da006c3138f79210a018c0348067081a17cc68184190b2e24a430a85370a220d644458355092e469c0ba83ad2b0609f413b80d1004e03ac249904702f612ec73183311bf912ee93c846d1ed5125e1d690850c4e006c1e59001097609f420a88d100da0c9424b44bb875a)) (q (ReplayFast.packedGroup 6 0x58141b0824507b612f4286850b18fe2f4424a80b306ba1c8c3248ba1027a120c8208853048653fa429c993152e24fc54c472b875a4a3a1ecc1b30b5a0fd406081cd03aa0fc41b0960507b118063008e790a3e398a300c5210a5a3daa1ecc245048618020d9c0e90b5a0fd406081db039a075405983f106ba0d84b0296070a1a0f940d989a1008204f49fb8d7b00620564068872b1cd60f64a10823d048205ec0da84b908ea21cc7318e331cf637f4738803d0ac60ec407b8853071121ce10994810e26385470f8e0f1c063fdc1d8927087b3268439593f7027a0eb41ec80af048208f421c8093097a4b844398723090653fc4c98a9710fe312a439d23b064e57d20d9d60517ea16b41f8836101d2581427f83f5039a0cf482880c103aa0f9451a8d7b10e606cc9fb92e518363ebc7c88ded1cee2adc7d84d7b8a1a142c27f910b02aa2ef2439c50d00ca00c424a93f72b5a130c173886110e528d6b0284ff0b5a0fc41fa81cd17ea0cf4828850903b61434a4b80e906ba39a46bd8a350b5a0fc41ae83f50a162e846f390852a064b2496c4d7b99ee10e46bd4c499d561b0435b8c489d572fcc3598bf69af72fc45ce8c41135a0c6c5204c4ba3fa572a5fac4ff06860f72300d1c7234606c2074c6010b5a0fd406081db039a0fc41ae83612c0a0f945fa84ff0686091411f82430a1213fc28694970a1611a434f945d01d2468c734928b275244dc75540e98d3e11a4286850b01d205648858c4a97eb142427f850d292e142c5fa89a1008200c4120823d08d21a7c074815917c6312e9b0896297eb0d0c234869f1f523e3c73a8f671bd63eac01c8ab79ff24afa300c5ad07ea03041f8854906c2581427f83430c022adc1ec83dd096e268487f850b09fe17dc2868241169a50e489b8ef6969b2f441454ab78c0213fcb0283432a8a142427f85ad07e20fd40ed850d2c0a0d843009497039a03040ea850b096e17dc55b869109c22d345e881591cd24ea25e8d10b23452d3628584ff0bee090c11f82e32c052ade28585ad07e20d74300918709fe0fd40e685f7096e125428481db0a1a58141b094970afe581c276907308de0554ac28d7b2751180694786012c0a2d3427f834320a22adc5b74b4d8c0216b41f8836109fe58141a18549134243fc5b78ab7168f44dc5194ab796ba2d1c4bd8add23ea2cda300c5ad07e20d841ae83f501825814b03860113425084479901d2565180627f834320a2076c0e6850d0c0210e4a96910b02b1180628484ff03b61434a4b834320a21804486846f1e311806284850d2216076c0e680650062218455b8b4d0c02092255bc2f9203a0a1c1298c19156e31044d68afd23ea2fc255bcab718962fd43a78bd0a0c342147bc857c94c30ee403a90b314c215841dc9001094243aa7fcd2b10f1d3f1e042801b0082534c6be88fb03493dd61dc8f929afb2684934805700b206926bbc1cf09da3dd267cc1d51f8e58021ebc3d7129e40dc02381ab029a55da60accb9030e34f2526cdc70312381a4f2c1350551253e4a789e51a96024c66c8245048233f438c87e919b20e1c6c58d151b0a34f433d883693cb253c9438699039e27942768699039e0dfc9e649e5929e1a644f28a4906fe3982524c1dd0d4e35c45678a5f06f610d24f2c6a10d5607840eb86a700d2055498c916f1ae20f241e9869f09220fd49cf494f929e28346a58cd919fa1c54367852d13ca05546b88a0d1a9633bc8308d7d255234a24f2c94f13ca06ac516c04713d339a408949e5929e28344f28d4b048a35dc1dd8d8493cb253c5068d4b19b233f438d8777269e0c3c0238241048a01ac7348d3d00b62e2467a8a491ffa19fc6bb494f8d4e011c4a790150a6642c47e080a9182a006c8ff8069230a1a640e786a7241e405490b8d7109d22b3a4a7c36d2b7d216e871857921e50b061bf8155008639a48da811305820bfc0aa804306fe01ac02b80591cd2044c8da935f22de0eb490685070a06521c90e885b129e11cc8e086270d2e067c6e78f431caa3cfc7a2895d8cf2496a4a7c37f243a483428181551cd246d4021811300d6016402b935f0a0e07f497142c182aa010c1bf806b00ae01647348113236a4834281921d05ce0b0442dd29903450b061bf916f0086521c0aa8e690226487417391b500d6015c02c935f241a141c281851912ba3fe442d869703fa4b14239846b0c9a4dcc3138d0b145a1abc20b88f921e643b41128383129e27a45268a511286252410987190e960b0409389e493d333e4a3789e8929f2564a37894e9ff30dfc02181551cd2044c90e82e7236a4d7c90685070a063fe24aec2e702aa0dfc73491b5008601ac02b805902264d7c90685070a0648744ae92e38d2e3fe67fc8f530c3655228e0d2c51ff12576173815500860dfc734811302f646d4035804d26be496490685070a061464a43921d03fa4b1423986271ff20b0c4ae82f50eb61d7438c8801042617a473e495d85ce250c4ae894904261c4c38c8fe10eb60bc41588223284e4d347c2510f8d661b041795075aa1e0c9c25a81b899ab00e466a40ff807a03fc83a833698cb07ec8e0487398ca2d6a42ac0af10a902b60fd8873015a05640fd801b05fa567c84980ab11f5376e4da9127133521ce081816b061a07ec4398d250d5a01fc17e8fc49a4b006c3254873815a05ac0d6955f210a) (q (ReplayFast.packedGroup 6 0x4f445480db198a1a8631b8e2081b71cac27486a1036e363c6988473027a22a400881d7129e368c67180db113600ec6a2871b0482369c37b8cab1b2a062407b494f8e5602dc1a185030a3213a4008830f0c6e338489b921b01a24ea2454c4e90d421cac00881d7199e34d46578d371032036c6978d212482369a274c72b243a02da181ca5f223906de05b86990d4e485c39580b7243a00446608d9b1a66337c44d87190fd214846cf92850c6e0a1c36b8d9080231cac05b8cef061a0c0c187894f141a53dca398fe5250e146428183ad252606dc2748cdf1a66366c6518c851b3e34746ce863724b60044147866d238a2e0c5c991b3151913a60db80b70e56283434c92870096073c35388a909d205548e98dc8915302dc3958a0d250e363c4548d30836f253c0e781d7036e08ec05b872b29ee141c2818a0d250e51cc025894f03ba07843538e03165205546b8869f00c210cc48080292111245638c87e90dad2336a7b8503242520e664c8cd91b0a351c6af451399b2362c65c8d1501ae144a3a4c3010e9116be48a85af149d1cae05b837f0e561a643538069242e29223a4c9ed064e3482395c699016e073c1bf84ec8bf3079ca0d85f8870f0f14395421b80c2019401840b7816e090c66c8d4b043650dc93242578a3e45da05bcb81047e34a46698d4b061a073c0eb80b71a86338401f82150e261ce412b838701261d24943931b036220423a4d24119c22e046a5830d061e1a9c69e92411b2604f43a4810119891d2618781551f964a4c6d18d310b7e20e212bcd0919de347c12b828f058a13e412c40b79702352c50480b7043604f4677853f00721d240aa8d710c7a0dd489e8cd88e93024c0e781d7061e06c408d874905025494466854f16dd2336677830d061e2ed4686828f16411d2608d9241039e075c04981b11962036e1868a9b1ef6047205bc8cd141204f4677853f170215fc6a5831d061a073c0eb830f250e4e94232821b08720554049803903621d2492085d504ee03446588a9710e62a64a4c944d0f8a3f6406680b5016e036a3a4c1550c4e04f467782810e92452c1478d1494132e042bf8d4b19a2282410d8d01039e075c04981b105020c3c60a8a829a034e94680811b29ad340694381bd0d561a9c02d92830a9617cca7595392bde507a504ccd11702352c677830d061e27b4140811b1412468c50a837100b6153c69d8d131a020a3c1628b8299a32e04186830f0d4e49046688d3d93da046c73482770baa0a2c0218dc899a30c3418792870baa09dc08d8e68919b2e043558699039e0c3c353821b012635646688d41250e17547e588cd1a7a0c344c94d41861e263a668c21b0126352c0e781d7027a3e3c0aa81b124820c344c98cb199a232c40808d409ab32e0410d8d4b0072024c1878d59027a3e3c0aa82812806189c75587489f1f1a6435386531ae218f41ba806913513aae18681cf03ae06c44c9474999de334468682170e9232026acc30f131e046c9af8627037a39941408bd100b635649408cd8970334f46a58cd304360c34049824924ee3e3c5c083dd1d553e3e0498b811f1e49946704f8f99b249e41b683751ae205546af900102f651fca6b421b843632627bac0d701ed086e4a7821a9d570b9c86c8a909c13108c9514e039cd20bfc8da4dcb928e0fca6bdd3451f75359e24092ce95770cd43b886cf0eea1fa42f684f71ba92a4e55d82eb1525340e6eb81871e4d33966e783b91e6d1f8616287e084a316941284c798a7a312c89e87d700024d92625c53d06e615523efd20d09fe4942017c5d5005d1cae94d877b002e00649cb43a78112251c1d342d981c63f8c08b8cb3035a0b644a387de869b0d34220835084331cac7c983b104323daa5efc27b260108661d6821911c63ea210ccbdf202a0eb473c8bf51c3a00ec21c821904823d0210ccfb7043219ec38c87e9282e17aa5fac1ab11e657a2229c4d50282114a5efcf93076a3eba5c5c36f19c92c0e33d85ea956f4f740584a61aa364b443d148678e321fa438d803b0b8a4b7436b472b9eea37ba1ccc2f90e5500a601483988a1b219c2864a358a4e2982469c8d311911f7e08587de8857072c21548f3929e23ca452c94f1149274e022925892ab04a488346218c422e2a468c32d1acd232e0b7915e83e7234426a81f290ff067c4a788ca90e707e49da483b859a20ea429c20d2449210ea7a913a89fb06f427e472b837a340a1ccc01f07311a267e986888c4706f458145f18a5657ca215c1db085515260bb86692821143630d890a89270c24358860b0d1d10c60258fdc83cf079c0f481eb12a90f6663c86231b96061c7044367886610c42a4836686c356847f6435d819a1bc442141b3ac0a13fc1a180e903660f6439585ad07ea07541f8835d06c25814286850b0a1213fc947824507b617c43288d4f09c2535c68583db097a4ecc24980ef050e2f7c83a95f48e5f090c14545f1836603a427f85090b5a581c1f883f507b24a3cb028361048a076c2869497039a1cac1ae88530d8a4fdc8c391a30be2090c11f82c32bea0f942bf887310fe38543978e0290ff061c4e948739bc21cbc6e04853836603a42d683f107ea03041ec928f2c0a0d8412283db03b607340ea835d0a1a142c63f8bd1097a214c0ac90851cd24eca429c0e9036616b4b0383f10a920fd406083d9251e) (ReplayFast.packedGroup 6 0xd5e03c846112e24154ac78a7286772c241ab833b16090d5e16889e712e22c2447f8af903de0c3418987690dde01e4893835715fe40fc1a981db161e239424c8afd28562c1a19dc2d113ce0c3421f9430861b2b8418687690dde1d9437d897105a2279c0f78b0b06762c241bb80cd21b6070c049814301e6061c53981fd23790fe6377835792e20b444f381ef20690cee58586c1061a1d9c3f887690f8e25c416889e703de42d424a8b0f05d647544a5867f15e22c1c57e94a521ca2bfa186c2d113ce56f458542d185a22c249fb807885a301e457a82d128620ddc05683f914e50b4657a8ae100d22be421d8b05025e10e4587911114e6042c81540798b4201e42208afc80f30c344b88b0b15ea04f458682b700f22c240fe93eb05a2046c0fa86b9112a43d405784b722461a541f18aff06ae0cec31182ff15c111065868b0b15ea0adc58782d10236162478f407980f222ca186ca73088216845878b0b15ea25c441387630ffa1d840fa830d161a1ae4168911122420bbc5848afd0c7e1a048918aff1e0e461c5828b070992182440784a111223792340c97122422bf48888b0905de07d435c84b1195a2c1c26388850d1918fe5858af512e2209c3b28809161a1ae416892f529462bfc7838b048b43279c03482d088830b4457a8b0d056e01a44f343f9a2222c3a168c2d115f22c3457a8aff12e22c2c2a790be85a32be4586897105a210e422684470882279c5848b0503fe2c2c35c854f15ea07d42739581092a1a4c587908107f60fe457e8589224216dc53987ed0fee12cc3fe876b160e0c6432d86390d010fe625b918714e62c1c87b87ad28510b4657c8b0d05a22c24585854f12e21aec8e787c50fe22bd4a18863f0b6e19ec58742d185a22c2a1bbcaf515e20bac58742d195ea2c344b88af91e52279c3228ae105662bac09c8b05025a07fc44a806500c21bcc168872b0496251a168c9710c8a3ca44f3806100ca0acc5758ae10a9e1ae444b8a7307f2055484c8af128a6556c86787650ed21d843b3868b0b421e1c40486ef0e9a1fc48d9837723da032416885b70a5240321fcca73025a22540ac8be32216251c9ff8a1d28a60fe42ce90ce99832abc2354cb98062102c6474b1b93f20ac458d4cb188922e5e1588b96995f462c52a4cad892a12c46f28b069957149c874821493ab27545564b19a90a2c6241cc83916dd253610b894c85a305741684ac7958e276a18dcb3b12fa2db44fc831b1635328e87f806a993336f41df8eba80230044a284c978022421a642c0111a4931ce0088fbe982b00447e34bfb802235f250ec01114390536008814c976b00447954bad802246b2043c011010d10be008842e90eb004443a4b9b80222eb21acc01106b105a6008816881170044045426b802209aa3a0c0110e812e1e00893de834700440d14179802205e20d2c011034910ae008842a970700448394a45802229125c0c01128252c4e008939081cf0044073419d80220672577c011170d2a3600893a68ae700442b94a7580224402538c0111735293e0088ef89493004467f49bd802226f2009c0110025151e00885468e47004439148b5802222d22b5c0110ad5229e00888a69113004444448838022220a43dc01110f5283e00890628d5b004435646a580221a92327c0110c9d134e00884d2899b004426641e38022078a504ccfb14aa110c62b494f80220654780819f002524f613e8fe2915333ac6398cac910b18a4448483996da2d9c2108b608eb307bc066475783ea168c05d8f15104d1d260858f588c970044021864b02a2044a395c01103f633ca370c01100ca2e6a2bbc0110aed1aae17c95548d4f4f9456c40f981a203e234cc0bb017229c45778aa08d0f4a84ae945138036488a282c0d7030e03da07cc17b01f113c60fd822089d31b74371879f0e364a7461644bb80221a4c34d86a305c6221223fc7570eb61e7c38c8213042213c4001823088fb00ec3ac4437858a12ea1d7ce491f2a0ebc7d8443594060bbc4e4430f94ea2c4c1778b248327128432d815f03d61da43b187070ebe1ff4aeb819308fe11f434380d90dc10c36182830b15e90c0e025804707c507862e280d92431077618595e083af3a347438e46839f0184032893c82e329f479f40db81b6354c50782b31451036ea6e8a58816f05c4008c6a7016e1a6490b81d700221cac0ee86ab03c2073c90e834322de13fc28183ad07a60f141fa935d01b604f40ac830308d212c42088d8b03ae336465c88191ad50c0e05b872b0022487c35393691071036e39580b7068613fc0f086ab002245bc1e283f526ba48743538699242e011406d81dd061a0c3c6bb846f086e325c3a441d781b6004439580b703ba1aac0f086a7141a51cca7b9287078a13fc1fa935d03ae05548e9941c83af1cac0f086ab016e0044a3983c507ea53dc27f935d141a4a1c0ee8699039e1a9c6b884ed086a1a7a06dc0110e5602dc06d8a0d28e606b4a7b9287096e140c0eb929902064cfc19840db816e1a64353921700221cac05b80db096e45ba06dc0b70e56036c86c817b061a0c3c0eb813d243a0d0c28182ff04e2144a0ebc72b0605036e008872b253e02da008c1cf03ae004406d850517f5036e05b86990d4e485c34c81cf09d6036a0dbc89b0e321fa431b86790bd5036e274872b036e00446c78d3108e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35823a0c38b298e1e743da832d1936131c26283bd299235e21c5c1af07160db490e8d4c878f0dcc6aa438b87160f1c6a646fda41e06ba1e3ccbb1afe336c1e3871311350f1e0d786cb24aa033c6ad438b993606bc1c5933d1a990e2e6ad81af1a9a42c41d68d7f24aa1e043bf86d30f6e1e2c1e3838b1b0e35841e28d790c4634fc13f874102f61bf23a0c04b035e131c2648431127a04646b68d1701a2530237ec4c7098a12b2311c4c7098a063433f84ae8c3b173406e922c89570dd428f833488831e2ca65440b80b2015c43f41af8956188c64d8d8d035e35342058d6d29aa1e6c3be83d300920cfc1b68d7f24aa1fb2205c4ab0c46326c0d78d4d07a6012426584c7099213141c3877b067e141c2208c5118be315c20587b0888306bc6a684ab0c46326c1e980491afe0cfc6c684cb09921104626845503be53b46b94441a02e0f4c024833f1e0e11020d7c4ab1b1a18746c385230c46326c2638cdb007e1bf46b681af066e1dbc7fb84df1ac20f343c441af8dfa35b40d783b11ac2494c28783ad25711bf601f84c729aa42f498983ad14c2358437e8cba835f05ec0d581af197634fc33d87c91a2e177c07793312ada31141d88d608957363430e8d871af21d046a683bb09561fde3db87750f6723bc66d47419af218746c38d8d0c46326c02487b3067e35fc3a088e31ae51d063a087ed86f6356a3d9c3ad07921ecc6b046238c3a36346c387ed1af2188c66d47bb86f22332311c7bb0c451fb66c6861d1b0e336c3f68d4d0072148c1df833729b61de23f6c7ed1ada0e1c3c7c78f1ac11fb6a6a87a30e3a42cc66d47c3878a238a3c7c4cb0932336a3c4c48118791e1e26584c91b311d7e31b925a8e83132426283730c6a2acc92a4623878212aa289c6230a250f1e1d683c70716358235dc3711afd1a5e3ba818929e51a0e1d9838b0f124c22340c52915750ef664d8d79077a3532311d03324a918761228c9b048634fc6c682450c46187408d90fb19b6539c38d87770e261e642958243047e353498494d5098e34146b68d610bb61204ab68bd7058a345a31fc52b10cd1876121823f023609146c690fb1936341466d8d3f1af23534039852b0c39188e1d6823f0486326c6828cdb1a7e00dca7387130e363fdc371838b22f235841e58d788c3b0ef40c68cd48b430dc492a45418072144e2928ca689bf0ec4a65408981122eb224cd2bf29b61e3a231c0371f3511062088de7096636921fecc991d4d0fee25a8cc087f3112421d8a52861b1a5c52242d19ea60c9a10cc2191f69088623386508257343c18940e996762cb41758b70802b0c341fc80151652238c0a7830d08ca07ec0bd801b027a0884020888307f6091407492b5075201840188e6b01a22e8ca408a5c81d30884186923b16520054232845911c608840fd814f00820fec122888301d21044287826d07522d1a074cb29002a238c2328463061a03a411083fb048a024c0bd82d116de2d444bc8b35025638c486d42d1827a4c8c67a8b6f0c6e0b4470980d91f410fee5948015029e07ec110846300820c3407488e316ae0bfc140806113b20fea110cb2904422d5c0fd8b29002a053c47183fd04420c342328313179a090c2fd942f250a54fa1fed53d0e824d0a1fdd5991aba3062110c30d03f6018403282ff04410fe6259951704824ee21bbc23b047a4c7c0d843678c6e422a19dc69d2ad60fd2074c01508c611642328b2903f6053c02d924f22ca142467c81e307da03a2186c155002b01a400a42d19c3a3ed473c85272901070e0fa9482802b0b440fd81c3002a076c19d81590216319441c8b4a802b0b4400a8357061a06bc0208512861b0b4400a835703f605640e98aed03860d9c8b282ff061a240c5a5436783f60b4400a835702b204b40e981c3061a2ca4ac791c32c021a5460a83f715da493c94782ff226e50bc5ab412b96a216245a940158036005400f812b034632a21abc01b0212052c395433b83f6006c0ed805701823282189c01b00ca0184395430d965245ba168c1fb09cd004e0098364838712cc00d81fb025e23c408581030212222402b894706ce4224285861d278901e603c82d113ce070c57a8ae105622bac5878b0b0d8225c43558af105d61efc32e87650ed21d8c37d86ef0ffa0c342f186830d0a162457e831316121b145698f0f160a10e409180c9176243d40c48a72862701e416889e703862bd457082b115d62c3c58586ab15e2197436089710f7e1d8c3fe82eb061a178c341858915fa1a1424a87690f8e186c9a881ef112a129c26f91d514e610e458388a1210a4634780430d80f2070c16889e715ea0ac4575861b0c9a1944362843928622c220e1c30d15e905260f787c30f8a1bec7ec814903861d62186c97105a2279c0f78079061a0c4c3b287690ec61bec377875f0ffa0cec362835715f23ef45828457206a032457f83f915fa02645398e2306ee2c3a1fcc07908ae15048c38a73111a2c3c58383fb28510d5e4b8833b06ae3c1c57f830d05a2279c0f7831307f21da21abc079067625c416889e703de0c3418987630ffa1da45828f6105a2279c091844114e601e4230875f0e0e189c449889712e20d5c50c8095012e2bf458794f10d6e12c458395d72852196c346886901ea0ff480891090bd9110603c84610d8a21347118b0f15fa0dde58389351615) (ReplayFast.packedGroup 6 0x550a4abc53d0a7646243cb840a929718dc9ca49418a7214ec27949358c6e1a0244cc03f113124761ba92a922ea12aa395c1bd233a1caa47bc1cb03b63f2464b48ef92ae26541588984919b262c4ce82b112bd232643981ed154922dea358f18916722dc73288b315b2201c5a048b39cca0ac44598ad4916f39944ef88b3ab1a201e83894988c0b0a1c5b745e58c0a19642f286b107fe201a0d0c4f92b71065e0cb81a103c522ae45988ab150e1a9c8ee92f327cd22aea1888ab150207a44bf48b392ee2d0456c92f3167d22aea188ae315d22dda35ec6bd0d6e31ea44bc9d5158e2ab204ac035248a03dc04a933a912b3ddc4014893a4c619f4850489180822762446c1891569122e2459339111d177613785dd04e522261bc916e8fdb00ec93547d58fda1f52291c52b0a463a22442c5230bd617b433c85c51f3d21be7a186791e7d21a64ff858914050d760fb835c90cf117c6f3483f9b5a383c1df8e1e90770f748288ab4907350bc6e38ec31e3e3c1403991149043149c80047f7803613fc28488c887b30f6455a47ed940a0adc5be47d597ca2f123e8cfb10cf63eca3e4d0b728f22b3a3dbc9eb13c2278a1a3c12303de0d1a3dac3f5018620fa3d9c1c912811ec620a8139037503b60768a488f5351fc8d147a3823609223cec6350076200c89e871909ee1fa4924479b891e554448e478f8baa09f4ab2478982aa015c02c8b86805f00bc47c428585f2099c142458b8a4e200c33c858a803f005c00f8a1d00d51e1e0ed833a8f0b403ca5c434b91e60d2c9344781877639da3bfcf431caa373c6a38f368e8300ec3a0446988de42b4234474190061c6c37b87130f323294a8d84a120251c361d78e8a8e174dcc4d046fd990e22e22fecbbd0bf91b6603489d68da7175413d85fc8d77293478d469788725642347d3a12902384a0eed193166d001600281dc892700142494683800a2a7a311c0051155187600295148b43001447b458d800a20ea289c005209913ce002915289df001491c44e1800a3fea26fc0050b19100e00284028997001443744c9800a4f22263c00523f113160029154895b00148c04483800a1c2a228c0050e19071e00281c6889f001436c4441800a1a3a209c0051041102e00287d487ff00143e843c7959a47421c5c37f28e50dbe02c91a2869310e43288a5e835f309484e8c2a81031934685861b276209ca002c0811ae60e2c0208d7f000a06bc6ad8cdb06fa016ca6b8cbb11361c4c3cc94c71ada49442118e0922ca03b40d983ed149201aa040c0811afe0dbc0408349007a132426283750f5212aa1b7c1411a550d260028d5b1a9a0dec1a44081997602041b78d4d267a06ba1b7c0051ab502060408d7e8697102c8d1408199b60dd426484c523921dd43d5844f0c7a34aa024c07f010231ca002c049000a0e2c0d78d4d1ada0d2c280852f1b0e35fc66d83710b421dfc365878b0ede137c9a78d610776494c6bc434b8092353435d834b0d961f5c0d780051ada01246a68d7f0a7a3754313924286971e1c678404980920d260d7853326320e2a024c38b009206bc299836d1afe49549238fe71f821dfc6c383ad08823582002c3491ae61bf40028d4c869300146a683490f3a1e2c0d7838b202a35e429984cb248e3f046c393111ac10d2600281af0996131c26494c70c3a10041ff800b01a213dc1a887810f560d241b68cbb141a0f1a1a4c4c9098a114409e838b035e32ec023811704fa345a002c4cb098e1324241836f069210041ff800508250d2626584c90f361b4c3be877506920d2c2778cca8907132c26384c90906531c30e840107fe002c06884f706a21e1438e8d73197606bc99f827d19fa3332241c79b0efa16846bf4413801613ccae6834a880f0ac48ed43bda28a24f21c5c38b035e120c65d8407077a345c071827d082635fa203c4071b0e326c1c583bf24f2336a209c375267e35ca1decc9b080e361c1de81af0826034406e8d6d2ac61e3a209cc9b080e361c1de81af090632ec1c5852519b640bc389878f0f32104c63e8d6c8827131c26494c0880f104c2038d6c88270ef43c48d7e880f120c0d78cbb2642345c1c584c7099203742e684070f461c7467e8cda877b120c65d838b065a06bc26384c9077a104c6c384ad1a7e09fc2708cdb1ada23bc3b7879907fe16fc63f44ad9af20e2c19683bd1936131c262818d0fee12b2270c5d304fe31fa209c38b065a15fc1f18d79077a120c65d8c9b035e131c26288250eea1edc256862302f634fc13f84131ada174c6fc8c3f022a17ec22c94f088270e2c64d88250ede1e640d784c70992100465a80d11a2e2f7c20982c30e4e3412241cc9b071600e426384c50f62361c1df84831af21a5c95b448387161ec46c38525035e1d046b685d31936132c2638d7f0a26356c2418d7306ea1a0c6b095632512120462783531845120e3d88d871afe144c6ad81af0e8235b464d838b077e14942e9832d09921314704842301da4a242418d6107ba22dc623836d09c2138c53a451399360e2c01c83710a251ec66bf87411ada0e2c1968c9b098e131428f8789077a35e40c48b8d14d11e261c5851f035e14bc64d92430f12358445b836d06ea0dc46b98d5b0c92016c211848317351e261e5856f268a009cab1474199360e2c0d794c70da61dd44128d870a5e1d043d983b32ae6)) (q (ReplayFast.packedGroup 6 0xee4410434788860d1a30bc6170ca500a600b80288d7b23444c245d78d821af2215c5d7085529d6173907494e70ee46a3426ba8fe09aa198c65106610e7e173839e827704ec2664a6180362f4252ec36d252d0b760de82dc949b1b14a7d414d808e053212fc25f055129165da947e945b1b040fa938e943b144422f836494373da473b8f9f0202386a502cb3512f2435c5a74a0191ba231c3f5809322c527fe35a8a00893b127456245e1956a178462249fba14a29224f7c04b192d20be0dc882e93d3534c78e89ef06da27a4a108049116d27be4f48245146658424f4c9ef13f6238c786853d13d242c4a0b846c93d3238c4f449fb91c60dec802834b1e32381c3ce8f2093df0104a7149e980823f9c328923b0661247628f891c93c727bc75348cf8e7e3b8a459cb41183a27fa43dc225109d21b656c940516dd20e64c787b7121a28544e582a1085917862508c3c8b572c4c828454b83d607d44b24515a7ee0452233c829247a0eda1d4cbb914360ac45bf436f90f631fa195c6c51a3107764368f168347068c01f80371bad068eab78e6282674ce4a3f8c8e822f287488540df82960dba061c0c302660df4233846106fe006c9728033022e038407281a307e2037c08381dd154e41dc2618511182e1e8c13f8d0b091e28b20eec11b0185037e061811b03ba4b94061813308ce0dfc1be80330036045c0d180e301ca037c29a83f100360e4c6a785e113c5037e061813306fe0df4233803325ca006c08b81a307ee02cc06f80e30d9a11841b6825d23764654ac6893f1cc9077697280c30266119c08a837d06fe00cc00d811703460fdc0e683f101be038c366802708c210e432487232a5221ec63f832b0cd212141c88579299e20a4173817b06da077441c432b86fe10e41b683a9075a52fc459919483474b94019801b08ce045c072802108c21a742d585ad1266046c051811503460fbc9e5905107ba32dc96489e883471a7406f80e501c2009c1f981a3091e42e208bc9eb022d071625e83da811b251c018808d07e904ce32880c300d2018c00d92e5006604cc0e281152b1e244c842803314c6233c08d832b05c2453a195c033242242bc5e9826913d1071609980c30036568405181c50c2a0d542a541338186018c00d92e500660e849378acd01c254a4780827f0b561454034806306da421417087a3023615d400e837b2bd6414447a865f1522518a061d2e5006627ec50280c302660184941413380d61ab41ab80e10231030e4fd865113f6030c01981cd03aa33dc972801b018206fc0358947159a25540998a19148a281490e8903210a55a41729529035e47cc195914f0a5e48f4ab983ad2b51291600d803307e21a749e584bd145b22a44f44a1981860fb40d98368940b006c50280c101862f42502c01b038a3b3c1fa805b003e2f424fdd2e502aa00cc00d806b1cd2016c94189eb944257e24f4ce77006e37b24f3c5d31db1278e288851693c336bc01d92a6930b36ac6d980351bf5257629e82569223297c7998cfa83c74794046c08d03c520be1928ab48f63186c488477f947211c478c471f831a2ad22f2c5e50f9503fe06b80fe8bfb11d4926456d889205249c1443fa8f21dea217c1cd2961106629391c4836f029c08d81b68813050499443a382ce17ea1a4d34d08d9029e0db837b06fe01140318069014e3f9c3bd86511a3614042818b6f0582346c328806906da06f4141944b01c60d24204959322ce470ca99869527ae57e4a9683a319ca3d0a204c2830ca201a403181bd159e4bbc12491992ab23d4a1a4cd071e9611b472b40a7814e0ce480e853706da346c7a0846d1ca90ce67bc8510814f0d2405383391cb63bf47a88ea11e6a3b84293828f0ad90ce679e836d0672397471f8e291ca638e428d92a9051e1c7a19ccf3d06da0ce474c8e930a7a106219ccf3d06da14fc4c2846c814f0ce41b6802d159a50cc3288d1b014e102474e8f4b1cae4fbc6e84409814e0ce40de87c9081209249f98237085d0d2619c8e0b0692059c1b686271d363d021a4c2c11c160ce41b685fb0c4e3de49db85fd0efe0d2421f477fa73621ecab245fda9fa17f221fce3f1dfa20bc7494349a32a27ec79e843f13f10b063288d1b258d06de02294871e8601141a4921d067e3d140db83c51caa4874328929f008a0cfc31382c11c160eb47f685030a32521c48a877f1e76115c86441b7858248741458f450f623d3c77d81b71cb11ec633c8b70836f0b04705803b243a01147f685190692189c7a2828b042e06dc48a87131e8e3a7c3d8800b1dbd0d26160921d05164b5c5b742c1808a521c90e82c1069227a40aa8d1b0ca2257408c814b02a206f40308bd113b3021c124495d820a2dba1a4c2c1008a0cfc90e83d3145a055468d8651296a363c79f42c1808a0cfc057921d13c227641b7804500d6015c0d1921d13c6078c0fe82c1067e0eb468d83491e923d346e8895d1cad0b06022806b243a373c1608f4493c748744f0935f02d601147f68501290e453a4f0c155021625fe68d897e93b30114a438f428583015c02c837f087251cc0aa8b87058213e41bf8045290e0eb479f8e551e8619e48754915922a200a4eac93b09ee11b2005c7391fc20a3c6b2800b19b9262e0308a708f5f06f43d78f58930b3bdc31e8f4092ff19445b7497188ea0e3a4afc5932072) (ReplayFast.packedGroup 6 0x3ee4818cf500fa4e8403b860102c2084c3898fe101f62ae41d283eb1ffa0ff41df828f13c50fae1d68243016e0a0a1d2cab927421804109871b0dc6355c0b0807703460db4481922b02f608e47fe8243050209be0aa87a884734e8430082130e361b8c0b080770346355c9158ac703d21c5c3f187190e961c7467a846320ca40b48b88307059e0b3405c85a50d6624b406680b10dce3204147844f07fe048c2e485430c2503ee03e93a10c02084c38d877701f6090c17c827904f6384c9918239027a20647fe807728aa2b5211ccd5700fa05849d080fb04863ff4832860108c609ec99182ff04a6084c38b87e30e361ddc371871300ee0db49af85f903420eb4a9e905110524d3442e83a509022b520d0cd5702c201dc0d193a124562b1c8b880b923b24ebc06640fb80fa4e8430082130e361b8c0b08d5700e601dc0d1836d12063574124808b26be03ec70994d70f1206848bc8ddc83430eb4aab40fb81e6549c14583ad016d022e6ae82130e361bdc0b08903027a055407d8e1280fb01dc481807d027a055470993a1265a1c6c0b086f70116357407dc18701f5022e481807d02aa384c9d0813d00ee1af4996871b0dee022c11c8ab91aae06840b086010486465c7fe8a4908c64eac161826e8473355c0b0860127423dd40bd81871aba090c7fe846305860c02045c1a100ee240c03e81551c264e84996871b0dee058435e806102ae053c09e8d6f011608ec55c85051ab9068603e806100ca240c0ab909710ea243c481807d2742355c0b0860100ca055c00d90ff10ea1a6c16181cf08c60b8c1218ffc80fb33d403e8b6f13ee27b4459940710ee10848fa8139167901f61b6807d274233d430082130e261e7c6ab935f1cd2240c31380b10342090c6ae83eb04722ae47f4843687d7355c16192e120f652341b8cf931efa0dc47ad423984ea09bc54683270c3e4b0c36283fb22d906861b6807700fa4e84313860102c2068c6ab8e6904923ff417384630586068413a8bdf0b7e482499141a199ea4e8431380b10c02084c38c874b15723fa41478e652b1a2c6415d407d847208d4112836d26be36a403b8903047608fc67a93a11cd6267c10987170fc60fac2018fdf10aa3894100847300fa410c31381a12645100e56e897b166e2d74835911b0f790fae4cf930507ba27d47f4873084730db49af8077047249dc2ad857111ea414411d81611ffa4e846ae8cc321d508b69578eb906e23a9a0b0c0771ae902c675c8ea725023ab203bccf515c2384c481836d0092010400d843900ee04f40b093a10c0200ec8f787130e321c5c3cf874b0fc63d741228241047a3ff46ae8d570ac6018401880d10d1e05ec05883ad2a46419c359867105de0bb4a5682b9045a153c30585a50805058603b823d1aae2b8470993a1007604f40b09267048a3ff20b0cae11c264e841b6890323de1c6c37b804900820eb4058817b01f501de67a890306da0124020843507d614346e9836d086a08f46ab82451ffa2b8470993a123de1c4c3cf8e6904820a0491d85d50082240c02483eb0a1a09dc1618ec900ee003401d806b009a158c47c95b502c241ec116801b1926015c55392df0e321d6c7f08d5d19ea10e488785a50b5e187487887ef0f2a1e4c3cb87a70fd616ec9a6927319ba183c88680050cb2270230ec99912b20ac44c345af8b4a33d4570809301921b9c37787330fea208c2dd8cdd052a187431181e90d1d0fae570843506da48ec12082810baa384c9d091ef0e261e7c11e8d57008201ac02c8e6919ea024c00d89031176263c50a82770046032416186e720f61e4c86985af27e6339cafc83eb08dd22ee1b680411206012400d8fd508dd10d61b6804100d6015c02c804d19ea2b84709890300924e8430091ef04821c646ae874b086a22cc4f68b6f280e21dc1468f8b23ea0ae221ac09308721ec4ac68e6501923f643e29499232a1b1421a81a52b6110d601d8b3b00f216948f588bb269a323421a4ae192060db44bbd4d702aa25da347c6010d1d193605b864c95af3fc449945778a5e15da56acf65104a37a20d0c1a327423ff46ae90670cf60682563d3a10c02355c8128d7495774a8c5884ab382ba197428941e383c60f72556cf21282e547c75e497780422e241a542719ea609c224fc45b0ca1127624f849c92eb0b8c96d89fc9203038c8da8103023121be17d95548d0f1a1c96f481f83fa115c67b41b5820607ec0da47ada1ee1eb4877476b85fe1ad608181a7179a0c4a25dcafb235e2fba1f0c86f1e8907e60138b9e82db1754008410ba4ee0f82084cfb91f2e39f44108df28207040c0858b708207042408184390976042ca188b3a82130424056810b01d1040e25d8109015a042c32890850bc6040c0b681f90d6a25d48a68ad68d6b0bac4bb914d15b107e65a082eb166105b60b6865d164e435c4ba416d8d6a1a1459d881f0ed607e418b41038206042c00a81fb02d912ee00a810b16d505b624a826904ba05b48c68c8486af4314648410982aa01a400a810b00c2006c480835701be07ec04381030212251c5568913194621d484b82fd09752ab60598b4b226e3c645568ab32bbe111c8ed89b8956731a44da8a2f23b52ab68a08c0090eb01840348ca3212e187c43a407daabe01f254fc0d11cd204f490d498586ea3c62468c6371cf9145642685149043))) (q (q (ReplayFast.packedGroup 6 0x296a0c3c0670036092c937839526821a8c34a837d26fe0aba06dc3ad0162036c8b081870326011409c846f14ce479a0c9ce6926be006c035890b128e016ca80418781b6058403c85a5016202e40c98139030d064e6028be9125e28a20c3c18714b2316c62a83471851061e15b8a3714a6108452541619372256c15b899a81b702c406d8187134a26e40c99335135e058421089b0832700544b581eb027a461c4d989bb2b8a064c86f41878162036c00a812d03ea03ec0668fd90ece437ca1c825f1021058622c919881b7266c06d80fb817201e206dc99b002a2a8c0f48be9180a01e42d2892c8163036ca9880b100f1036e06d937b1cbe01a451381f700f202e42d280cd125a3f6460287c501b6397c0348a270d8607dc26a9137113e137421c84471b1e03de00d810305fe07ec030929521261b82058d37b01b6005454585a51cbe02e40f48a2b018602c4602892d144d030e05c81e921ba43da058c06901b501f65f682ef156101de4d58c37186628fc5f7949508961da43e39499186900c61b6890300ee039c04583e302d2384c03e93a119ea022c73582130e2e1f8c38d86e30e263f8401880e7075a01dc93281611ffa3a9c7ab8b911a060a3c11681e7047606842318d5680fb022c735813d2742240c0aa8e13003601f4073934104360344a408161030202c411d82130e2e1f8c38d86e30e261e7c1d68ffd1aae118c11c81a1269102c60458e6b027a4e8448181551c26006c03e80e72682086c068948101623572045d3a100fa039c9a080770036240c1218d5d011604f40aa821b1c264cb435e80d10e361bdc07b80b1830e0582045c2431aba08fc67a93a100620a3407383ad00fa01dc1b68e69011627b431380c3016208440b08d57051e1c6c0398ab90dc61774a9388451c25022e1b68e690486357411f80e70b3233d4018828d00fa006c4818439011603cca6b804300ae57e496f86951442198c239898f0f6e1f5487a80b91aae0b1c2fc85a101a5022e14582810baa09dc96f81d512e900c601882670c4e0acc07d8243047e35749d08cf501ce0eb40b086011aae01cc0458a6b142a05ecaaa8a988567153c0b08f851d723daca13803919164e82133c03101ce0eb4481836d02c2090c11f93a10c0235746ab80b1042601cc3898a6b1fc206340c394271c263e0c0b4c78929ad03ee07380310b32006c03e826700ee0db45908b41292e090c11f81d301be35740d389751bc500c6481836d0062409c03b80e70d7a4e8473582130e361ddc3898fe1075a05a47fe403181ce4e84735807d2682006c481836d006201dc07383e3274233d473582130e321d2c24a807d07ba0e441c180fb0036240c1b682b305a21edc50a85a5017224fc21684b70bf2272c49682bb175e1eb45db42d180ee039c9d08e6b04261c643f4807d07ba0e4c00d862706110ace09c82b281f7039c07d807d2682006c481836d274239ac018807701ce03ec67a93a105a225cc73582130e321fa403e83dd0726006c4a9898f13060c265108aa70a22145c05185bf0bda4c8a168c36d1206039c03e9341003604e44be824b04360ace23784db1442527207dc0e7075a01dc11f8ac681cf039c1218d5d047e03ec9d0836d120601f41f281610c02355c81780730e2629ac7fb817b24e22a441b892e1011254ea137c0151481039e9d080fb1cd6084c073871b0eee01dc0d18ffd0e263f840b4c81713c5039e07d826f01ce05a45f9426f86da240c03e83e502c24e8467a8e6b04261c4c7fb8ffd257e0dc404480fb00ee006c563899712f608ec2ba930f0562099410d8a4082d303ec03b80e7166e05a40f481ef156a1dac520416981f6039c57980b90b4a4e8467a8ffd02c239ac10987130f3e24b406680b10dce0a5c3998c4917ee41ac263922681cf0c241b6890300fa0f940b093a119ea39ac10987131fee3ff495f8371011201dc0d1871b0dee03ec00d82b3056207d40588a41051e0a540ab815504362ae470980d101ce03dc059817d01fb03347ec845081f701dc481836d01f6414441480892ad60db407e93a1120639ac10987131fc21b2c03b953d07fa14fc03e83e502c23ff41df8f5713c601541a8828d083611bc9d0890304261c5436787190fd201f400d84390c4e15442c485eb06364c8c510872281fb4e841b689031cd601dc8288089003600c60aa806500c2384c54f803081f74e84481807d00ee006c13380fb027a055403280611c261af499695fd0e36292437b894701a203f207dc01b00fa099c1b6890301f605a409c846f0d8a186c3264169803601f413380fb048601dc1b6935f120633d4734826f2a76459c11f92e11aba0e940b492c305a10e96b0c816084df099c6e583f307e23fc402181db0d462b5c145912484cf1404287856f287d03ee1b68903255607cc2bf890319ea10e407d859d15ae154a07dc36d02c239a41218d5d0afe01f403b801b07ee57e40ea81cd008606c4709818715063fc4145407da74201dc481836d01f608ec11f8d5d133e39ac109871b0dc6068c0b0807d0b2a0dc4925817b030e09bc709407d86da01dc07d823f02c201f40d193a11cd6084c38c875b0e361b8c4cf823b1aba240c67a801b11ea3f7c1ee808924ee4c146d4901b10aa0b0c13282672aaa192c52493a91c2611cc0c395270c4e028c1788009001a02c429b8c8d0d1d) (ReplayFast.packedGroup 6 0x1e5c3b286fb1232246c00d812114aa427c8858ba7009a0954368878b249a434c4258c50824303cc09e947f01f60c0c48340fb827a07d45d38caf0242050a063c0ab18021b044da807901722dac3558ba7080e29540568abf018631aa055cc03053a26dc60181f518de1adc0558a57002a319c0b2849509ba1f147ec80fb019902ae60189b70156309c0638c67089208e2085c46b1e31031e5b68c030156309c4db8c6f0d6e031c0858c590886048c092886f17b60bac1598314824b02ac6138443180626dc63786b722b62ea2085c81f018f300c0558c27136e3ca463640ab815601a452b40ab96da031c0558c6c818f042c0928c67024e046c6018c6f088a31647838c53018e300c35b89b703de0c62063c2ff136e1da43b086ef0e66031c03c4127980604946338c6f024e1b1463682b7044e2a5462c412780f2049463390f5023602fc6018c6f0d6e07f44db81ef01720bfc08581c30632024c3b4876122ce1e8c3cb873318c24b3c1129147049e314c2ce83f109da22248284125980626dc09b8c530176135409e8127108e1e346368125272504de09b8b6d017e300c08583e918dd04de601813d053631bc09b8f3918c104de26a84b521ca04dc5ed93932a9d0a6e601813d136e0adc6e982b318d9089e60182b70d6e26dc10ec1f5118a1d9437d936a82cb300c00a8c6702ca02fc63783e902162db20b2c10311422db20b1c0bd038d04de1a9839122fd04966018b6d0216127c5698c67026e31bc09283e9017d049622d801b1e7231840338124826f116cad08b6c824b12d48db88d911da42148c640ab936e01e405c830b1242189c6018c6f03ea0b1c09b86b717b60c6417580ab0ed21d845d486ef0e9a058c17f8ac10e9e0574898913304aa071c1138097024a0a6c99d8e2682c73bf471f95430a421c5436785510a7614e42634137858e31bc31380790d560be45d4813715820bbc77e8e3f2a86148438a86cf1d2608742a8413785f20b1c4db81f5003631bc35b83190ec21ccc3b486ef0eca1bec03c80ad02d6295c3338163184e046c7ed80c718a604dc62c939321f104de22d88bd06a639fca858fc3026e06fc4a2416386da3ef41528ad318b102ae32e82eb03ea1adc18c87610c3612b49a8815d02ca058c5608c6105fe02ac8b38e3f1b8a319c4728a6a858f042c14ecac118de26dc0618078818f02e414e82250492024c06342b3aabe03ec093cdd314ae0adc6368b6d0c36042c3558ac117b605741748c6f03ea19743df84ad0ec1042e60182ff136e01e40858dd3002a06846338439024d042e17f89b700f202e41598bdb03ea0b2c52b82b718de31b435b82c70f7e197430d87690ec24d443e384ad01560594630916718ce4e0c4728c27017e046c3d184b5014e042a165c0150db20682159c2ff05650b1e17382ef05d62b045ed82b38566040c056909926f50aceaaa8dd2854b319c47f8c26851339e47db8fa10e823eba116c10309e1082e3c18103086105fe102820b1c75051e29f8256828b016c5cd407b8d8222c43b393cf024607d418280b908a20b1c03d86eb0f7901ee36086fb0f7a3f6437787670fea4f3c18281f50172048c0a3844f00f61ccc12886c123f6237446085871d9214fc39687290eb61b3c17a855502fe110c0a241478d821b9c3b087eb22664f3c8fd88dd0132469491340bf845a306405f8069148102fe03c8bf1017e04f40a38b9d0272197c5ab86ab2b3241fa0a3c0bf187e0ac482280bf187e0a7c4d640bf83e20c141168c1918821b040a3843905122e74158812106321d943b487610e8a1ccc05f86c5117a42144d68c3b054a463c12980790b4a02e483582b3038d02fe3998797024208b460c8c41027a310ca9684450c160a8c5a18f071872168c1ff8657017e4e8c8c489ac817f094c05f92f924420ace112858d02b60b945e74289828e10e409e8f0f027254b20a3c22d183207c41448c43056e3c6495d84550eca1d8461d86fb0e9a048c40781470bc603cc1598b9d16ae4acc84c8287156a2f3c12991d918890ace3a282a31ffe2d5a144c22d183211847878f1905622e7212fc5a500f108b603c822d06da097c8238015156a2fc414489ac84bf08b49fb8a4117e226b412f8ab500f20a260618c4484bf26b46208bf10d8231145ab825f22b62e744378bcf0f7e099e3b486ef0f7a01e212fd5e3045b26b461f822d17e20db47688239824e01e2116cc41187e26b41168c430a9e111c9798078845b2fc46228c3f222208b455a84390876040c0fd89cd187508b66228bf120fe566417780ad156908463c594bc810f055c043821a83cf272c44b8f188343040c0fd90930f5d037619185cd01ba4af20c3c139030e43fc157846b08de072c43541878d26186c23441619f7237cc73e8a8f1f2d02ae05580a5120d036e2f18288800b036c03480db06da0eb4058916102c2061c09c824b24de06846028a2917f22ffc30485a3017607bc35c88e711d601b481a86eb0dce1bbc3d387930fea107c1f394a50b76158428d81e7000a01e20f3c3e70b9611e438741a182720c1436088870342249c4928a5918b6315409180bb0b4642fc86090350a7a1b9c7ec86ef0f26113c3b387f507ce437ca52856105ce146c8be95550c1a2f74165844083431b0418282b71496294c2d190350c123f6437784410ece1fd486f94a50ce2)) (q (ReplayFast.packedGroup 6 0x3dbc73181631ece053408f93f51ed253e47b241638c7250ec15f8f65027a4fd208fc1ab008e0534a2540f59e0a398c06382c32636383c01d8f6b0baa01446eb889b0e361c6438b86f70e961f8c05e811f02f60bb41749171075a51547b28c891ece03d415c828d24d903d67078e6311361c5436787131fc204f407a9268823f031c161931b1c1e398c293864328aa3d9207acea706da0df42f382b513c5031e0288dd71dc60b1405ec2411e4d026e153819080a30b0c73180c71ede42cc38d86e3023e014498d827f00e600dc049857f044a480c13f83ad105252ac0d688a327ee12fa028c11f1cc6158c03980c71ede3c1485987130f3e08bc38d86e30dee00dc04982c30afe383c07a80512456026c1d69051017202f47718bdf04f648bc818802702620c047b2956b033a32249d58f670bf60fbc39140bd9a920b347ba813f03de03f2028c11f018e3dbc73180731e0a42cc70782e70ac61c4c3cf822f0e2e1f8c38c874b0e7200dc161817b02fa0604180827b1dc6035c16781631dc6398c12d84fb0b924cec05e8ee31e0a398c37e8f650ac6149c6a48ea7049a014426f82a908560aaa0b1c28f1d4d047e049887a81eb398c01b80931ed220a480f40c7818e3b8c07a8e0f1cc600dc04982c30ac6149c2bf8d491e0a085483287130e321c5c7fb87e90fc620b47b481631e4e0b2433d94bb0b4a06449fd811f1ec9064631686330c6e13820b1c0e304f206b413a919b0bb243fc08a40c79cc600dc29382150e261ce478280c71eca214475340c79cc61b2479380f51c1e00dc29382150e2e1f8c4168f69035a058c38d86e3059a024c2bf8f05018e06440f482a525a9031e01b8527042a1c5c3f1882d0e361b8c38990650b8e1b2404985630afe1c0438287070e661fc440e80c7053a163c152c3ad1826414214ec5a5284a3fac93e800b1045031e29382150e321fa482985e90c6e031a0b1ce63006e149c10a87170fc620b47b4871b0dc6024c2bf922b10760eb4609411faada4fcc7ad90510bf903d673185270ac600dc0399065054a05f40c0811f044a0a7479388030e2e1f8c4168f6901ea058c2f18ac282c7398c40187190fd2024c293857f02c643ac2f490510b8e55b4771416382f6398c40187190e9603cc2f182c306023ffc1618ee30e9e48fc14682bd1e0903d67319065044a01cc14e82a5030205f440187190fd21c6c01b82051a9203d409f82c7241223a42f584fb23ae1b540b18752858f398c2938563006e419440187190fd2178c6a482c720a617bc2d286b90b8617047e684e0858f398c832813f054a03d40c0817d10061c6c37187130e7200dc6a486730cda0b1c05c80bd25aa54742c48858827f04fc78242c78906071c3a2875323b23594265824d1685047e73188030e321fa438987990e3a1c6c1028d492b6a3d942e2881901b2546c36b87110daa50ec32d86b10c0e169c08f80bd0a250ace56186d6854b398c16188030e2e1f8c4168f69044a0a7479380370e361bdc8098f650dc648ac1d680930afe414424082a520623b8c06b9008854b0bfc260429d812615fc173824885370f347b4425f87ea4d7212ac4e5085e139a11cd2751fd908a61df917a844f11d41c441c3851238720e0cc9d01322a2454e418fa2ae1054141416585c6229a0a1c869148104de2d2892a824f490c2fb85cf086504965198085285d048e17f82488243169405c835c81f70474ac440db9e26371c78f8a731c85032685592cc818f169435c85ba812f031c5ec8c01136a07d463587bf0ed21bbc0648b6b180226d40638bd918d61efc3b0874d0cba457404b81f50156475c12980db05fe048ca2b8589015e02fa06dc0c717b231ac8ae8c01136a1efc3b0874d23ae094c0908b6b0eca1bec04b80ab01b603cc09282ff14aa3f2436680fa824b2f6432e87bf0ec21d3416982250ec61ff43608495035a213c8f840db980226d43df87610e9a475c12987630ffa19740559595092a036c8414121980226d40638bd918d61efc3b0874d0ed21bbc8ae809701561b040fa81fb02060484ad18ba718ae184412f84c68243427c12991d701930704066409796d6300405580c717b226d455f955b0ed21bbc0648097157e031c5ec8c01015626d4aad87610e9a31ac8ec82530cba2a5c0fa812128ae048e2f182828243024c04b8abf018e2f6460080ab2ab61d843a68c6b10f644c204bcabf018e2f6460080ab136a556c3b0874d18d6476412987690e0e19743b187fd152e07d404b8495045224da04bcc01136a031c54b8bd9157e02acaad87610e9a31ac89882430ed21c1c41e80bf23b219743b187fd0f2e1bbc0fa8097024604842f1868d28ae317c2c28581024a0e44064809307bd049605586c1060a26d448c891b0249048e13f8d0a812f025c05589b51802031c5ec8a97157e556c3b0874d18d644c4112824323b2094c3b48707107a02fc32e87630ffa1e5c36081f5060a246448d801b0242178c346945718be16142c08123024b31442d195530176433c1ff80730b921c3a091c5f30bea0e44484849121aa15f439181d30c423602090d55b2b861d8204bcc01136a031c5ec8abf0156556c63582430ed21c1c0fa80f3126e22a42508abf136a300405580c717b2556c3b4870702ba2a5c0fa80f3031e025c3b0874d18d644c40398093107a02fc8c691d904a6) (q (ReplayFast.packedGroup 6 0x9a475b400f8006003c0388095241e3af204ac071012a53dc50694731fca14647908fb71cfa0eb47dc82e7009603cc11d82411daa37cc2b19025006e42cc87592ad0e261c6c2d98fe10f321b8c915817b03d2218c7068ef3051e32d4a138fa50f763e2204dcfa10e763bba04ac37f00e3012c75a8f191f5a14cc506827f041600b47ce8eeb0e760dec7c0400f8006012c00782791201003e1208003001e390c73c8e2b1c7618dc28e80478016011a007c00f000200dc6e38dbd1b8637bc14780070e423372007c52b042a1c5436780711dde3a4476d8dc30e7a18dc1b694f728e63f9428183ad1de21d7c33c8eed078a3b9c53984b12112003a038c52b042a1c4c038837f0b8e14ac10a87170fc651cc7f280951d2a371c78e8f1f0a7e37dc78983c51e3620b411d8ec2812b3f94a39852b042a1c4c39c8fe1010a3ae41478851284e3e843dd8f84810b0eb42e3852b042a1c6c37187130c6e002cadc8ced1b7a3aec33c86730cda106475b85b1078a3ac46fb849912ae2b2a038cfa91d6a002c78c400f8a563afc10a400380e2003c1d680031d8e08f401790511052359c7b29277058608ec9878f6d1cc6375c85987190eb61fa4793808505ea05ec07e86011ede2b0c9fd408580e2000c763823b001e0eb411e802f20a24c3c4148f271eda083433d8f6f0baa09f402182d880e3003c1d680031d8e08f401790511052359c7b29277058608ec7b68e631bae42cc38a86cf0e321d6c79386011ed6383c681927b08fa0bc42c48f05056e154429f8ea6801f00bc7b68e6300063b1c11e8dd721661c643ad871b0dc608ec7938d49010a0f7493b82c30136383c6819527013e0bc4004800d001e01bc03881f5018e025204dc0031d8e08ec793802f1eda026c33d8f6f047a02141ee927705860f8c04781a30c02398c63e8f650e7e3b8c7e5827d0bf6186c9a88043078d026e0018ec7047a00bc04283dd24ee3db47318dd721661c5c3f1859121d613e42af83e3058602f411d80a11a06383c07a817b01363dbc07ec043127903d60178f6d1ed616c41618e6300063b1c11e8dd721661c643ad87130e72068c11d8f270c023b8ca06873f04b20bcc7b2868323fe17c47b740bd9cc6000c763823d1bae3dac97e80031d8e08f411d8d031c1e05ec0d186011cc6010c04d8f6f18fa24f44678f64813700bc7b68e6300063b1c11e8dd71ed61d7c78240859cc6000c763823d1bae08ec7b5820d01363d6c0479277259e4c3c0bb808525fa05ec6818e0f01c6192a042c0031d8e08f411d809b1eb649dc16180850142340c707930f1e0a038c0018ec70af608f46eb802f1eda3dac1068e6300861d7c1d383bd1edd02860178f6d1cc6000c763823d1bae42cc38c875b04760bd4793408580063b1c11d809b1eb64c3c2bd802f1eda398c11e8dd721661c6c37181a31e4e352433d867f1ede3da46b395b5017a2ad40508009001a01bc03880851c1e0ddc04a81e5018f04fc07e4085805e3db473180031d8e08f46eb90b30e263f847b58fcb051a021205ec0031d8e08ec793802f1eda19ec7b7823d02f6340c707827d14f9026e0178f6d1cc6000c763823d1bae42cc3898ff70ac228d403a8821071e40ec7b4402f800608fc763400380063db401782431e4d011e3fc9200805f000c7b6802f048a375a017ce63005e3dbc29580031e0a352401b807329ce1c4c38d87190e2a1e7c37187e90e961b3c0238c2d20f608ac27a84f90aca159c7b58ac30bd21544359867d09e616e43fa87eb0f221ccc1e180a124fa0bbc41182970575011e731802f1ede000c7b68f05058a3b8c0238ac30586539c38c874b0fd21c6c371803705ce2a640bd922b075a4b0c138828d05760bac2f54047858a3b8c16482c31cc600bc7b794e70e321d2c3f487130f3e01cc29580031eda3c141738d49008e4b0c138828d15860aec04d85a50b3e08ba04dc19106220bac27985c10bd1011e0018f6d0592398c0178f6f29ce1c643f4871b0dc61c4c3cf8073006e3c146a483ad014245e41768f6907963d6c40985a5032217aa017c0031eda398c0238dd7005e3dacaa187130f3e30b42ad85691eb6068c38d86e30a5e166cab983ad22f23da2017c0471bae01cc0d18e631ed6550c38c874b0e361b8c37b82c3058a3b8c98d8e0f2a4e0eb470780031eda3c147b5852f044a02dc7b3863d120a322415f8f65051a00ba023c003048a3db2001ce630ac6011c04d80c71e4e02f47b5954308fe1c4c3cf823120f6000c0368f5b0cc23da433f8cab05ea0eb40bd9420817b011c73185270179031e0238e630a4e090405ecdd703463e6a04dce631c1e00ec02385630a4e3c1410a87130f3e489c118907b1bae00240068f5b1ed602f4707809b02f6062c14d94d28137398c707803b042a1c643ad87131fc2520417882b1010b33747534051a75206ea023ce630a4e0b0c0288dd7018e03d402380851eca48ec81840859cc63dbc70788030e321fa4159404781ea3dbc7318f05018e0b0c2b18527040a35240718047233648fc13b82792b6a16fc79382c90cf622e457387130e2e1f8c04d94ba808f031c0288dd7008e03d41618563010a32cc13680a51fc502167b78e6311721c5c3f187190e961fa41468047041e149c2bf82791e4e19ec83383ad023e06ac7b4870d29f202147b28fd5031d047e79380471e0a) (ReplayFast.packedGroup 6 0x370a03ad20d0a06146447183c5075a4a7c196921f01364b9422f8b39027a189c0428e791bfa39ec7378e7d1ce214f4918831f00ea15847398415082205fc51e847504221f3a042d20d0a0614640ab929f065a487c04d92e508be04f431380851c3e3ee49188fa31bce4eac5774085865a026c94f92e5243e483428c88e3078a119422f813d0c4e29cc06d8e151f263e5c9188f8d082a0214773411f865a026a08cc139082a46846f341099b6a39ec1e08e7681eb4f4c73a40c7865a00c49ac92791cf2390c737863712b902f6001942f1e1102ee17380e9214e50e2053d3e10b6d028636b87a10809023e51b8b9717d1020e14293a8806f026c001837f006e026c00380030236020c0db867f1f4e2524047863d1f5d023e33f89430a4e084c38a86cf06f63ebc6258f8281073d0c03890b10a66012c4a48083011e47fc8ab85d3014201a49fa40a1837a431c8db8fc92121023e85885331f623eac7a181bd009602842fb948f014e040c86383df04923f14842808f0af61a1c09983aa814f22a48f08810814309f40de804b0be6174405380a1284602c2053c5f3216214cc0258103218e544447b87c907be09247e286ff2605028645480690265020e2998fb10bf617fca478b6b04d2129ca888a7e806f026c0038003017602849868fab017a012c73d80371f2a0d141c385331f463ee42e28635001d00de9868e7b1f563d0c05e80371da6020c07a8df081071484986902f018e1c4c7dc879f0f1e4c747784037817a4c3473d85211f563d0c0418df1006e031c7dc90b10f1e0eb4778900105da1cfc7d180a70211031e290902f0e2a1b3c01b8d8306da19d43378635227a25042ab408387a6020c81b40a18006001c04d80bb0141029e85881bd0096082c8ff80e522ae174c21484b502260d6c84882372215028605e930d06da0284053837b0cf63e2429e80c701eb0f4c5fa40c79cfa37cc01b94172279028605e851b261a0db40258533216240543c78345075a0dec063831f0a7a029c0bf810901423e346f08ee71ce2173481787130e2a1f2c3678581254902860bf80f51b86028471d4109a16214cc02580e522ae174c921933127ea186422e40f58ac214f418f851b01ea36d46f491cd117103d62b0853d063e146c0508e751ce610742e692ff0f961f3417686dd0efa358c92540a18a7a00dc05040c7a1620eb40258533068a1e3c80a8f311efa377c7728e6f006e400453982ed09621cfc8ff8f7e817b4c347da930d017a029c33d8fb6817b42c41d6804b0a660d143c790151e823e4c6f78eef1cf2149c01b900114e60bb4258873f23fe3e8205dc00306fe026a050d3951bee189c2df85f68137001c001804b141a027ca4381b7013605a4038409b8006001c04f8169036e28340259473075a53dc28c948701420f7c05d809b1f723ec473d94e7031a1c64535875b00e60bd40a98ed28137027c0508a0d036e51cc1d694f70a3206f404d8e7d1cee39e4af880bd05860bd43ad875d0fca20042c984f9258217a205ec04b290e02848a8947281372834a39804b290e53dc28c80bb07be0eb485990eb0e32158c3ad809b1f663b540c6815305e9026e85987190eb61fa438d87b90e261b2ca3983ad2a3243ac2af855d0ac613e427a94f70a06283457380bd01361d7c2a784bb135502f61d6843900961eec6fc9089083611d4244918d1972013405e8faf1f06153c1a740bd831a0bd417b84af060e06443c640bb875a37cc6da8df111721c5c3f1859309f2348c57340a18142027c02594871f6251cc7f98a0d1f7206dca7b851904261c643f494f901763e8a050c09f28e60f2450683ad29ee14640508e7d079239c473b90030fca1fa405d943b1ce502ee07281551711028645c87170fc645c42c98561047a3b2a04fd567017a028404f8a0d01763cfc33c8fe51e8502f6050809f141a3d1405dcfe500e1028604f8a0d00964c34a3983d3078a3fb4a0b83310a32029c050867b0cee3eb475e8df31f2e05847db8e7d02124fbc03a80370ac221e40c28ff9071a02ec8ac903481433c7c6f88f951cf6400401b817b05de512c09e94ac813f2834a0b865118e1026e7db8faf29f23e82038cc830fa1017eadb8a9a808f12742f0400f8a3a481caa140078006003c0038eb900e23af431a8e2b08723a543288b6f04f23a442e3893a800f01c421c80070486263404d82790ca2505c0238f211de60a3c04f8aad06da0dcc7c4805f1755027e7908ef3051e16fc19480e51bce04e45d540478872505c13c898d0096011c04f85bf0b8a171c77480e51bce4224207836d06e60d0c77284ff0a0e016c9ae8429084e245c4a381970d5a210a04fc439282e48a42f640479c86011c71d409b80e210e4198400780e210e473c8fb70a563c74a0b833104f23bbc900828f0ff2200439c871d000e1fca038ca0d009609fc299802d041601c4721836d1c5638ec739828f0ab20dec73740958a3639ea038c27f041628341b68533009600b40388095267a026c290863d25521f5c7f08241285a000401b906d19b9026e04d8f84812b28341bd8f1d0a4209fc1058f17141a0db478694ab083a189c63c40719d2a14cc0258eb904fe082c85884390c7a2dbc842851500e2040c00d81192042038404a8345279612f204aceb7091e20c2038d0b104fe1454105853300961f6445188db0f36))))) (q (q (q (ReplayFast.packedGroup 6 0x6c488408d8036023218ac01b14410c4600d92ee861b006c78043098036253a0e7c01b039d0c1600d8b4c8607006c885430180363d5217bc01b1fb50bd600d84d085e7006c1ac40f1803603c2178c01b28cd0bb600d93ca85d3006cafc42e58036251a16cc01b2b910b5600d92a085a7006c34442d1803629c2167c01b1a9d028e00d80a2859b006c49441bf803606fa165c01b12450b2600d8916858f006ca7542c58036244a15ec01b0c290aee00d86a88573006c48442b7803623f2159c01b11f50a9e00d85168217076408542a598ba31c214ec13909b611c2016c0790156025c8a68dda80033d040db829d00023cbc77f803f06ea18f4a168ea2800314bc0218f41036e00b41088521036e447c77a8e971dba18f4954828f285a1f5c0008ce8853b010c7a081b71c7e3974728852f1c5200b44df8e390fae0a3c7f08cdd0002247214dcf41036e382c14e829b1c7d0a760db80031e820dd4705803b1e82148492b429b9ca200f448e8e28846306242644209904a1dbc1df80390a3e0c741048c2f094a153411841039fc6040c531428586ea49e213ac28f00aa3372138c31d20f21502136cc0b261d096ea7b8166846316c4118425996362cea126d291000508c62c085e4845f1b1485d422ba43a0f72110d0e10e4508461ba8002841f14cc1d1420da4be419a105c67915890796141897e83c305ec85441dba466500c436887320dd076650483f919f506f603281ff131506b603883e082030f2400140958a42025206bc53f1c55002e06b8db5020237bc9938deb1b8e36d46f78d230015067650c9164820304046da926501ad040606b8db5020206461b6911e8203371c06b832d033a20a482b83ad1bde36d429681a30322085438a86cf1b7a26fc6f581691b5a04046f485d32ac24a242408e6908b212e20cec3ad1bde035c6da852d065a068c6e382150e2a1b3c05b8deb137e36f20c8c19101ae0cb46da81a30a5a085438d8777035a06746f541ad889a47220cec0d71b6a14b419681a30322371c10a87131fc20ad4313813d1b7a509c6ef837d037906466f78db501ae0cb40d1851f042a1c4c38a87990d9e371c09e819d1bd606b406b8def242a377ca6c8dad24ca0eb488f837d0a3e39a49af8e091bd20364321817b037a19240c8831b2b3a061c09c933503b60cec0a241bd88de04e40584191875a06746f581ad01ae0cb42fa80b708ce41440c884c0835b37bc0ce8deb1b8e36d4005c0d71be614a401f821725021c4c38c8ddf0fd206b42118dbd001610546e141ad9be61b5c6f4419d81ae0cb40d18db51bde36f41ba942c81af05846f581971b5a06740cb8dad02c237ac0d68df31b6a200c31f8de90e361bdc37a80d71b86177c06887190e96371c31c82bf051a4ea413941ad9b6a065c0de8dac832f05846f58dd7013600dc08d836d1be2065c85883ad1b6a149c10987170fc6164c27a8def035a11b20cbcdf31b8e05846f58639006e026c1b68db515ce13dc2368dee82c3375c90781611b69012e025890082c337bc6f981d91bae05840f08dad0a7a065c04d41e19be637bc0ec8d2308d907661b6809b1b5a200c38987991bae4e1438d86f70a561c643f481e11bd2079421181d9240a37c20f2c8030e321fa429584151b86365c8d8920083b30db404d8dad10061c4c3cc8dd7270a1c6c37b852b0e321fa40f08de91bbe0c7c29e88e3075a20d46e781d91bc20f146f68679112a17ac27c854f0b15076647183ad1fee14ac10285610f96171c6e193f308ea49346e082d528a905869c281611be61e746f58dd706f24e1410b87190fd21c6c37b87130f3214840f087df1bd106f69c28dd7241e033c90e8deb1bbe0db46f79395035b18f46e3419d8282371a0cbc3791bbd064609e836d08ea1214200841b088637ac23780310c9205120c2c01b14724d7c476868882fb01944fd416393ae02c20a9c1531cf105866e38ddf1bde36d44a58df282a724d473e41338312401c40140eb97fa2e941588a5081b7046ca2c407584860a0490f923503720c9453f405d80d2011406d8075065a189c02e8fed290e44bc27f85190a06194422f80eb00420da40bf8faf1e363ecc73b8f8301363bb470d8fb110060c7c29e85c700761c4c1b387cb0b0256e2075c65100ea0cb43138867018b026c0a6405d81b601d4a368fed067e44bc27f850312661944685845f01d604cc062805d072210444aa88a8818b04a4010802700ea51b413480c5141d04ce07584391fda140c19f807528da0cb4433809b04d2025c59d848b14ea50c2075d12f065a026c14340db81d6036c0258103127a0882075c11f01b704cc06d845f082a01d4a36862711c6342c0a980eb091e22a40a640eb80ea51b400d862701d60534454848d0435054e06d920d0a06238c0a7807502a60754450830c82a701d40ec88e2829b386c7d98e771f3e04fe29589148267483c06dc651008a01a4897407580d201d4042d21d0ca101d622f8075241e24cc06d4075a53e021403a8dee810b4a7c04280751b69021694f832d01364b9422f8b390c4e01d46ef9395241e021203ad20f00e9021622f8933010a0db406dc8e3241a0f14a3e408586da487c22f929f065a04f43138b3901364b94471920d078a146403a8dad1bde37c46da8ddf1be6378440192310a7a081418f85610e2637a43e584150b8e) (ReplayFast.packedGroup 6 0xa042ea935f1cd201dc11f83ad004609dc1619491097a22a409981d9157a3dc476b8e811bea13a442f4193830a052403b85970026468c02d81930672028a0c9d1a300b601dc2cc859701be46a402181f30292004c2bf86c724860b640e141859cd245cc734814900ee16642cb8245048608fc00983a3210a3de40c281b526020bc40c980752416080c5e683cb2aa2097c4814193829239a403b823f048616641d18013210a06d498085e30b2e0c9c14d8192836b16642cb82bd20fa0b7c171827303a60aba0c2c0770b32165c11f824302920e8c15e8013210a3de426686af1e320a6c0c28a87170a4774193856d25c220aa0c2d1b901d1052603b85990b2e090c0098149036a194436381c5030a080c16089f316de2e1478c90191155061606f8043234646a402d89ed030a3c620e2c1b500ee004c32886c703e64d7c2cc8597048615fc145830501be010c02d91a905a6070e0c2877f142a1edca26842c836b01dc0098243048a0524030806506620a2c08b9488829301dc2cc8597048a090c11f801307a20f2c0da81a1038a4b84328806100ca234c36382c9075a00bc0d181490662031c8738a25137906d603b801307a2091412183ad26be052601781a30662031c02d83048027004c0a481f3087215fc03c8097289a02aa0c9c1f30afe0bc458f87c12b1a432ca26868b0d4e2b64a2b8ae48293004c239413380ee09141668c752a69004e099823f02aa0524aaf8243002623e40b8c281198d004e03b806102aa019409995a50292053c121872b2abe117c11f81570afe004c52481cf059222a40b682812b09004e29781710baa0b3400982b914321442009c1d500264eac4ba827682e30a0407885768293090c09985fb0a5e05540b3413380ca053c0aa8061240a01dc1d68243048a165c2cc872b05161af48d48133005e031c9ae932f06ca28746d08149020104ce030824302aa01dc032814f0e560a2c2cb85992352481409981710292090c03b83ad2b3650e473695a882e301dc2cc8243047e24cc28883f72b3607544fe832700622812099c0770b2e053c2cc91a900c2090c0aa828b00ca1cac11f81330a1605c46858f5f2b360c9c0164171aa8e04ca0a4d205087201dc1d6849503b64d5a099c0770b2e053c2cc91a900c2090c0aa828b00ca1cac21c924f08be566c0ed959681db01dc1e58c1e81834bdca4c4077818201dc122811b016e1cbc5dd81a3005e03b40b494d7076e016c06340ed80ee030408d8243047e4b0c94782c701121cbca9d92d302aa010c2a481931ea50306121811b00ee091421c857f01821ad423581f3027209643e040c1a51e4b0c06082c704ba01dc5dd802f098639dc7d98f1b1f5e18dc44c92811f3e49447c140c1848a090c5dd80c1023609140058077177600bc121823f1e2203b497091b902d612e434881b51cc103b61ab83b301d23cda03bc0ed0ca201da060c3d509860edc0b84077848a2eec08d81a3048608fc94780ed06621cbc14180e30d8e037c0a4869b0d3a0abc03b8b81060a468c00f93fd0ed6189406081330d3e176c9de414981da046c121823f06621cbc02180df0d8e0a0c07181490d4655041578b810a92513c1cc8b1319cd052608d8245048608fc07683310e5e0a0c0718bbb03464b0c06f804300ee468c1cc876b0c4a05447a981330d3e51540468c9e80ef505c017805700b6018401880c707ee07cc055807718622c0449841338016452479e871f1f4d03b6076928c821f57c473b40ed823643ec2978f79023648f42cd928f048a090c11f8f1101da1d240a48133021e0764700410f85ea524c0878944826751d49ae83f507420d7c099414981ce29741fa83a100b604ce1868bcc81db00bc122852f0986306c73b84671f4e0a147d740c583e6529c9cc87a5029228a2035d3c70cce0a9a028d29f0bc60cb491a805100d63ec409980c50a463ebc102880311c61f7c38983c91f063e4418f853d0ac21f2c07685c71dd904ce02880f3026501ae07980511c8639f473c810100d638ac4328e3b01da04ce328923b16dd03b6471945527e60f24871406b9cf20104001803d0d024cac07a805b084601240359165143203b492e4051826603cc02881008267505c4bb835c80a30d143138051282e3c740c380b080a3505c09980511d7905363f682411e89014629f8f21007603cc10b87131fc2505c024852100822a7c92e804d04460a341478ef30bbe0142099c03b042e1c6c3bb85210092010431b8f1b153e497402d8f0d11c2000c90288e3241a3c7c11c83ad0792140433c87e721c649fc76141018142070c1a2835906a102861b381331cee39f47398e790a3a1b5c19185c501b21fe43ff87fb01421bdc3bb86cf08ea11dc46f8e7100160f3c73d8e2b040e14fc2a887cb0b06156c2678101209d04ce1b382890a420d9c0a683530076085c38c87e90e361ddc290813f0bd6221478b867d1f463cec123800b14d204cc0018141240a3e721b3ce071c42387470b8a171bf90d6e5b7834506b60d761a88e1c868b0d1473c435b96de0d660e1852106a618dc78b87411e350d4e7d28fb30c86062c0c48f450482002a1a8c6a11c0d0d164688e42867f259453c887d14dd0cee1aa840c865307d44b6401b803627aa0bec01b02f906f600d81bc810f006c043421b8036086a0fcc01b03f1045e00d81168633)) (q (ReplayFast.packedGroup 6 0x89a0e2c8e307a604020e1c2411e7d07068ec893704a6500209bc5a3026d06ee05c81ef09dd06d60fe9190831b2de42c48b7683131494814881683070adc15440b5817202d49a341718496044a0b0d50d0981054e46a8d891d6504fe6dd8dbf076236e208ac3cd29a5033ead7831080df438c24d40539c963c9442b8dcc809f00e482e400f8006002600481b4801b19449b894f08013045478e8e4300123c4c2b0800d013600dc1b6837b1e1a14f42368e431e3a146ca0b90b1075a257a006cf130ac20c8472182051e3a146c6938f191c0e00ec03782170e26003431386350c5e18eca0b94a91e2e48741b6837b1e1a14f443887cb0b621e64365803b0ac2081406c841d070a172c0278401069e32ac205847b00a605c40c181c6801b3c747218e0700763c4c10b87150d9e1c4c7fb85610a363c646258f0d06f6274c90e813d0ca23c84302921b1032054c007800d1e2e247c9f9858912e101be78c806f1c8620840058e071e3a033c790879d02a60db433c8050819f390c7038f1d0a36033c9a9406f9c8620840058e071e3a146c31394170a66405478d87ed036e1b4c98a8eda80133c7428d8e43022a3c64022813f1e424dc40048e0700de4d4c06786272952190c78b40cf8e2a1b3c78e8c4b019e3c32037c17b111e1aea004c045022a04fc79093711e360e0c7218d271e3a3c640038a0d267a42c401b8ef706da3c341d683c90a7a065caa1846d21d60634389862f0c7615742af8a6b0d96102c004806f23060d3209fcf1d0a36390c78c85e30c6a194409f8f1b0cf2516a0a9ce431d5e381a09fc3871e2e04fc703803718e1045608a81531c861f0c1bf809b1c0e3c6c33c889511c613e41d683c921d6058208ac11502a7483c7904115835a381c907811503761f7c4718f1d1c863c4c786820510060c842b0853d0e261f2c7fb85c71db64fcc23a94550312054c87141bb86fe06b470381dd1c8506d606d8f1e835b0dfc0228169071605543d480af291106261dc8b2e806b062401a922a830f1974805418583fe00540aa804311e6061426986ad030e2f8ca39811705ca35bc27393f72b021304349869105da06b48ab901d278906b6a0b8549153651540f282430327414405f418782aa4fdc2fd8330830b0554ac0804303fe052c0708695030a0236174805b01190616362869311e6010c0ff801509ce002ca39848709820b2405f805b1ec600c487f81c082e31ac432d84a10d0a206c40a880907fe16c4320415387a6002a0a4c241035904ce17e950e825f20a44174129825212a2035c2f900d5021e0a78086822b15fc5ca40ed803207e2073c02f20ed03360178ad081770eb423340a78d32264a04ec521234d022e017899e80ef4fdc017407583da21cc19488c8802f046c000c001002e17ec03a82430116005403b94391e8901de00b8b6f0c6e01da045c017013a2aa203bc57f002a2cec05594390a96029a03ac017012210e47908b6f00ea2d4c5bd89810c8a2d1203ac2431dee0914048867d1e36487c27191bb026602ea00bc00100ea1b1400b85970b320b3a00bc07501222eec232822f1cd24cfc073801680eb004c048852f0c92191c2b58ff1075a01dc15c85ad25f6000422b884d0a2a08fc121807520fa03ec927808a80ef0244324836e809700540004017800633248dd911f02a5004e12182450236024400b920500ee00c49ae95510122046c902801300ee00c40769335037608bc025835a80ef15fc0558979169228b459a404b81562d842d18495012210e42bf84d716d6138c05d80cc802f046c048816901da0244025811b0206005c08a80772a6a061c796411581da012c0818017029204bc08a414983fa30848b39535258504be0aa809081db00bc076801528720332076c11b01da04ba099d4e5011504be048843908de408c18d40ed8122046c01780ed03be11945a589f912fa2d841a38b6681db00bc08d85fb15a603b490f955106c600c45a540ed805e02442fd84650c9210e427581cb0d9a0c6a066c0ab12fa2d84a428b3a813b2dbc43b9407116647d47c589f081230cc42fd802f1ef21b141b7402f82360002011ca452345007e02d91a28003008c009824300ca018409780770b32165c07682bd029242147bc84cd0d5e0684122823f0afe007c10d802f01223f2c08282dd064e000479e4091827a01dc94a87b307ea3f3c171888107960c94048923f1152286a048c281064e0cfa017c2b30b32165c15e90851b520b440e48151222e0b8c166833906ca55c4a5c8170803f091400580130486008c03b85990b2e03b415e8149210a3de426686af0c4e068409e823f075a01b47e1802f01e6283400f81a30c020f6c07d8495097a03d445b8029042a29aca5680b30e3607ac371809d019a1ba47ec87030f8a1d9c84d84dd21ee2f82017c06d00160eb494a87b3012222041e5802f0c020c946968a6b01e904be076955f004503b6011823f00ee004c12181a101da01840a48599048a0eb40058f3d1d9a39d41cf807314d64c1c13e9243022e258a076c69f0026008c03b81490b3204bc0934023829201dc2cc824303260e8c03b8149048606140c982810baa0b342cc8597048a08fc00983ad210a0af419c88d700460abc09c933503a6069c0ec80ed157a43f44548ed71d022bdc6fa40238292004c0c2921d0326091497290850486) (q (ReplayFast.packedGroup 6 0x7c025947903fa00548e184b32b1e0914961928f0d261a4434a928d0346218411f91b905060a2c20b81990f0a293c53380c71d8a55d2025c033012200bc121804b0a5e08fc0288e690f520a040b38cf71ef2421478786c503920592028c04b0a5e00cc0488243005e4fdc0b3802f00665604349804b0a5e007c9fb924321021a4404881ff17c60914121823f2ae6036c0d1800304fa061416f8963203a0eb4258817928be0282025c01f047e091402580330122090c141828b01c6036c0d18003005e06140ff9581021a0eb41e584b127e61a4c34a82bb086602348b280c68097090c019804b0121007e0198091005e090ca5a9337003e012e3d4828a803f00cc01784e50d26139c0e5933729e252d406d8091048614bc12280030176059c13e9243055a10cc0f3810f24f2007c018403384860004028809500660914040802f01ae459c025846f155e289c8dd40d7805e090c0008245047e01440198081012a068c05083ad016e1cbc0c2961a8143000c06380fb0a5e41f42fb40958a62096a028c03300a2020606d803080a3090c11f82450002036c01786270006068c02885f3016e0b341d6853704ae3812028d3f70d8a0a0c145893301c61a94040961a8067036c1218245047e0004019805129b20a2a028c2430a5e02dc2cb80a329b2059a019c0010c02090c017850b251e0eb4a6c805b051600cc1e581b3149a4a2a019c00b00060c949328cd500e638ca010c04900a20df4737802103161804001836d00c600cc7218e2b00de0eb41228e7b174603e4a6982cb1bfa03440f0406f9cf214f412b83330ede1b2c7f0903d04ea509c20d8e3b051a0ad47e58dfd212a39cc07792a280a339d40288dfd1cf201bc31e8e4280a3012408d8e7b06da008402890b1000603941c04051875a012408d8e7b004202bc0288003006e001c1e481b71cf203f47388095029901467218049023639d41b680511cf218f40504051865a012408d836d022a0e02024c111065a390c73c8e2b0a7e01241a583ad12ee39d407a84a301ae0372024ce2b1cf2390c0888dfd1992247473a804902920142024c05b134204f40888cc91bfa0cb430080410092055c0a7925d01a205d46b4833682eb016c02083ad048a50845d182c506260fb445a41499bfa01247158111065a39e473780310292390c36d82b5146d0526088832d0042180409e821b048237f47158e43212a39cc2e980ef023238ec140828f1629044612680208067018c0348e2b1cde332401995771c8606fc5668e730e7638ea06ec32d006633247378e2b0a8a0084452834b015e08f412082451c6639543008e7b0ac6052473493f5022239cc13e80dd1c7505267378cc902aa018410d8e75037e03b45c58e72822b39ec66480e581f2035ea6c8e751cf2390c31e80e48143035c05040f9865a063a050c09501410146028800301e633240188e6f0a7a1804050c5550fba1ddc19a406f81e601440018cc927a612ac3ba87710f561b3c050806f242a39ba050c02f08a6390a037c06f0282390a037c05b00de39dc028800327a618040508ba301c9028608a80f9059501be028800327a610e424a806f1cf60eec072406f805e046ca5a89a080a30084923818b202a39ec04a8051243a39dc7388e7506da0dec7378c4b0fae1b2c0378e730142106c4f390852951028681e8e2a80df0ed458e4051981a008673c8e7d02ea000c0a48e750c6a491c73d851d00420dec7378c4b0fb61fa412081ac804305d400192471cf601bc0108e7d1bfa014433c8c2a80df008473c8e7d02ea000c0a48e750c6a37f41b6837300a239bc24a89d300b652d409e86511126181400780a10de6395494280ef0bbe09dc16582fb00dd05d673e80211cf214740558dfd00820cb4664817506da4e742a780f50092016c92e89a1027a055c9188e7324a2354432783ed036505d60108e7d1cf20d146648680804339f40e1832d02ea39d40ca819f0042468c08d8e7b1cf218d4072818f974619843c040e581ae34e2010c1c3065a05d40ca819f01ca39cc73a8e7d0a52008402d818f1c5639bc6ff8841075a07420cfc36d003e291a0cac0e51ce605d473a81c3065a23cc1d680f51cfa390c31c85c50a52428c19740e581ca06540a8814b1106086a0cac0e5031e3c2ca1e8e431cee05d473a81c3065a39f431c81952346016c7158a470e6e30ac71d867d04f239520cace7706da046c73d87810cf2430cabe418f833e06540bfc4d3062105d6020815502ea39cc07291d32422067c0ca81a9190a063c212888282eb091473e85c5038605d4a6c8e7b0f0239e473781c3065a0c749ce853d113a1dbc9398fee82eb536473781550a520c740208169287a0f5c0ba866103560db47398e7b075a39c4a198e790b8a22742b0817f2815070e73e8003006e026c923814906f6271c73a8e791cde18d46258ac90fb506b658181b68317483c0a4414d9c761f847f7414991c60f240d681491c42491c7dc88e307a63ecc1e48f97029a39f20a4c14911c60f240d6414991c60f4c0a48ff31bfa39dc1208e55031602bc105414991c60f241d683d3248e44640e28149039e3e442b0820d0385073e33c81cf1c2a541c80141cf8cf200ec44a84f91955052688c8e1f1f2a3ed440187130e323fdc3f481490156360c2f585ef106e1ae431484f90b863bc427993f30b46) (ReplayFast.packedGroup 6 0x60622f819d14910406a18887d119901360bf921d009a04f4017817f03020cb4004807922320a1c145923b25660b9c17c800b25ca01d40ad81431c6251540808961078a29cc31b8f96828752b418b87690f8e1bbc3de8142809b05fc90e817f26ea01344e9802f03020cb40049119050e0a2c91d92b304a60be49728473282e297c0af8c051d6a341c6464181808a01748978e6926be14348e593a882ff0eb4932800280bb01141b0815700b9001600280aa82e719740b9417d8d8a185cad0806b039233da0bcc11509b505d6aca800082e707042f1908282df0c443b5416b81664a5421c80c082cb2f54549415f9462276c536874f143d038e12a83c507e60fc40e691e881bb038c06e415d805e4b1423587232a560b6c385824882b728bc2eb8b69181d056687f92aa829b0cb4003414983fa2e1c4354005800a02fa087c10f0025050e4e2896f138624e483440bd803e02f209bd20f002504d601783e2826744b45f441319a5a002a08ac131026a0c440d3411185f20002087d477005504368b2803082070bfc00040ad828a00c203dc283000101c60aa802280570a0400040278afa14d41534017850e0002009c28b00032cec4be826701561b044be8017002600040568827279e307415884611e1e0c3a00bc00100d227e2009c0ad002a27e405680010026583460e85d716de3c1c4be821d16cd004e056801512fa07d4009801716f6280c5b286c1279e01c45af84b72245005e5b086b7002625f40fa92f08027004c0568015000200ac5b18b65002e2d542c4807b004e2b7a03dc97d16c607d44fb90cd0b4a2b7a015c0ad002a25f40fa802b16f6280c360807116be213425b8b6f22464faa038c0ad16f600044be8f230eae2dbc15884611e1e2c92015c0ad0002583435b897d106602b400a8c1d13f1005e056884d096e17ec038400180022dbc00b80ad109a25f405586c10056099c9e74017815a00045b780ab002e4fdc03d8ae4802f00045b780ab12fa040c00b897d15ba4484537410380022dbc05580ad002a01e403dc97d00f602b2000c97d015602b40008c2b1e52153c501801502060004055897d1856153c0fa8ae915c9000605586c112fa00049e787670fe204345998078821b02ac4be8001115e2b6a000c62712fa02ac0fa80ad05de000453d91f7002a467c5548c632a422b6a000c97d015602b4794854f00020054081d1eb0d4d000617782e712fa02ac056800103ea27249ec919f04de28044ef40ad815a25f2074c23324b902b659d8b6b03ee02ac35f80790b4a2dc4888829f126229fc9e780bf05ce03a48a6849504d2080c09980430205026632e815d060e026414c8293038e4f4204cc65d060e104c04c87550522476204cc1e91565009e04c80272c1a2a1a013c09905ce2cec08d81f514022cec230862714063c3c59282b1246e46bc3ab80271e0e2d9204ccb3b0b4a02b405c8b752206162404c960d150902b64a8898103e21624402401796761b0400b93f7167607d405c86c10b4a02b40868b75286a44d482582e70fea024c3e386b5150a27fc54040ad96b62d7c888829f0f7e2ad40568b2a821b02e42c4818d05422a140fd805d00060efc1dd91aa802f02e42d2801700f6043463188bf031a2d6a086c10d167501ee00b80b90b4a2cec03d810d8eb21bc4a1a407b96761b0400b86270172318c3ac84070dce3f64399876715a641ac9e7822505ce009c53e8b59162e43140fe834722d6136c8dc8ea50f0e2d52013c58900f62dca00bca410b4a2cec0fa80171406050c5ba82e71401006600c80271cd20acc0c2815881fb018418140fb80c205f207cc883284103be59183d881cb0ae499940e3942a16944c780b90616038c37386ef0e661fd412885bb07fe0a5c3188b9281c7263c0f78fd081bb272c2fc8a150b4a263c05c80c31462281c376849281af1c2420940cf9a22284c9ad40cb942a1edc4c78a270196467c0fe890d019e169405c87350e661bbc3f587591766237453640cf82d627b417c8a150f6e16944c780b9049e08944658ea902fe06c413e935f09a60c12065ca2713da28543db85a5131e02e42fc89cb01ae093c1128549019e024c065815f1422302463b82ef2205035e2fc80b90b51033e4f682f9003e0922063c06b018e007c513816b139617e40bb815b05f21edc4c78a150196024c16b87a90501032e2d280b90616131406586e70dde1ccc3fa825117660a545d78b930caa2eda063c16f02e649ba05ac003223e02fc054c02126ed027601c809503ae1944048809d081237f204ec0391cea02560488039197e024401c811b06da025404e8f731c2244f4a16894d09ee1c642de8ec08143341c236409d86f6025404880390ca22dbc145836d048227847d68fa912963e0204ac0951c4202441b689d51c3a0256048814100721944994405380a6003a01ac7e30a4a00f42b18727205a00d43e986df24fa164c2d98181016a061a048ce430322003a046d05b0c7a54f2040c0a903c501be93c8002809722cc1258a148073012c08d837f0006002c01c837d06da512405e806f2a7a0ecc1df805126ee0ff49a68f87197a015409b95ed013a2034747880a80df49e40638e6f00de38aa028d53d26ee50b41fe404b86fe000c0c8802080670c3414580cf062a088200ec26d0039007e08d80db000600cc0488243005e)))) (q (q (ReplayFast.packedGroup 6 0x1c73c40af800e282a053c8a91ced02860038e54813741840514095831651e2046c26501d1021e05580c5012d01ee7e1958080df09f40004051944e4162025c279000100ee51191271475006613d8000800f000400380690032047c00380690032001c01d8185005e23cc0308117032500ee00f8019000e05440a5808101f900de0a88155020a052c328827f0436007645289d8800f00ec00c804b071642c4328832d0012274c00e947306da001c17f95052a664f5c01b8cbf054a021a003d0b1065a001c1b5404b8076012c01c811b1cd6084c38a86cf0122018c1b68019008601ec028806e80f700ec05f404b8032468c02b80df170e00ec00c91a300b600c400e803f0696012c0078b2324f1012e5f3801f105100fe8d1805701be05243d4401d805e00ec00c8043007e0cb4858838b0012194404d80630ef601440468503061a041c17f82c5024601ec00e823304ee515434b952f017d00fe017803b0032010c73582130e2a1b3c025836d0072018c0488051007e02fc04682ff058a048c00e82191bb24aa40a9813e811b05c441c406f811a54f42f383fc807f0064021803b009600e4313803e80a32adcabb830c807f0db40178381000600fc93c8051156e55dc184404b805e00ec00c91a30696037c02b805b0062026c93c8b87105100ee1d68019008600ec1b68039012249e402594790bf20094089824b006e033a012c03928f2018c7cc806f0049012e05083ad00760db493c8063012200e400c80430006274c04a820113de044c059804b049603b44c7842d159e0302050c03b075a0db493c80630032024c04ac17b061a02bc0368a6b032d024e01c865104fa09fc8428f792b42046c02181130402038413582e1012608f47eb82bd01460cec329409381ce09244e98574807700648d1805b075a00ec04d4055909a1ea201dc32d01b9006600c809500aa01147f3801900d2006402a803b012a14cc0228039087e17e4048807900de40740648167018e0b9c052406f80f200e41bd80e3008a046c17b800d1ef205f4842857d044a08ec0db80a713262a6453b824f0e6a1bbc81a81651541015600c806f02360152044c5092c1a523c64a84c1073a1ed2012c38102362a9c4458f79210a0094ac3403b8032025401d80671fce006408d803b00ab0db405a403b803201a400c806f06f602441b68079007601544c7842d142a02e409084970181015601d801900de0dec01c919904962b3c9378abb00da3ad470c8f811f3a015418f80d928d100ee00c806f06f60eb401c811b012202541b686270672028c2ad808706923ed470e8f851d72149c45c92610076050438994ad12b61b2c85f9316810f02847d44083887a4f6c4ee887c80df00641b683ad00dd00962f982d506aa0f74051823d1fad006600c916f004a020c00c83ad00ba024a041c01922de00941d68019008a39a49af809300ff143489780830065006605d806100ca00940bf808901a2021c4788015003227a4a1094c300fe289cb00810c803300940bf80bb0112007c0688019010f00ac14581ff002a04b48b4826101f24a340438248811300940bf80bb01de0904121801991e207fc9fb8089003203ec51380bc81f70184018810d14320da4b00850901f502269fb821b017e0494a9e9051144e0224108905a81df08ec12181ff22d2009e131806500c21fdc651909704961a6c351827b0436022401340d3823a2a6c4c98a991f16034a05dc0bb004a05fc05b8e6901de07f408a812b021d045609c8115055e1a4ca6f40ef81760a2c012817f016e49a409790990196003c0779265285e54dc2979572825f49a49af80bf003e09248a7857b20a102ee012817f016e0b9c12182f905fe090403c80bf285e538405240b7817e2b4c362862726be04bc14580bb03fa563ca8b886b016e191c5fd85aa81774d7c31386c515a602fc097828b0bea39a493480bb0982050c0b0854902ee19a42ca913f028a0c5428841438d8a043c787861b016e41442b9914e825f090c12086bd20a220a4028956b015904ae0da8bfb2b3d0376018927881a307fc14586c508ca557c2fa87b317c63de4087861709f9029650a80cf0faa263c359865d10fa0372049d265000a003a035c98910fa2fa2019c033002d01663628ad31705013636285d504560f8c12484b1211a302c07285470a21010632387230ae619aa019c9330d8a0cac4534025809a0094022834124764b940268025067a146410987131fc201141a092b3051601d417c82e7002e140c196800900f200cc09e805d02b6050c471941680670114734935f13a64dd413b8059051a143414e8bc31f02509c75a4025804a01ac020824101260294159812b004a01ac120923b047a024c0d08041014a0acc0bd802b027a01340178e6b034a066c46b821b275612e406894811c0e058c03081a12b4a02940fd802f154e191c019818105e5024e020804d000600bca6184c3075e4992035c025009a061c3b5802f098604ba012c00303e601e401280931342016c01880ab24f230ac2d288c71262269a012d35f1cd20134001802f030e0094239806b2a7a4c9c82d406b809a02fa012c02f025e0924015800b000600fc3138aa7098612e496581a708ea136c8a1823500d602fc028953d2226267c828883f077e00c49938025174235ea0c3c04d005e0bfc2618829017d) (ReplayFast.packedGroup 6 0x2fa2016c00100e210e40028087005a10e4081811105ce01e4002800108d600dc2f1920f009212548688c1a809307cc02486651fa23f643e284d914c9012602486bf0d661b0460840498b4a040404c914d1346259c4618990807302ac04b8807131100de081811105ce001403c80172966094c35781011452025c5df8aa3043e301a016c0010053186c0ac4027800a007600084728017003c0298147019100160058005000201dc01b4015ac1225a2005c00b000a0004030814b01be054400f801c801700140aa800501720b9c03c8001282e002c0ad8011029a03d2008cbed10fa26a2005c005048600040ff818501fa037c0a68080800b000400280130056002c068802f0022191c050806500c2053c0ab8ca3005a009a008c005001600ac07b87b3210a019403080a11022023408b400b80c201940148005002600ac2ea800100164a2c0a781570022028400a802d004e1bcc0184027805600040138049045900b6046815f0491009e0b68a97132605ac54c4015800200140508061004e049408c81670239004600280130052000400a88f1203a493c0508031237d002e0148005005601e4050801101ee01840328001009200bc124800b011a125454b8993229a2a62013c001004d00460028013252a00ac2ea81ff037a45a403d801080530014004c20f0025001600082e70482040c08880050012178c02e806127ee00a421c845f005a03ec01880e706c900b661589cf004a44a45f540298002090c11d8241000a0b9c0818009003201749fb9295001612f406684c3005204a410d400b826a002a004c6510872119404b943126fa00b2002c1030482090c00080050072019403080090032483c84b8e6b016a009c80e803124a24d740788a49059212f40588e07019e003c35d80fe801300e4002800113ae090c00b8039087200140888241047601e4185813d000248fc00481630d7a44e40828e0701c6031c06e810901f203b4104923080130cb4058800880730444120823b048604f400080390032425c90e8062808f04144c2800e8073019409e80012272505c01c86bd016a14d4023811911a60c0410d839b017d011e00b923f016203b47039231018d00e609e832d001202c414686f3057e1d1c7f080e9284e029a002c23b048600040028038804f289c0624005800a009c0604005865a00248b783ad000900e60ff88f10482090c09e8001028a45a401c80470032018e07a8a271c0e033c007942f0ed9011e0009417025e142c614924f01623c0a01cc0010686140c299812e804b01d40558c2b035e273c86f908f0ed21d843b18bc90e0e1d343fe80a8801b02e432840018236000401c8f790ca24214006806906da018c044802502f6041c0a9831100da092411b81490146144430b833b06f6022c73581310005009603780670bf24f7408993f501c20b84049802501224412012c06700c6046c124927705da414402380252785011e54884c1008e0272049d0b101230094049408980ce018c03c811b000202440068069011205e44c48021015605d44568495229a025a044c11b000200e4842800d00560224033806302860502044c811014100060108001018a046c01c807900d2003405e8249044a51940f9809a8003008408d80390002470c3489479018a019c0318069001a09240958089027202f4057952c811302bc486400182360224000405f80be0002046c08d0001059e0b7800081a3034400040b7816e000201bc0370001024e0498000815305cc0004025804a000203fc07f0001017602e8000804f009c0004007800e02a2024c00700910086003802081fb03f4000401b80360002091c123000105961b5800081eb001c07a40f781ee00020b0c3150001057e448800082a70c34000414b94c200020a4c2f7000105165f180008287556400041418732000209fcaa7000104be9d48000825b512c000412b90a60002051c0a30001049684c800082435554000411faa66000208cc24b0001045ea088000820f041c00041158be60002086c5f5000104260038e40820b001c72540f9800e36c2077c0071c7d03b60038e4481d3001c71540e3800e393206ec0071c5d033e0038e368193001c71340c7800e393a05cc27f0001029e0038e6e813b001c72c4089801a01a403c8091013a092c0338113001a01a403c8091013a555401c802b04a6001c73a8e79011237f204ec0070bf2008404d82250f45026e50a8751131d02260a0863d02bd020e0ad808280bf001c0eb805e801b000411d824100720244034800d008609fc328807902460be41738171014900360038241007202441b6809d04f600349bb80b8801b001c01c80891ef2003404e806904760904091804513a63f9c288809b01464dc41cb80a68113001c006809d04f601a417c823b0482048c01c809105ce0db40448e6b00f2029409c82ab0b9e2b3c08c8e831d0a38b46db8e351cce38f4103853f0ac609c2044c0910a6601e406480a4801b08ec120812300d217e401c80c71ef20bdc5699061001a0094044400d8072011400640c7813a09ec03482f904760904091803901220b9c03c95d1014902e60038e751bfa38ec4248002813301d45528bc1182226745c780b9013103160038e428183001c0588e42817b001c73a40bb800e250a05ac00726ed002e0038e77001637f4084888c8167)) (q (ReplayFast.packedGroup 5 0x1c00294d0802f040c08880168037090435e824305ce00340008003000e30ac03c80050c4e3c3c00d942f0015006e05586b300d5005e00080071856005c1298be9178e1d3c555400d801a0004002800729d20312006c001000a000c01f8021001a004c086802b00060014000935f016e007c026400d800600140008e690d8a4d7c12082430222003409f8033022a43441ee84b101ca0102003c007003a028400080790006006c042800501b6011c0048a0d28e6008c04a84b702463fd4895402380be032c069401d800201e4003801b000a044408182e7010a011c052813926f202f200ac501096e005200dc0070316000c0028001008a483c06d801b00260924096834302d21404895401b800a01e4001800700360004196800f05ce044408195490149006e022800126be39a403f805522dd00568958122800f03d400394d90061001e062801500020014734800700065524065810e802b0004002935f000e01e4173811102060054021804b29b2060c0528cf4802b000400282431cd6090405a8103022208ec173800700f21af42378139014a003c07c80dd01c6158c0398189045233540618724800f005400f8006802b001400089a100b600c2003c001000a000c01f800500061b140008e6926be001c124801515a6043c01582db0159005630d812109b64d449f685790275001e0068111000d00360008003000a008c05b40078002000c01890d100b612c402c4003800e000c0008005001a00b4028400d800e003400080f5013e000490e8012800f001400e800380020014001935f00f2001c00a804301be468c3d8805b29260c6401c810a802b001c00080050006194490e9085001a39a403c80a10036043c00a823d237246fa00ac0ab0c4e00bc97280b500162e6400a81b9092a45344774015985602ac0d7914d0029006e000812102f20472003c0010006194490e80f480070034000802f003630ac00181690175000e313802f0026483c05980030042001c07481a3028d006e0068001000a4d7c734802f00f200a423592c5004a010c06f94d702d253643d4805726e621fc08f824910b608941c1946f0036031405d80ea804b0004734802b0026043c0ae920f02c25184018400d80020014017807905ce090411d8111020600340ad8025004e02ac61580110b4a505c2f180b9006e0294071800f01f203740828f191c0e1c9c3e9862f046100de000802d827228e405e4027804a0034081811105ce001403c8047014a04e404180bc804b009c006c103022209041738001000a00bc313802d0ca2003400c921d25ca3fa405a80f5004a06bc005803b173232c40994025804a) (q (ReplayFast.packedGroup 4 0x505c00840058002002c0068085000e001400b8019065a4d7c022800f0306289a006c00b00060014000818b001a004c506947329ee3f9400a81648027002c09b800d800201c40628001000e003451380052a910036088800b241e000c00280011cd200ca005c0790002001c05585a518560014006800b0026007400d80ef1e32007c0638f1914ce037c8d1812700ae2e1c2978948803f02ac33d8c2917d218d444385b4803b004c0018005000200fa009c00b001a006c0848f191c0e03bc01e8013020a12ac3bc86f901aa1dc4367851f0056094c0038003000a000473480c90a7e478c00e817b2a2e42a406c958b01d900760008007185601e400285f9023a27440928a43054606ec3a189950ec24aea00dc00d000e000c002800100360004a68401b9e1e023a005c00d0002001c055800318561acc03c85a506160014120823b0486044408185f9001603cc05c804b20be006c0848f19009e03e406e942f01c6031c067807319ae19b42e38cd50e4e412449b862b01ad006e02580ab0b4a006c51389e52345006e05c80f30bf20b9c0558c2b0d663c3c8ef83a90c06131c380876129e2437c24a89371539002e121823b0482003400386bd0036042478c8e0701ba50bc071957d0ef21b943b7879f0ee603e400580530c6a00d200dc01b0002) (ReplayFast.packedGroup 1 0x8003000e30ac005800d010a00140508009141a505c5f6807d05d62f2c8cf9472800b000403c800b001a021400380ab18561acc1738005141a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32571 : (runProg 6 (evenMask 217) (s32571,get4 s32571 0) p32571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h68 h82 h84 h86 h88 h92 h104 h106 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4977 u26 26),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z2105 u42 42),(R (R (R Z5734 u42 42) u96 96) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R (R Z7061 u40 40) u83 83) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z4166,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5111 u26 26),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2326,(R Z5907 u92 92),Z2326,Z2326⟩,⟨Z3198,(R Z7283 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4596 u42 42) u106 106),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z1549 u96 96) u126 126),(R Z5486 u87 87),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R u113 Z2526 113),Z6314,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R Z7642 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z682,(R (R (R Z4825 u26 26) u72 72) u126 126),Z682,Z682⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5591 u42 42) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2755,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2755,Z2755⟩,⟨Z3647,(R (R Z7777 u40 40) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R Z5001 u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2214,(R (R Z5768 u42 42) u106 106),Z2214,Z2214⟩,⟨(R u127 Z3061 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4364 u87 87),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1361,(R Z5140 u96 96),Z1361,Z1361⟩,⟨Z2358,Z6082,Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R (R Z7350 u83 83) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4663 u42 42) u106 106) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5518 u26 26) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6450 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3500,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z709,(R (R Z4857 u72 72) u96 96),Z709,Z709⟩,⟨Z1913,(R Z5624 u126 126),Z1913,Z1913⟩,⟨(R u63 Z2811 63),(R Z6702 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3704,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4002 u72 72),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5022 u42 42) u106 106),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2250,(R (R (R Z5799 u42 42) u106 106) u120 120),Z2250,Z2250⟩,⟨Z3093,(R (R Z7228 u82 82) u92 92),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z341 79),Z4424,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5175 u42 42) u106 106) u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R (R Z2399 u106 106) u126 126),Z6154,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u63 Z3273 63),(R Z7391 u83 83),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z581,Z4716,Z581,Z581⟩,⟨Z1761,(R (R (R Z5539 u26 26) u96 96) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2608 49),Z6510,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3561,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4893 u72 72) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1944,(R Z5659 u96 96),Z1944,Z1944⟩,⟨(R u49 Z2914 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4074,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1264,Z5047,Z1264,Z1264⟩,⟨Z2285,(R (R (R Z5844 u42 42) u106 106) u120 120),Z2285,Z2285⟩,⟨(R u127 Z3162 127),(R Z7249 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4518 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1496,(R (R (R (R Z5424 u26 26) u42 42) u87 87) u106 106),Z1496,Z1496⟩,⟨Z2492,(R (R Z6222 u82 82) u116 116),Z2492,Z2492⟩,⟨Z3376,(R Z7585 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4748 u72 72) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1810,(R (R (R Z5559 u26 26) u42 42) u106 106),Z1810,Z1810⟩,⟨(R u49 Z2706 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7745 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z754 79),(R Z4953 u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1975,(R Z5704 u126 126),Z1975,Z1975⟩,⟨Z2961,(R (R Z7009 u40 40) u104 104),Z2961,Z2961⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4981,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2121,(R Z5745 u96 96),Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R Z7114 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4186 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1339 u82 82),Z5117,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2338,(R Z6040 u83 83),Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z7288 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z496,Z4628,Z496,Z496⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5490 u42 42) u87 87) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6338 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7648 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z689,(R (R (R Z4831 u42 42) u72 72) u106 106),Z689,Z689⟩,⟨Z1892,(R Z5600 u96 96),Z1892,Z1892⟩,⟨Z2767,(R (R Z6648 u40 40) u104 104),Z2767,Z2767⟩,⟨Z3661,(R (R Z7781 u40 40) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,(R (R (R Z5005 u42 42) u96 96) u106 106),Z1038,Z1038⟩,⟨Z2230,(R (R Z5772 u42 42) u106 106),Z2230,Z2230⟩,⟨Z3073,(R (R Z7177 u82 82) u83 83),Z3073,Z3073⟩⟩,⟨⟨(R u86 Z283 86),(R Z4375 u26 26),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5146 u96 96),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2368,Z6096,Z2368,Z2368⟩,⟨(R u127 Z3260 127),(R Z7357 u83 83),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4668 u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5522 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3519,Z7692,Z3519,Z3519⟩⟩,⟨⟨Z714,(R Z4866 u72 72),Z714,Z714⟩,⟨Z1922,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1922,Z1922⟩,⟨(R u63 Z2826 63),(R Z6889 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3726,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4014 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5028 u126 126),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2260,(R (R Z5815 u120 120) u126 126),Z2260,Z2260⟩,⟨Z3109,(R (R Z7234 u82 82) u92 92),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4458 u120 120),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1456,Z5185,Z1456,Z1456⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6164,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R (R Z7454 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u4 4),(R (R Z4726 u120 120) u126 126),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1786,(R Z5543 u26 26),Z1786,Z1786⟩,⟨(R u113 Z2634 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3582,Z7723,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z742 79),(R Z4907 u26 26),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1957,Z5668,Z1957,Z1957⟩,⟨(R u49 Z2927 49),(R Z6977 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R (R Z4096 u42 42) u106 106),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1273,(R Z5053 u126 126),Z1273,Z1273⟩,⟨(R Z2289 u106 106),(R (R Z5848 u42 42) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3166 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,(R Z5435 u87 87),Z1503,Z1503⟩,⟨Z2503,(R Z6256 u83 83),Z2503,Z2503⟩,⟨Z3393,(R (R Z7612 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z646 79),(R Z4758 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1815,(R (R (R Z5567 u26 26) u42 42) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z6626,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,(R (R Z7750 u40 40) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z760 15),(R Z4962 u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2002 u40 40),(R (R (R Z5710 u42 42) u96 96) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2987 u26 26),(R (R Z7016 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4986,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2130 u106 106),(R (R Z5749 u96 96) u126 126),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),Z7132,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,(R Z4340 u87 87),Z244,Z244⟩,⟨Z1344,Z5129,Z1344,Z1344⟩,⟨Z2345,Z6062,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z506,(R Z4648 u126 126),Z506,Z506⟩,⟨Z1619,(R Z5509 u26 26),Z1619,Z1619⟩,⟨(R u113 Z2535 113),Z6410,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R (R Z7657 u92 92) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z694,(R (R Z4838 u72 72) u96 96),Z694,Z694⟩,⟨Z1899,(R (R Z5605 u96 96) u120 120),Z1899,Z1899⟩,⟨(R Z2777 u22 22),Z6658,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3677,(R (R Z7799 u40 40) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3974 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),(R Z5010 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2237,Z5784,Z2237,Z2237⟩,⟨Z3080,(R Z7192 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4396 u26 26) u42 42) u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1400,Z5155,Z1400,Z1400⟩,⟨Z2376,Z6126,Z2376,Z2376⟩,⟨(R u63 Z3265 63),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4676,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1734 u42 42),(R (R Z5529 u26 26) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2573 113),(R Z6474 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3525,(R (R Z7698 u40 40) u104 104),Z3525,Z3525⟩⟩,⟨⟨Z718,(R (R (R Z4883 u42 42) u72 72) u106 106),Z718,Z718⟩,⟨Z1930,(R Z5647 u120 120),Z1930,Z1930⟩,⟨Z2860,(R (R Z6905 u82 82) u92 92),Z2860,Z2860⟩,⟨Z3741,(R (R Z7828 u40 40) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4030 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1154 u24 24),(R Z5035 u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2264 u42 42),(R (R Z5819 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7238 u82 82),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z406,Z4484,Z406,Z406⟩,⟨Z1470,(R (R Z5191 u120 120) u126 126),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6190 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z4737 u26 26) u72 72),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1791,(R (R Z5548 u26 26) u120 120),Z1791,Z1791⟩,⟨(R Z2669 u20 20),Z6556,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3594,(R Z7730 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z746 79),Z4911,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1967,Z5678,Z1967,Z1967⟩,⟨(R u113 Z2943 113),Z6987,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4118 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1283,(R Z5094 u87 87),Z1283,Z1283⟩,⟨Z2293,(R (R (R Z5852 u42 42) u106 106) u126 126),Z2293,Z2293⟩,⟨Z3186,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z455,(R Z4534 u96 96),Z455,Z455⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5447 u42 42) u87 87) u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2510 49),(R (R (R Z6267 u40 40) u83 83) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R (R Z7616 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1821,(R (R (R (R Z5571 u26 26) u42 42) u106 106) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2733 113),(R (R Z6634 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3633,Z7759,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4968 u26 26) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2024 u104 104),(R (R (R Z5718 u42 42) u96 96) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z7020 u40 40) u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4991 u96 96),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2135,(R (R Z5754 u42 42) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z262,(R (R (R Z4344 u42 42) u87 87) u106 106),Z262,Z262⟩,⟨Z1351,(R Z5135 u120 120),Z1351,Z1351⟩,⟨Z2351,(R (R Z6074 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3252 127),(R Z7344 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4657 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1631 u24 24),(R Z5513 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,(R (R Z6424 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3493,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z704,(R (R Z4851 u72 72) u96 96),Z704,Z704⟩,⟨Z1906,Z5613,Z1906,Z1906⟩,⟨(R u86 Z2798 86),Z6686,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3697,Z7810,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3994 u26 26) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u87 87),Z5015,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2242,(R (R Z5789 u42 42) u106 106),Z2242,Z2242⟩,⟨Z3087,(R Z7216 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4410 u26 26) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5164 u126 126),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6142 u40 40) u104 104),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u63 Z3269 63),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4698 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1750,(R (R Z5534 u26 26) u96 96),Z1750,Z1750⟩,⟨(R u49 Z2595 49),Z6496,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3553,Z7708,Z3553,Z3553⟩⟩,⟨⟨Z722,(R (R (R Z4887 u42 42) u72 72) u106 106),Z722,Z722⟩,⟨Z1934,(R Z5653 u96 96),Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6922 u83 83),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3747,(R (R Z7832 u40 40) u104 104),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4039 u72 72) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1257 u26 26),(R (R Z5040 u42 42) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2275,(R (R (R Z5840 u42 42) u106 106) u120 120),Z2275,Z2275⟩,⟨(R u63 Z3125 63),(R Z7244 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4498,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1490,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1490,Z1490⟩,⟨(R Z2476 u40 40),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3327,(R Z7567 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z614 u92 92),(R Z4743 u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1799,(R Z5553 u26 26),Z1799,Z1799⟩,⟨(R Z2673 u20 20),(R (R Z6574 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3601,Z7736,Z3601,Z3601⟩⟩,⟨⟨(R u79 Z750 79),Z4917,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1971 u104 104),(R (R Z5689 u42 42) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2953 113),Z6996,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4146 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1320,(R (R Z5104 u26 26) u96 96),Z1320,Z1320⟩,⟨Z2312,(R Z5871 u126 126),Z2312,Z2312⟩,⟨Z3194,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4550 u96 96) u126 126),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u86 Z1531 86),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2518 49),(R Z6280 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R Z7638 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z669,(R (R Z4816 u26 26) u72 72),Z669,Z669⟩,⟨Z1846,(R (R Z5583 u26 26) u126 126),Z1846,Z1846⟩,⟨(R u113 Z2744 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R Z7766 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4972 u26 26) u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,(R (R (R Z5725 u42 42) u96 96) u106 106),Z2029,Z2029⟩,⟨(R Z3013 u126 126),Z7032,(R Z3013 u126 126),(R Z3013 u126 126)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z4978 u26 26) u126 126),Z811,Z811⟩,⟨(R Z2107 u42 42),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,(R (R Z7075 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z226 65),Z4170,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5112 u26 26) u120 120),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2327,Z5915,Z2327,Z2327⟩,⟨Z3199,(R (R Z7284 u82 82) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z486,(R Z4610 u120 120),Z486,Z486⟩,⟨Z1553,(R (R Z5487 u87 87) u126 126),Z1553,Z1553⟩,⟨(R u113 Z2527 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R Z7643 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z683,(R (R Z4827 u72 72) u96 96),Z683,Z683⟩,⟨Z1871,Z5596,Z1871,Z1871⟩,⟨Z2756,(R (R Z6645 u40 40) u104 104),Z2756,Z2756⟩,⟨Z3649,(R (R Z7778 u40 40) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z5002 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2217,(R (R Z5769 u42 42) u106 106),Z2217,Z2217⟩,⟨(R u127 Z3062 127),Z7163,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4368 u87 87) u126 126),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1364,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1364,Z1364⟩,⟨Z2362,Z6086,Z2362,Z2362⟩,⟨(R u127 Z3257 127),(R Z7351 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5519 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6451 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3505,(R (R Z7679 u92 92) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z710,(R (R (R Z4858 u72 72) u96 96) u126 126),Z710,Z710⟩,⟨Z1918,Z5630,Z1918,Z1918⟩,⟨(R u63 Z2814 63),(R Z6706 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3706,(R (R Z7821 u40 40) u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4004 u72 72),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5023,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2251,(R (R Z5800 u42 42) u106 106),Z2251,Z2251⟩,⟨Z3094,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z344 79),(R Z4426 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1447,(R (R Z5176 u42 42) u106 106),Z1447,Z1447⟩,⟨(R (R Z2400 u106 106) u126 126),Z6156,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u63 Z3274 63),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4718 u126 126),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1762 u106 106),(R (R Z5540 u26 26) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2609 49),(R Z6522 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3572,(R (R Z7716 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z735 15),(R Z4899 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1945 u40 40),(R (R Z5660 u96 96) u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2917 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R Z4078 u96 96),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1265,(R Z5050 u126 126),Z1265,Z1265⟩,⟨Z2286,(R (R Z5845 u42 42) u106 106),Z2286,Z2286⟩,⟨(R u127 Z3163 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4520 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,(R (R Z5427 u26 26) u87 87),Z1497,Z1497⟩,⟨Z2493,(R Z6230 u82 82),Z2493,Z2493⟩,⟨Z3378,(R (R Z7590 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z632 15),(R Z4749 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1812,(R (R Z5563 u26 26) u120 120),Z1812,Z1812⟩,⟨(R u49 Z2707 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,Z7746,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4955 u87 87) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1976 u104 104),(R (R Z5706 u120 120) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2965,Z7011,Z2965,Z2965⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4982,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2122,(R (R Z5746 u96 96) u126 126),Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R (R Z7121 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4316 u26 26) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5120 u42 42) u106 106),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2342,Z6042,Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R (R Z7290 u82 82) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z497,Z4636,Z497,Z497⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6403 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R (R Z7649 u92 92) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z690,(R Z4834 u72 72),Z690,Z690⟩,⟨Z1893,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1893,Z1893⟩,⟨Z2774,(R (R Z6650 u40 40) u104 104),Z2774,Z2774⟩,⟨Z3665,(R Z7788 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u22 22),(R Z5007 u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2231,(R (R (R Z5773 u42 42) u106 106) u126 126),Z2231,Z2231⟩,⟨Z3074,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4378 u26 26) u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5150 u42 42) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z2369 u42 42),Z6098,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3261 127),(R Z7360 u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4670 u42 42) u106 106) u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5523 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3521,Z7693,Z3521,Z3521⟩⟩,⟨⟨Z715,(R (R Z4867 u72 72) u126 126),Z715,Z715⟩,⟨Z1923,(R (R Z5636 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6891,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3729,(R (R Z7825 u40 40) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4018 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,(R (R Z5029 u42 42) u106 106),Z1141,Z1141⟩,⟨Z2261,(R Z5816 u126 126),Z2261,Z2261⟩,⟨(R Z3118 u116 116),(R (R (R Z7235 u82 82) u92 92) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4466 u126 126),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1457,(R Z5186 u126 126),Z1457,Z1457⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6172 u82 82) u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R (R Z7461 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u68 Z593 68),(R Z4732 u126 126),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1787,(R (R (R Z5544 u26 26) u42 42) u106 106),Z1787,Z1787⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6542 u40 40) u104 104),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3585,(R Z7724 u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z743 79),Z4908,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1958,Z5670,Z1958,Z1958⟩,⟨(R u49 Z2929 49),(R Z6978 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3765⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4108,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1274,(R Z5054 u120 120),Z1274,Z1274⟩,⟨(R Z2290 u106 106),(R (R (R Z5849 u42 42) u106 106) u126 126),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3175 u126 126),(R Z7255 u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1504,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1504,Z1504⟩,⟨(R Z2504 u104 104),(R Z6264 u83 83),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3394,(R (R Z7613 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,(R (R (R Z5568 u26 26) u42 42) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z761 15),(R Z4964 u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2015,(R Z5713 u96 96),Z2015,Z2015⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7017 u40 40) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4987,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2131 u106 106),(R (R Z5750 u96 96) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3042,(R (R Z7138 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z247,(R (R (R Z4341 u42 42) u87 87) u106 106),Z247,Z247⟩,⟨Z1345,Z5130,Z1345,Z1345⟩,⟨Z2347,Z6064,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R (R Z7332 u83 83) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4652 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1627 u24 24),(R (R Z5510 u26 26) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),Z6414,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z695,(R (R (R Z4842 u42 42) u72 72) u106 106),Z695,Z695⟩,⟨Z1900,(R Z5606 u96 96),Z1900,Z1900⟩,⟨(R Z2778 u22 22),(R Z6662 u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3680,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z35,(R Z3976 u72 72),Z35,Z35⟩,⟨(R u86 Z1057 86),(R (R Z5011 u96 96) u126 126),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2238,(R Z5785 u126 126),Z2238,Z2238⟩,⟨Z3084,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3084,Z3084⟩⟩,⟨⟨Z300,(R Z4398 u26 26),Z300,Z300⟩,⟨Z1401,(R Z5156 u126 126),Z1401,Z1401⟩,⟨Z2378,Z6128,Z2378,Z2378⟩,⟨(R u63 Z3266 63),(R Z7375 u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4680,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1735,(R (R Z5531 u26 26) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2575 113),(R Z6478 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3536,Z7701,Z3536,Z3536⟩⟩,⟨⟨Z719,(R (R (R Z4884 u42 42) u72 72) u106 106),Z719,Z719⟩,⟨Z1931,Z5648,Z1931,Z1931⟩,⟨Z2870,(R Z6907 u82 82),Z2870,Z2870⟩,⟨Z3742,(R (R Z7829 u40 40) u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4034 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1235,(R (R Z5036 u42 42) u106 106),Z1235,Z1235⟩,⟨(R Z2268 u42 42),(R (R (R Z5820 u42 42) u106 106) u120 120),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7239 u82 82),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4486 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1471,(R Z5192 u126 126),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R (R Z7472 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z604,(R Z4738 u72 72),Z604,Z604⟩,⟨Z1796,(R (R Z5550 u26 26) u126 126),Z1796,Z1796⟩,⟨(R Z2670 u20 20),(R Z6558 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3595,(R Z7731 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4914 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1968,(R Z5679 u126 126),Z1968,Z1968⟩,⟨(R u113 Z2946 113),Z6988,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4134 u26 26),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1285,(R (R (R Z5095 u42 42) u87 87) u106 106),Z1285,Z1285⟩,⟨(R Z2294 u106 106),Z5858,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3188,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3188,Z3188⟩⟩,⟨⟨Z459,(R Z4538 u96 96),Z459,Z459⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5455 u87 87) u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2511 49),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R (R Z7617 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4813 u26 26) u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1826,(R (R Z5576 u26 26) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2738 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R Z7760 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z765 15),(R Z4969 u26 26),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2025 u104 104),(R (R Z5722 u96 96) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2995,(R (R Z7021 u40 40) u104 104),Z2995,Z2995⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z4992,Z934,Z934⟩,⟨Z2189,Z5755,Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4348 u87 87),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1355,Z5136,Z1355,Z1355⟩,⟨Z2352,(R (R Z6075 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R (R (R Z7346 u40 40) u83 83) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4659 u42 42) u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1659,(R (R (R Z5514 u26 26) u42 42) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2542 49),Z6428,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z706,(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),Z706,Z706⟩,⟨Z1907,Z5615,Z1907,Z1907⟩,⟨(R (R Z2800 u120 120) u126 126),(R Z6690 u116 116),(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩,⟨Z3699,Z7813,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3996 u26 26) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5017,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2247,(R (R Z5796 u42 42) u106 106),Z2247,Z2247⟩,⟨Z3088,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4412 u26 26) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5171 u126 126),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2396 u106 106),(R (R Z6143 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3270 63),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z562,Z4704,Z562,Z562⟩,⟨Z1751,(R (R (R (R Z5535 u26 26) u42 42) u96 96) u106 106),Z1751,Z1751⟩,⟨(R u49 Z2596 49),Z6498,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3555,(R (R Z7712 u40 40) u104 104),Z3555,Z3555⟩⟩,⟨⟨Z723,(R (R (R (R Z4888 u42 42) u72 72) u106 106) u126 126),Z723,Z723⟩,⟨Z1941,(R Z5654 u96 96),Z1941,Z1941⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6924 u83 83),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3749,Z7835,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4040 u72 72) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1259 u26 26),(R (R (R Z5041 u42 42) u106 106) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2276,(R (R Z5841 u42 42) u106 106),Z2276,Z2276⟩,⟨(R u63 Z3127 63),(R (R Z7245 u82 82) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4500,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1491,(R (R Z5421 u26 26) u87 87),Z1491,Z1491⟩,⟨Z2477,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2477,Z2477⟩,⟨Z3328,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z618,(R (R (R Z4744 u42 42) u72 72) u106 106),Z618,Z618⟩,⟨Z1800,(R Z5555 u26 26),Z1800,Z1800⟩,⟨Z2700,(R (R Z6575 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3602,(R (R Z7741 u40 40) u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z751 79),Z4919,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1972 u104 104),(R (R (R Z5690 u42 42) u106 106) u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2955 113),Z6997,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4154,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1321,(R Z5105 u26 26),Z1321,Z1321⟩,⟨Z2313,(R (R Z5872 u120 120) u126 126),Z2313,Z2313⟩,⟨Z3195,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4564 u42 42) u106 106),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1532,(R (R Z5472 u87 87) u126 126),Z1532,Z1532⟩,⟨(R u49 Z2521 49),(R Z6292 u83 83),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3434,(R Z7639 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z671,(R (R Z4817 u26 26) u72 72),Z671,Z671⟩,⟨(R u68 Z1848 68),(R (R (R Z5585 u26 26) u120 120) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2745 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z7767 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z785 79),(R Z4973 u26 26),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2083,(R Z5730 u96 96),Z2083,Z2083⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z7043 u82 82),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3857,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4979,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2108 u42 42),(R (R (R Z5736 u42 42) u96 96) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3019 63),(R Z7107 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4174,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1337 u92 92),(R (R Z5114 u26 26) u126 126),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2329,Z5939,Z2329,Z2329⟩,⟨Z3200,(R Z7285 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z488,(R Z4618 u126 126),Z488,Z488⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5488 u42 42) u87 87) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z685,(R Z4828 u72 72),Z685,Z685⟩,⟨Z1873,(R Z5598 u96 96),Z1873,Z1873⟩,⟨Z2764,(R (R Z6646 u40 40) u104 104),Z2764,Z2764⟩,⟨Z3651,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5003 u96 96),Z1023,Z1023⟩,⟨Z2219,(R (R Z5770 u42 42) u106 106),Z2219,Z2219⟩,⟨(R u127 Z3063 127),(R (R Z7175 u82 82) u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4370 u26 26),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1366,(R Z5144 u96 96),Z1366,Z1366⟩,⟨Z2363,(R Z6090 u116 116),Z2363,Z2363⟩,⟨(R u127 Z3258 127),(R Z7354 u83 83),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4665 u42 42) u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5520 u26 26) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6464 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3506,(R (R Z7685 u92 92) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z712,(R (R (R Z4861 u42 42) u72 72) u106 106),Z712,Z712⟩,⟨Z1919,(R Z5631 u126 126),Z1919,Z1919⟩,⟨(R u63 Z2815 63),Z6710,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3716,(R (R Z7822 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4006 u72 72) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5025,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2252,(R (R (R Z5801 u42 42) u106 106) u126 126),Z2252,Z2252⟩,⟨Z3096,(R (R Z7232 u82 82) u92 92),Z3096,Z3096⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4444 u42 42) u106 106),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1452,(R (R (R Z5177 u42 42) u106 106) u126 126),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6158 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),Z7444,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z587 u4 4),(R Z4720 u126 126),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R Z1763 u106 106),(R (R (R Z5541 u26 26) u96 96) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2610 49),Z6530,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R (R Z7717 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4901 u72 72) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1955,(R Z5661 u96 96),Z1955,Z1955⟩,⟨(R u49 Z2920 49),(R Z6971 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4084,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1267,(R Z5051 u120 120),Z1267,Z1267⟩,⟨Z2287,(R (R (R Z5846 u42 42) u106 106) u126 126),Z2287,Z2287⟩,⟨(R u127 Z3164 127),(R Z7251 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4522 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1499,(R (R (R Z5430 u26 26) u87 87) u126 126),Z1499,Z1499⟩,⟨(R Z2501 u104 104),(R (R Z6248 u83 83) u92 92),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3380,(R (R Z7598 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4754 u26 26) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1813,(R (R Z5565 u26 26) u126 126),Z1813,Z1813⟩,⟨(R u49 Z2713 49),Z6616,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3616,(R (R Z7748 u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z758,(R Z4958 u87 87),Z758,Z758⟩,⟨Z1977,(R Z5707 u126 126),Z1977,Z1977⟩,⟨Z2966,Z7012,Z2966,Z2966⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4983,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2125,(R (R Z5747 u96 96) u120 120),Z2125,Z2125⟩,⟨(R u63 Z3030 63),Z7123,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4320 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,Z5125,Z1341,Z1341⟩,⟨Z2343,Z6050,Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z499,(R Z4638 u120 120),Z499,Z499⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5492 u42 42) u87 87) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z6406,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z691,(R (R Z4835 u72 72) u120 120),Z691,Z691⟩,⟨Z1894,(R Z5603 u96 96),Z1894,Z1894⟩,⟨(R Z2775 u22 22),(R (R Z6651 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3668,(R (R Z7797 u40 40) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1045 u22 22),(R Z5008 u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2235,Z5775,Z2235,Z2235⟩,⟨Z3075,(R (R Z7183 u82 82) u83 83),Z3075,Z3075⟩⟩,⟨⟨Z291,(R Z4386 u26 26),Z291,Z291⟩,⟨(R Z1390 u92 92),Z5151,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2370 u42 42),(R Z6104 u82 82),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3263 127),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4672 u42 42) u106 106) u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1712,(R (R (R Z5525 u26 26) u42 42) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2551 49),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3522,(R Z7694 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z716,(R (R (R Z4869 u42 42) u72 72) u106 106),Z716,Z716⟩,⟨Z1924,(R (R (R Z5637 u42 42) u106 106) u126 126),Z1924,Z1924⟩,⟨(R u127 Z2849 127),(R (R Z6894 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3735,(R (R Z7826 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4024 u42 42) u72 72) u106 106),Z88,Z88⟩,⟨Z1142,Z5032,Z1142,Z1142⟩,⟨Z2262,(R (R Z5817 u42 42) u106 106),Z2262,Z2262⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7236 u82 82) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R Z4468 u126 126),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1464,Z5188,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6183 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,(R (R Z7469 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z595,(R Z4733 u72 72),Z595,Z595⟩,⟨Z1788,(R Z5545 u26 26),Z1788,Z1788⟩,⟨Z2652,(R (R Z6543 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3589,Z7726,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z744 79),Z4909,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1959,(R Z5671 u126 126),Z1959,Z1959⟩,⟨(R u49 Z2932 49),(R (R Z6979 u92 92) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3767⟩⟩,⟨⟨⟨Z194,(R Z4112 u120 120),Z194,Z194⟩,⟨Z1277,(R Z5056 u126 126),Z1277,Z1277⟩,⟨(R Z2291 u106 106),(R (R (R Z5850 u42 42) u106 106) u120 120),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3182,(R Z7256 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,(R Z5441 u87 87),Z1510,Z1510⟩,⟨(R Z2505 u104 104),(R (R (R Z6265 u40 40) u83 83) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3395,(R (R Z7614 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z648 79),(R Z4764 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,(R (R (R (R Z5569 u26 26) u42 42) u106 106) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2731 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,(R (R Z7752 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z762 15),(R Z4966 u26 26),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2016,(R Z5715 u96 96),Z2016,Z2016⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7018 u40 40) u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4988 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2133 u106 106),(R (R (R Z5751 u96 96) u120 120) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z249,(R (R (R Z4342 u42 42) u87 87) u106 106),Z249,Z249⟩,⟨Z1349,(R (R Z5131 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2348,Z6066,Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4654 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1629,(R Z5511 u26 26),Z1629,Z1629⟩,⟨(R u113 Z2538 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R Z7662 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z702,(R (R Z4849 u72 72) u96 96),Z702,Z702⟩,⟨Z1901,(R (R Z5607 u96 96) u126 126),Z1901,Z1901⟩,⟨(R Z2779 u22 22),Z6670,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3683,(R (R Z7801 u40 40) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3978 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1058 86),Z5012,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2240,(R (R Z5787 u120 120) u126 126),Z2240,Z2240⟩,⟨Z3085,(R Z7197 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z302 15),(R Z4402 u26 26),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1404,(R (R Z5158 u42 42) u106 106),Z1404,Z1404⟩,⟨Z2383,Z6130,Z2383,Z2383⟩,⟨(R u63 Z3267 63),(R (R (R Z7378 u40 40) u83 83) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4690 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1736 u42 42),(R (R Z5532 u26 26) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6482 u92 92) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3542,(R Z7702 u116 116),Z3542,Z3542⟩⟩,⟨⟨Z720,(R (R (R Z4885 u42 42) u72 72) u106 106),Z720,Z720⟩,⟨Z1932,(R Z5650 u120 120),Z1932,Z1932⟩,⟨(R Z2881 u24 24),(R (R (R Z6910 u40 40) u82 82) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3745,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4036 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1247,(R (R Z5038 u42 42) u106 106),Z1247,Z1247⟩,⟨Z2273,(R (R Z5821 u42 42) u106 106),Z2273,Z2273⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R (R Z7241 u40 40) u82 82) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4488 u42 42) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1478,(R (R Z5418 u26 26) u87 87),Z1478,Z1478⟩,⟨Z2454,(R Z6196 u82 82),Z2454,Z2454⟩,⟨Z3325,(R (R Z7473 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z606 68),(R (R Z4740 u72 72) u96 96),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1797,(R Z5551 u26 26),Z1797,Z1797⟩,⟨(R Z2671 u20 20),(R Z6559 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3596,Z7733,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z748 79),Z4915,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1969,(R Z5686 u126 126),Z1969,Z1969⟩,⟨(R u113 Z2947 113),Z6993,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4138,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1286,(R Z5102 u26 26),Z1286,Z1286⟩,⟨Z2295,Z5864,Z2295,Z2295⟩,⟨Z3190,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3190,Z3190⟩⟩,⟨⟨Z460,(R (R Z4542 u96 96) u120 120),Z460,Z460⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2514 49),(R Z6272 u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,(R Z7633 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4814 u26 26) u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1832,(R (R Z5580 u26 26) u126 126),Z1832,Z1832⟩,⟨(R u113 Z2739 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,Z7761,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z766 15),(R Z4970 u26 26),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2027 u104 104),(R Z5723 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3006,Z7027,Z3006,Z3006⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R (R Z4995 u42 42) u106 106),Z935,Z935⟩,⟨Z2191,Z5757,Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4356 u87 87),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1356,(R Z5138 u96 96),Z1356,Z1356⟩,⟨Z2356,(R (R Z6076 u40 40) u104 104),Z2356,Z2356⟩,⟨(R u127 Z3254 127),(R Z7348 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R (R Z4660 u42 42) u106 106),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5515 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z6434,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z707,(R (R Z4855 u72 72) u96 96),Z707,Z707⟩,⟨Z1911,(R (R Z5618 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2806,Z6694,Z2806,Z2806⟩,⟨Z3701,(R (R Z7818 u40 40) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5019,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2248,(R (R Z5797 u42 42) u106 106),Z2248,Z2248⟩,⟨Z3091,(R Z7222 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4418 u26 26) u126 126),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1417 u26 26),(R (R Z5173 u42 42) u106 106),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z6144 u40 40) u104 104),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u63 Z3271 63),(R (R (R Z7382 u40 40) u83 83) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z565,(R Z4706 u126 126),Z565,Z565⟩,⟨(R Z1759 u106 106),(R (R Z5536 u26 26) u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2597 49),(R (R Z6506 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3557,(R (R Z7713 u40 40) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z726 15),(R Z4890 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1942,(R Z5655 u96 96),Z1942,Z1942⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6925 u40 40) u83 83) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3756,(R Z7852 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4046 u72 72) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1260 u26 26),Z5043,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2277,(R (R (R Z5842 u42 42) u106 106) u126 126),Z2277,Z2277⟩,⟨(R u63 Z3128 63),(R Z7246 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4502 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1494,(R (R Z5422 u26 26) u87 87),Z1494,Z1494⟩,⟨(R Z2478 u40 40),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3372,Z7578,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z621 15),(R Z4745 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,(R (R Z5556 u26 26) u120 120),Z1808,Z1808⟩,⟨(R u49 Z2701 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3604,Z7743,Z3604,Z3604⟩⟩,⟨⟨(R u79 Z752 79),(R Z4920 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1973 u104 104),(R (R Z5691 u42 42) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2956 113),Z6999,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4162 u42 42) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1324,(R Z5106 u26 26),Z1324,Z1324⟩,⟨Z2318,Z5879,Z2318,Z2318⟩,⟨Z3196,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4576,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u86 Z1534 86),(R (R (R Z5474 u42 42) u87 87) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2524 49),(R Z6302 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R (R Z7640 u92 92) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z676,(R (R (R (R Z4819 u26 26) u42 42) u72 72) u106 106),Z676,Z676⟩,⟨(R u68 Z1853 68),(R Z5587 u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2750,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2750,Z2750⟩,⟨Z3644,(R (R Z7769 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z788 79),(R Z4975 u26 26),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2095,(R (R Z5731 u96 96) u126 126),Z2095,Z2095⟩,⟨(R Z3015 u106 106),(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4980 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2109,(R (R (R (R Z5737 u42 42) u96 96) u106 106) u126 126),Z2109,Z2109⟩,⟨(R u63 Z3023 63),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4178 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5116 u96 96),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨Z3201,(R Z7286 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z491,(R (R Z4624 u42 42) u106 106),Z491,Z491⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5489 u42 42) u87 87) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z6324 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R Z7647 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z688,(R Z4830 u72 72),Z688,Z688⟩,⟨Z1879,(R Z5599 u96 96),Z1879,Z1879⟩,⟨Z2765,(R (R Z6647 u40 40) u104 104),Z2765,Z2765⟩,⟨Z3654,(R (R Z7780 u40 40) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,(R Z5004 u96 96),Z1037,Z1037⟩,⟨Z2229,(R (R (R Z5771 u42 42) u106 106) u120 120),Z2229,Z2229⟩,⟨Z3071,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z282,(R Z4374 u26 26),Z282,Z282⟩,⟨Z1383,(R (R Z5145 u96 96) u120 120),Z1383,Z1383⟩,⟨Z2364,Z6094,Z2364,Z2364⟩,⟨(R u127 Z3259 127),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4667 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5521 u26 26) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R (R (R Z6465 u40 40) u92 92) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R (R Z7690 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z713,(R Z4864 u72 72),Z713,Z713⟩,⟨Z1920,(R (R Z5634 u42 42) u106 106),Z1920,Z1920⟩,⟨(R u63 Z2824 63),(R Z6884 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3719,(R (R Z7823 u40 40) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1122 86),Z5027,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2259,Z5803,Z2259,Z2259⟩,⟨Z3100,(R (R Z7233 u82 82) u92 92),Z3100,Z3100⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4456,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1455,Z5181,Z1455,Z1455⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6162,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R Z7446 u40 40) u104 104),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z588,(R Z4724 u120 120),Z588,Z588⟩,⟨Z1770,(R Z5542 u26 26),Z1770,Z1770⟩,⟨(R u113 Z2632 113),Z6540,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3581,Z7719,Z3581,Z3581⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4903 u72 72) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1956,(R (R Z5665 u42 42) u106 106),Z1956,Z1956⟩,⟨(R u49 Z2921 49),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4092,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1268,Z5052,Z1268,Z1268⟩,⟨Z2288,(R (R (R Z5847 u42 42) u106 106) u120 120),Z2288,Z2288⟩,⟨(R u127 Z3165 127),(R Z7252 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4525 u42 42) u96 96) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R (R Z5432 u87 87) u96 96),Z1500,Z1500⟩,⟨(R Z2502 u104 104),(R Z6251 u83 83),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3392,(R (R Z7605 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4757 u72 72) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1814,(R (R (R Z5566 u26 26) u42 42) u106 106),Z1814,Z1814⟩,⟨(R u49 Z2718 49),Z6622,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3617,(R (R Z7749 u40 40) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2001 u40 40),(R Z5708 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2976,Z7014,Z2976,Z2976⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4984 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2128,(R Z5748 u96 96),Z2128,Z2128⟩,⟨(R u63 Z3031 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4332 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,Z5128,Z1343,Z1343⟩,⟨Z2344,(R Z6054 u92 92),Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R Z7292 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z502,(R Z4640 u120 120),Z502,Z502⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R (R Z5493 u42 42) u87 87) u106 106) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6407,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3464,(R Z7655 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z692,(R Z4836 u72 72),Z692,Z692⟩,⟨Z1896,(R Z5604 u96 96),Z1896,Z1896⟩,⟨(R Z2776 u22 22),(R (R Z6652 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3670,(R (R Z7798 u40 40) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3931 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),(R (R Z5009 u96 96) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2236,Z5777,Z2236,Z2236⟩,⟨Z3079,(R (R Z7190 u82 82) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u86 Z293 86),(R Z4390 u26 26),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5153,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2372,(R Z6122 u92 92),Z2372,Z2372⟩,⟨Z3264,(R Z7365 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z545 79),Z4674,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1733 u42 42),(R Z5528 u26 26),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2572 113),(R Z6470 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3524,Z7695,Z3524,Z3524⟩⟩,⟨⟨Z717,(R (R (R Z4876 u42 42) u72 72) u106 106),Z717,Z717⟩,⟨Z1929,Z5645,Z1929,Z1929⟩,⟨(R (R Z2855 u87 87) u120 120),Z6896,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3739,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4028 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1153 u24 24),Z5034,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2263 u42 42),(R (R Z5818 u42 42) u106 106),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3120 u92 92),(R (R Z7237 u82 82) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4470 u96 96),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1465,(R Z5189 u126 126),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6186 u82 82) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R (R Z7470 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u68 Z600 68),(R (R Z4736 u72 72) u87 87),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨Z1789,(R Z5547 u26 26),Z1789,Z1789⟩,⟨Z2664,(R (R Z6544 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3591,(R Z7727 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z745 79),(R Z4910 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1960,(R (R Z5673 u42 42) u106 106),Z1960,Z1960⟩,⟨(R u113 Z2940 113),(R (R Z6985 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4116,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1282,(R (R Z5088 u26 26) u87 87),Z1282,Z1282⟩,⟨(R Z2292 u106 106),(R (R (R (R Z5851 u42 42) u106 106) u120 120) u126 126),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3184,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z452 65),(R Z4530 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1516,(R Z5446 u87 87),Z1516,Z1516⟩,⟨(R u49 Z2509 49),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z656 79),(R Z4766 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1820,(R (R (R Z5570 u26 26) u42 42) u106 106),Z1820,Z1820⟩,⟨(R u113 Z2732 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,(R (R Z7753 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z763 15),(R Z4967 u26 26),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2019,(R (R Z5716 u96 96) u126 126),Z2019,Z2019⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R (R Z7019 u40 40) u104 104) u116 116),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4990 u126 126),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2134 u106 106),(R (R Z5752 u96 96) u126 126),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z258,(R (R (R Z4343 u42 42) u87 87) u106 106),Z258,Z258⟩,⟨Z1350,Z5134,Z1350,Z1350⟩,⟨Z2350,Z6070,Z2350,Z2350⟩,⟨(R u127 Z3251 127),(R Z7343 u83 83),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4656 u42 42) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1630 u24 24),(R Z5512 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z703,(R (R Z4850 u72 72) u96 96),Z703,Z703⟩,⟨Z1905,(R (R Z5610 u42 42) u106 106),Z1905,Z1905⟩,⟨(R u86 Z2789 86),(R Z6678 u116 116),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3686,(R (R Z7802 u40 40) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3992 u72 72) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1059 86),(R (R Z5014 u42 42) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2241,(R Z5788 u126 126),Z2241,Z2241⟩,⟨Z3086,(R (R Z7215 u82 82) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z305 15),(R Z4408 u26 26),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1413,Z5163,Z1413,Z1413⟩,⟨Z2389,Z6140,Z2389,Z2389⟩,⟨(R u63 Z3268 63),(R (R (R Z7379 u40 40) u83 83) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4696,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1737 u42 42),(R (R Z5533 u26 26) u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2594,(R Z6490 u92 92),Z2594,Z2594⟩,⟨Z3543,(R (R Z7705 u40 40) u104 104),Z3543,Z3543⟩⟩,⟨⟨Z721,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z721,Z721⟩,⟨Z1933,(R Z5652 u126 126),Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6912 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3746,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4038 u72 72) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1256 u26 26),(R (R (R Z5039 u42 42) u106 106) u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2274,(R (R Z5839 u42 42) u106 106),Z2274,Z2274⟩,⟨Z3124,(R Z7243 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4494,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1479,(R (R Z5419 u26 26) u87 87),Z1479,Z1479⟩,⟨(R Z2475 u40 40),(R Z6204 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3326,Z7479,Z3326,Z3326⟩⟩,⟨⟨(R u68 Z609 68),(R Z4741 u72 72),(R u68 Z609 68),(R u68 Z609 68)⟩,⟨Z1798,(R (R (R Z5552 u26 26) u42 42) u106 106),Z1798,Z1798⟩,⟨(R Z2672 u20 20),Z6564,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3598,(R (R Z7734 u40 40) u104 104),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z749 79),Z4916,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1970,(R (R Z5688 u42 42) u106 106),Z1970,Z1970⟩,⟨(R u113 Z2952 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4142,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1287,(R Z5103 u26 26),Z1287,Z1287⟩,⟨Z2300,(R Z5868 u126 126),Z2300,Z2300⟩,⟨Z3192,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R Z480 u26 26),(R Z4546 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5462 u87 87) u96 96),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2515 49),(R Z6276 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1844 u4 4) u40 40),(R (R Z5581 u26 26) u120 120),(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u113 Z2743 113),(R (R Z6638 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,Z7764,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z767 15),(R Z4971 u26 26),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2028 u104 104),(R (R Z5724 u96 96) u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3012 u106 106) u126 126),Z7029,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z937,Z5000,Z937,Z937⟩,⟨Z2212,Z5759,Z2212,Z2212⟩,⟨(R u127 Z3057 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4360 u87 87) u120 120),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1357,(R Z5139 u96 96),Z1357,Z1357⟩,⟨Z2357,Z6078,Z2357,Z2357⟩,⟨(R u127 Z3255 127),(R Z7349 u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5517 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6438 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z708,(R (R (R Z4856 u72 72) u96 96) u120 120),Z708,Z708⟩,⟨Z1912,Z5623,Z1912,Z1912⟩,⟨(R u63 Z2808 63),Z6698,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3703,(R (R Z7819 u40 40) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4000 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5020 u126 126),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2249,(R (R Z5798 u42 42) u106 106),Z2249,Z2249⟩,⟨Z3092,(R (R Z7227 u82 82) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z320 15),Z4422,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5174 u42 42) u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2398 u126 126),Z6148,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u63 Z3272 63),(R (R Z7389 u83 83) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z568,(R Z4712 u120 120),Z568,Z568⟩,⟨(R Z1760 u106 106),(R (R Z5538 u26 26) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2598 49),(R (R Z6507 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3559,(R (R Z7714 u40 40) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z728 15),(R Z4892 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1943,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1943,Z1943⟩,⟨Z2912,(R Z6930 u83 83),Z2912,Z2912⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4048 u72 72) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1262,Z5045,Z1262,Z1262⟩,⟨Z2278,(R (R Z5843 u42 42) u106 106),Z2278,Z2278⟩,⟨(R u63 Z3140 63),(R Z7248 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4510 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1495,(R (R Z5423 u26 26) u87 87),Z1495,Z1495⟩,⟨(R Z2479 u40 40),(R Z6218 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3375,Z7584,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z622 15),(R Z4747 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,(R (R Z5558 u26 26) u126 126),Z1809,Z1809⟩,⟨(R u49 Z2705 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3613,Z7744,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4952 u26 26) u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1974 u104 104),(R (R (R Z5692 u42 42) u106 106) u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4164 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,(R (R (R Z5108 u26 26) u42 42) u106 106),Z1333,Z1333⟩,⟨Z2319,Z5883,Z2319,Z2319⟩,⟨Z3197,(R Z7278 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4584,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u86 Z1543 86),(R (R (R Z5481 u42 42) u87 87) u106 106),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3439,(R Z7641 u92 92),Z3439,Z3439⟩⟩,⟨⟨Z677,(R (R Z4822 u26 26) u72 72),Z677,Z677⟩,⟨(R u68 Z1859 68),Z5588,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2753,Z2753⟩,⟨Z3645,(R (R Z7776 u40 40) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4976 u26 26) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2104 u42 42),(R (R (R Z5732 u42 42) u96 96) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z7048 u82 82),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32571 ok32571)
