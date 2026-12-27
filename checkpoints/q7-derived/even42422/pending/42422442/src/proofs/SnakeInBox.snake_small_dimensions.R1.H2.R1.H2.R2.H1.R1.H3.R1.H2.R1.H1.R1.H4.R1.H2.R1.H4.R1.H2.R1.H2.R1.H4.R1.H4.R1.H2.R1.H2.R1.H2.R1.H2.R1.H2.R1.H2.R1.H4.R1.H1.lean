import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s37060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 57349) (lf 57349)) (node (lf 84122774184073) (lf 918841537910636588) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719529) (lf 8265060173910305767468) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038939215052822) (lf 7969930263337716285448) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 13356032135) (lf 3506485) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 1008923970718318659) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564831) (lf 85221278859272) (lf 1564831) (lf 1564831)) (node (lf 6510338079) (lf 1153035863883120662) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 8560118005452542083208) (lf 864778000074522648) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877828) (lf 13288824902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 134155988795496) (lf 7047274535) (lf 7047274535))) (node (node (lf 10182836929063844724740) (lf 1134990677303123992) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 864786796570329118) (lf 1482805) (lf 1482805)) (node (lf 13624729743) (lf 114359612063824) (lf 13624729743) (lf 13624729743)) (node (lf 8389566579) (lf 1153051261475323992) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1204363) (lf 3195149) (lf 1204363) (lf 1204363)) (node (lf 253979) (lf 918841538044854318) (lf 253979) (lf 253979)) (node (lf 516147) (lf 1008911881324986414) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 9396142092) (lf 5973401673) (lf 5973401673))) (node (node (lf 92919001325703) (lf 3195205) (lf 92919001325703) (lf 92919001325703)) (node (lf 88859811120685952352403462) (lf 9297861653864642740240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 1044920335097200652) (lf 1613893) (lf 1613893)) (node (lf 123709823844560) (lf 118758396592166) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 87420906365067) (lf 3391869) (lf 87420906365067) (lf 87420906365067)) (node (lf 7315234829) (lf 7379517368183718068248) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906181) (lf 882795697320525860) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257833) (lf 1153012775078117412) (lf 15638257833) (lf 15638257833))) (node (node (lf 12147925125) (lf 918820090991370268) (lf 12147925125) (lf 12147925125)) (node (lf 134702859460757) (lf 8265060166213724373022) (lf 134702859460757) (lf 134702859460757)) (node (lf 1712333) (lf 5534662808028219293704) (lf 1712333) (lf 1712333)) (lf 16577781943))) (node (node (node (lf 4630814725) (lf 3375389) (lf 4630814725) (lf 4630814725)) (node (lf 10551816850382935736334) (lf 105565331415094) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 855787295240175770) (lf 9298122882434240004148) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761939) (lf 129751902421006) (lf 761939) (lf 761939))) (node (node (lf 7379454317793297612932) (lf 3211601) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833174565) (lf 864785696119160848) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 1044920335231418382) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892547) (lf 17181376568) (lf 1892547) (lf 1892547))) (node (node (lf 9346855575561) (lf 819744752043212816) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 6346436651858344083484) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1044926383417786406) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 1153040263003439142) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171548823) (lf 918823944785068062) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 8264952085320225423400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 127552476479496) (lf 1728659) (lf 1728659)) (lf 1024123))) (node (node (node (lf 4764803079) (lf 3309861) (lf 4764803079) (lf 4764803079)) (node (lf 1368227) (lf 123158188548192) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 1135024766727454806) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 129752305074196) (lf 8389402717) (lf 8389402717))) (node (node (lf 42333143932933) (lf 3440993) (lf 42333143932933) (lf 42333143932933)) (node (lf 7046897705) (lf 864791193677381648) (lf 7046897705) (lf 7046897705)) (node (lf 48933703852103) (lf 140747891441684) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 135253218738246) (lf 6778560549) (lf 6778560549))) (node (node (lf 936828446616682632) (lf 878296495538143256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3154485265) (lf 900825489059938332) (lf 3154485265) (lf 3154485265)) (node (lf 121510062301381) (lf 107762542297156) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248919785) (lf 8707836088069808390212) (lf 17248919785) (lf 17248919785))) (node (node (lf 7896026205551422750854) (lf 918841537642201128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 7527055302971760164908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443482261) (lf 8560036922513145774088) (lf 16443482261) (lf 16443482261)) (lf 2097398)))) (node (node (node (node (lf 548871) (lf 3326211) (lf 548871) (lf 548871)) (node (lf 119309428007063) (lf 1008913530458210348) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288703129) (lf 7379508373079091216430) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415255) (lf 78074720927756) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 40133852274697) (lf 3506487) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113757855906) (lf 6198790635077291409424) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922748) (lf 698136016963354636) (lf 140750441922748) (lf 140750441922748)) (node (lf 53332555800657) (lf 108862657576996) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 6346382602072256233604) (lf 3342703) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154485291) (lf 7895963151853741735960) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 14496522328) (lf 119310502125765) (lf 119310502125765)) (node (lf 6912794663) (lf 134156257230956) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626131) (lf 774708756574732316) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 7379508364282998194206) (lf 64325255864341) (lf 64325255864341)) (node (lf 13960265870) (lf 1044953871208480856) (lf 13960265870) (lf 13960265870)) (lf 16443662517))) (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 1269899) (lf 1008913530592428078) (lf 1269899) (lf 1269899)) (node (lf 417819) (lf 864791196093300788) (lf 417819) (lf 417819)) (node (lf 53332287234073) (lf 7674584201973245181964) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92918464454789) (lf 3342661) (lf 92918464454789) (lf 92918464454789)) (node (lf 100616656707719) (lf 7526983229984559317008) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940559313576148996) (lf 1107970729880502284) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876645) (lf 134151559610406) (lf 876645) (lf 876645))) (node (node (lf 96216999387271) (lf 3506557) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739125925) (lf 1008911879848591384) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 1044925281758674980) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 7969885242734605287460) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 30238650343447) (lf 1008913529384468508) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 7379472340983537303592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843409) (lf 8559928836122088685576) (lf 1843409) (lf 1843409)) (lf 7986913385))) (node (node (node (lf 13221568645) (lf 3490077) (lf 13221568645) (lf 13221568645)) (node (lf 86441664369572064459407374) (lf 1008906378532118582) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 1008911881861857334) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 17181032462) (lf 680011) (lf 680011))) (node (node (lf 1006739467) (lf 3408215) (lf 1006739467) (lf 1006739467)) (node (lf 2751782921) (lf 8264916043329066860560) (lf 2751782921) (lf 2751782921)) (node (lf 15503794375) (lf 140747891392526) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 127556503011396) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898505) (lf 918813493921603600) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449468967) (lf 864785696924467228) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162629) (lf 882806692436803640) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 7969930289725995352120) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985488019) (lf 963857187447791646) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 918839888374759464) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443449555) (lf 17180983304) (lf 16443449555) (lf 16443449555)) (lf 14020088513050675216444))) (node (node (node (lf 2617434119) (lf 3227943) (lf 2617434119) (lf 2617434119)) (node (lf 29140078370853) (lf 138551351017539) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 698134917183275016) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 17181081620) (lf 8389369885) (lf 8389369885))) (node (node (lf 86321394720907) (lf 3539297) (lf 86321394720907) (lf 86321394720907)) (node (lf 92919941079177) (lf 900825488254631952) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 882790749182656534) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 129756331606096) (lf 15638241445) (lf 15638241445))) (node (node (lf 1543675923) (lf 819738699561877528) (lf 1543675923) (lf 1543675923)) (node (lf 1369119578441187344) (lf 1135012669683630108) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 130306155323533) (lf 936857584546742342) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753327947984) (lf 8560226107782356140102) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 48929945346069) (lf 783720896249823267) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655861) (lf 7379508371979579588652) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854691476) (lf 7674674271766769500168) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2015422)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 119309428007049) (lf 105564793585699) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845495992488) (lf 9297969756748374245422) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 972895731106496662) (lf 91268860657676) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 79791760533807327459983364) (lf 3391803) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 7895891089861657165840) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 9396248588) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 129753378816036) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452171) (lf 7379472332187444281368) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 1269870) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 2097262) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339658901) (lf 810737553593761820) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 7527091324072197799966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535388905489) (lf 1062977065811017832) (lf 44535388905489) (lf 44535388905489)) (lf 16443547829))) (node (node (node (lf 1409359877) (lf 3195157) (lf 1409359877) (lf 1409359877)) (node (lf 85837127663780156267462668) (lf 107215270084660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 918839889180065844) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 90169483231246) (lf 14564384969) (lf 14564384969))) (node (node (lf 110512261111941) (lf 3293511) (lf 110512261111941) (lf 110512261111941)) (node (lf 127005875364007) (lf 6420223621556246741008) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 10403037198) (lf 15369576645) (lf 15369576645)) (node (lf 843843) (lf 108863999754296) (lf 843843) (lf 843843))) (node (node (lf 11745239183) (lf 123158389325859) (lf 11745239183) (lf 11745239183)) (node (lf 130303739076749) (lf 8265042148516679974936) (lf 130303739076749) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 1107975678689460260) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 129758144315562) (lf 7231952430489609371686) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 30238650327059) (lf 774706001822973982) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 6715398561528040243240) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 6124985639985762959368) (lf 15101206733) (lf 15101206733)) (lf 7852597337))) (node (node (node (lf 11074183301) (lf 3440927) (lf 11074183301) (lf 11074183301)) (node (lf 104464276209814) (lf 109964049014856) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953559221) (lf 918844288031883336) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 1098956382189502478) (lf 1810635) (lf 1810635))) (node (node (lf 11476787339) (lf 3539287) (lf 11476787339) (lf 11476787339)) (node (lf 57727112241161) (lf 7379481334988652527632) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036103) (lf 747682760227078164) (lf 14430036103) (lf 14430036103)) (node (lf 7315726437) (lf 135253084520516) (lf 7315726437) (lf 7315726437))) (node (node (lf 5435957261) (lf 1134986279256612880) (lf 5435957261) (lf 5435957261)) (node (lf 96218744414351) (lf 8264916049926136627228) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 101165472530488) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 7674737355146901635140) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118208171532423) (lf 1134993975838007326) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418967) (lf 7527172394363048755240) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832836805) (lf 8560027915313891016712) (lf 14832836805) (lf 14832836805)) (lf 141304224719037))) (node (node (node (lf 10134560903) (lf 3457325) (lf 10134560903) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 1008916274136809539) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 747682759421771784) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 101165136543766) (lf 15101304989) (lf 15101304989))) (node (node (lf 112710479093899) (lf 3211625) (lf 112710479093899) (lf 112710479093899)) (node (lf 128104447402121) (lf 1135012668878323728) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 85222218383382) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 127557845188696) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 900803493190197272) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 8265060165114212745244) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1062958374113345606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17181769936) (lf 8560262142076933308496) (lf 17181769936) (lf 17181769936))) (node (node (lf 31337759285257) (lf 810742501865848876) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 900825490133680172) (lf 31339638497305) (lf 31339638497305)) (node (lf 1761367) (lf 7674728314962298044424) (lf 1761367) (lf 1761367)) (lf 2105569)))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 1138823) (lf 1138823)) (node (lf 7969822186296669536392) (lf 900827139535339566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845361676440) (lf 8264961095818015064110) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1777753) (lf 114358605185036) (lf 1777753) (lf 1777753))) (node (node (lf 79791760605869320014209028) (lf 3522875) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88858040197222780681601030) (lf 6420169578360718196752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 882790748511567884) (lf 1614019) (lf 1614019)) (node (lf 141302345474265) (lf 101166210285606) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 81604190059559036492267526) (lf 3539321) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3020251173) (lf 864786796167675928) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147913) (lf 2097275) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 6789149506826970382372) (lf 1908841) (lf 1908841))) (node (node (lf 12147957909) (lf 105563585798172) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447589) (lf 1008911880251244574) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513254010118275088) (lf 134150821412974) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 16577880279))) (node (node (node (lf 2483134469) (lf 3408153) (lf 2483134469) (lf 2483134469)) (node (lf 990895282651873428) (lf 1008905279020490804) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 7527172400960118521908) (lf 1564827) (lf 1564827)) (node (lf 15101272217) (lf 108861181181966) (lf 15101272217) (lf 15101272217))) (node (node (lf 110512261243017) (lf 3375437) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 7895963147455695224848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369543813) (lf 882790748645785614) (lf 15369543813) (lf 15369543813)) (node (lf 1876163) (lf 129754720993336) (lf 1876163) (lf 1876163))) (node (node (lf 11745222791) (lf 756694357259911184) (lf 11745222791) (lf 11745222791)) (node (lf 1062944631225090188) (lf 864778000342958108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443753096) (lf 891803996086911014) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429720636300764741676) (lf 7969930279830390702118) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615582834835) (lf 105563720015902) (lf 100615582834835) (lf 100615582834835)) (node (lf 93694038668630720082395158) (lf 7895990182247599030312) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206673) (lf 107761266884616) (lf 15101206673) (lf 15101206673)) (lf 1693418338862825528))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 112163071557699) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 963882483328925772) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 101165002326036) (lf 1663131) (lf 1663131))) (node (node (lf 42333143932939) (lf 3539291) (lf 42333143932939) (lf 42333143932939)) (node (lf 31338833158153) (lf 9297942718657935556624) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 936833944576983060) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 127556637229126) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059469) (lf 711652308504789016) (lf 114908697059469) (lf 114908697059469)) (node (lf 96218677297294) (lf 864790094971043868) (lf 96218677297294) (lf 96218677297294)) (node (lf 100344827939109294114897932) (lf 972885282054144068) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 201218077835366) (lf 7969930296323065118788) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 7895918115861830975622) (lf 810740302842593320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 9298077839840896450600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564237461) (lf 7231871349203642138632) (lf 14564237461) (lf 14564237461)) (lf 1153060609204125884))) (node (node (node (lf 11208351879) (lf 3309873) (lf 11208351879) (lf 11208351879)) (node (lf 95119098552453) (lf 1008918477656555596) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 936833943771676680) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 127553416003606) (lf 16980353229) (lf 16980353229))) (node (node (lf 112709673787525) (lf 3195245) (lf 112709673787525) (lf 112709673787525)) (node (lf 128105521160329) (lf 6198808653873847435288) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333810761) (lf 12349300792) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 135254426697816) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465171) (lf 963853888912908312) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 7527028273677414498334) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 140750776918086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 1153040265822011472) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573011789929414664) (lf 105564659540012) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11511025036863824265240) (lf 1135012670757371948) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 65426780905495) (lf 7674737322161552801800) (lf 65426780905495) (lf 65426780905495)) (lf 17249050817))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 101715094462613) (lf 963864889196724268) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 9298167914032467279916) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441748167) (lf 8560226073697495678984) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 1135024762163740739) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 1098963530357309448) (lf 141300197728441) (lf 141300197728441)) (node (lf 6376054815) (lf 91270471270436) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936279962468488) (lf 864783497632743448) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135164195684672269221896) (lf 13288562758) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 135255500439656) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321931657363) (lf 734173611149213724) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 7379481342685233922078) (lf 64324987412517) (lf 64324987412517)) (node (lf 13960298694) (lf 1098992668690514000) (lf 13960298694) (lf 13960298694)) (node (lf 8389566565) (lf 140751984771160) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335435) (lf 3244301) (lf 1335435) (lf 1335435)) (node (lf 1286299) (lf 963865988708352046) (lf 1286299) (lf 1286299)) (node (lf 516123) (lf 1135012670891589678) (lf 516123) (lf 516123)) (node (lf 48934106505241) (lf 134149814779916) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 110511187370119) (lf 3227973) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059377319) (lf 6346391609265000529936) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940561512800755778) (lf 1062934733606715404) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 140752589652184) (lf 127554489745446) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 96216999387275) (lf 3416479) (lf 96216999387275) (lf 96216999387275)) (node (lf 59926403915789) (lf 900825488791502872) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 891802896575283236) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 8560118002699601379364) (lf 15638241481) (lf 15638241481))) (node (node (lf 6641530511650192507012) (lf 963859940924637212) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 9298077834343338311710) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432081) (lf 78074452492296) (lf 14027432081) (lf 14027432081)) (lf 16577650871))) (node (node (node (lf 9463472261) (lf 3391773) (lf 9463472261) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 105565330628662) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 900825490804768822) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 9530359822) (lf 761931) (lf 761931))) (node (node (lf 7379454317793767399558) (lf 3244369) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 7379472327789397770256) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 1062934733740933134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 108864805060676) (lf 1892515) (lf 1892515))) (node (node (lf 1140973581) (lf 105564056190992) (lf 1140973581) (lf 1140973581)) (node (lf 3154468903) (lf 864783497901178908) (lf 3154468903) (lf 3154468903)) (node (lf 1925323) (lf 1062940781927301158) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 1153055656166457382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615582834823) (lf 918821190502998046) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 864791195287994408) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 129751499767816) (lf 16309215443) (lf 16309215443)) (lf 2072701))) (node (node (node (lf 1543626759) (lf 3326245) (lf 1543626759) (lf 1543626759)) (node (lf 1400995) (lf 123158187999299) (lf 1400995) (lf 1400995)) (node (lf 16980091037) (lf 1135030264285593696) (lf 16980091037) (lf 16980091037)) (node (lf 6510321693) (lf 9933013012) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217805837) (lf 3473761) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766601) (lf 7379517363785671557136) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874311) (lf 10403102742) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 17181491270) (lf 15906709733) (lf 15906709733))) (node (node (lf 114358941237388) (lf 810737553325326360) (lf 114358941237388) (lf 114358941237388)) (node (lf 3154452497) (lf 918839887569453084) (lf 3154452497) (lf 3154452497)) (node (lf 130306155323589) (lf 1098986071620747332) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906709713) (lf 972885279034245188) (lf 15906709713) (lf 15906709713))) (node (node (lf 1253401) (lf 963862690173468712) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 16443285653) (lf 9002758780282980319240) (lf 16443285653) (lf 16443285653)) (lf 17181884606)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 101715094446217) (lf 1135001675037114412) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973658265) (lf 7527082325669036064814) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116164807) (lf 81373255860236) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 40134926016521) (lf 3522871) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412490009117514285188) (lf 6641512492847125954576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 698139315498287116) (lf 140750441922744) (lf 140750441922744)) (node (lf 12986944728738600517712) (lf 114360215797796) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745468587) (lf 8264898033328603856920) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 15570526312) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 135255768875116) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537312403) (lf 878296495806578716) (lf 10537312403) (lf 10537312403)) (node (lf 64324987297813) (lf 7527082316872943042590) (lf 64324987297813) (lf 64324987297813)) (node (lf 13557612686) (lf 118757658574936) (lf 13557612686) (lf 13557612686)) (lf 16980549861))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1286173) (lf 1135002774548742190) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 7527091336166825705524) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288921) (lf 9002749775282748817420) (lf 6510288921) (lf 6510288921))) (node (node (lf 110510650499205) (lf 3162439) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875314855) (lf 8264852992934283558928) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940561512599404548) (lf 140747891376140) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 827459) (lf 135251071254566) (lf 827459) (lf 827459))) (node (node (lf 9731956871) (lf 3539325) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125901) (lf 1135012669415194648) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 1062939682415673380) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 8560262117887677497380) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836387863) (lf 1134996726765027356) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 7527046293573482151976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206673) (lf 9076437670186895654920) (lf 15101206673) (lf 15101206673)) (lf 7986815065))) (node (node (node (lf 10000375941) (lf 3522845) (lf 10000375941) (lf 10000375941)) (node (lf 105014031999119) (lf 1008913531129298998) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 1135012671428460598) (lf 4094009373) (lf 4094009373)) (node (lf 1007699) (lf 8560036925811680657422) (lf 1007699) (lf 1007699))) (node (node (lf 9597722763) (lf 3424599) (lf 9597722763) (lf 9597722763)) (node (lf 7046766631) (lf 6641611572038928285712) (lf 7046766631) (lf 7046766631)) (node (lf 13490512007) (lf 698140415546802196) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 129755526299716) (lf 1990851) (lf 1990851))) (node (node (lf 5435957263) (lf 918841536031588368) (lf 5435957263) (lf 5435957263)) (node (lf 7449468943) (lf 7379472334386467536924) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 891813891691561016) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 8560226100085774745656) (lf 16980484301) (lf 16980484301))) (node (node (lf 118208171532435) (lf 1008895937332641822) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 963875884648546344) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564352149) (lf 6125057697579801018376) (lf 14564352149) (lf 14564352149)) (lf 14020088513050138345532))) (node (node (node (lf 4764917767) (lf 3260711) (lf 4764917767) (lf 4764917767)) (node (lf 29140078338053) (lf 138551552901244) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 698136016694919176) (lf 4228309023) (lf 4228309023)) (node (lf 1843421) (lf 9002749779680795328532) (lf 1843421) (lf 1843421))) (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447402149) (lf 918839886764146704) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 891797948437413910) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 13959544912) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 105564056256536) (lf 10134659219) (lf 10134659219)) (node (lf 167128854757392) (lf 7527172387765978988572) (lf 167128854757392) (lf 167128854757392)) (node (lf 121509793800333) (lf 972886381565771846) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181802728) (lf 1153035867104346182) (lf 17181802728) (lf 17181802728))) (node (node (lf 31337759301641) (lf 783720904101576748) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772715033) (lf 7527082324569524437036) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098997070428668052) (lf 7969822176946659196936) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2105597)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 828746454143238280) (lf 105564794544174) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 864791195690647598) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108004270019068054) (lf 101164465455116) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 79791760605864921497911300) (lf 3440955) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 8264825971336519286800) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 738675560435449868) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 134151425392676) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7527046286980976582788) (lf 3424633) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 15772016811) (lf 7527046284777389129752) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 16375832692) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 135256305746036) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537345173) (lf 810733699330375708) (lf 10537345173) (lf 10537345173)) (node (lf 101716973740197) (lf 900825489194156062) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 127553751597160) (lf 53331750395921) (lf 53331750395921)) (lf 1135041812513980596))) (node (node (node (lf 2483101701) (lf 3277077) (lf 2483101701) (lf 2483101701)) (node (lf 103914386137229) (lf 900818892459933748) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 963875885453852724) (lf 1548443) (lf 1548443)) (node (lf 14564384921) (lf 91268994875406) (lf 14564384921) (lf 14564384921))) (node (node (lf 92919001391241) (lf 3342663) (lf 92919001391241) (lf 92919001391241)) (node (lf 6715398561535624495238) (lf 864783497095872528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490495621) (lf 738675560569667598) (lf 13490495621) (lf 13490495621)) (node (lf 106994141370981130044981282) (lf 114361557975096) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671480971) (lf 734170311808974864) (lf 10671480971) (lf 10671480971)) (node (lf 130304812884109) (lf 9298059816646293913624) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560226109437932765320) (lf 140748495478820) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 7674674288259443916838) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 878296495940796446) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 864786797241417768) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432081) (lf 90169080578056) (lf 14027432081) (lf 14027432081)) (lf 7852597305))) (node (node (node (lf 13221666949) (lf 3473695) (lf 13221666949) (lf 13221666949)) (node (lf 104464276209806) (lf 109964048269379) (lf 104464276209806) (lf 104464276209806)) (node (lf 12953559213) (lf 963880284305670216) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 82473304375316) (lf 1810587) (lf 1810587))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 3825541157) (lf 7527055287578597376016) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044231) (lf 828747553519894548) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 17181474884) (lf 7852597349) (lf 7852597349))) (node (node (lf 5435957257) (lf 734172511369134104) (lf 5435957257) (lf 5435957257)) (node (lf 105015105872015) (lf 6641611578635998052380) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827885064449117683724) (lf 140749837656120) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 7969885260326791331908) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782210711) (lf 1135014319085289502) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 7896107275837910876200) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443482329) (lf 9002749773083725561864) (lf 16443482329) (lf 16443482329)) (lf 139104664527037))) (node (node (node (lf 11208302727) (lf 3178801) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414891845003001860) (lf 1008916280780783688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 828747552714588168) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 108861718052886) (lf 1810637) (lf 1810637))) (node (node (lf 112711552835723) (lf 3309929) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716168319113) (lf 7527172381168909221904) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 140747555692566) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 129756868477016) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 900827138058944536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 9298077833243826683932) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 108862053924934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140753327947984) (lf 8707836094666878156880) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 48929945329673) (lf 810742495423397932) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639465) (lf 918839888643194924) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254343) (lf 7969876220142187741192) (lf 65426915254343) (lf 65426915254343)) (lf 2105537)))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 972878684850667656) (lf 918829986595848227) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516157) (lf 900825490267897902) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 118756651761676) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811120685952419553314) (lf 6641530507245635469328) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 891797947766325260) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 107763280150566) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9961448974183116652550) (lf 3187075) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7315234859) (lf 864790094702608408) (lf 7315234859) (lf 7315234859)) (node (lf 119311039013061) (lf 747687708499165220) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047028777) (lf 7969741127546529169444) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516339626117) (lf 900809546141335580) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 1135012669817847838) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513262256791027728) (lf 135250333057134) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 16577880247))) (node (node (node (lf 4630618117) (lf 3424537) (lf 4630618117) (lf 4630618117)) (node (lf 990895282651873420) (lf 1008913530995081268) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466539) (lf 7896107282434980642868) (lf 1466539) (lf 1466539)) (node (lf 14564270233) (lf 114358739402766) (lf 14564270233) (lf 14564270233))) (node (node (lf 6198790635083801870468) (lf 3391821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 8264898028930557345808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 891797947900542990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 12348932152) (lf 1876131) (lf 1876131))) (node (node (lf 11745353871) (lf 774698305241579536) (lf 11745353871) (lf 11745353871)) (node (lf 1062952877763674252) (lf 7379409283991684235292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663051) (lf 936839992360697894) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 936839989340799014) (lf 16980484331) (lf 16980484331))) (node (node (lf 118207768879251) (lf 107215269904414) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 8264925063722461151272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 108860778528776) (lf 1728595) (lf 1728595)) (lf 1693418338862694456))) (node (node (node (lf 1006706695) (lf 3195173) (lf 1006706695) (lf 1006706695)) (node (lf 352291) (lf 112163273834572) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 1008918479602712652) (lf 12685058205) (lf 12685058205)) (node (lf 120960373571738) (lf 107762072190996) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 57728185999397) (lf 864790094165737488) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 972862741596012564) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 129755660517446) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059465) (lf 756694357796782104) (lf 114908697059465) (lf 114908697059465)) (node (lf 104465350082702) (lf 9297969746852769595420) (lf 104465350082702) (lf 104465350082702)) (node (lf 114912724082885) (lf 972885279906660420) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493627318318) (lf 8560226106682844512324) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7896026205551489900690) (lf 105564391890984) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 9298167911833444024360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443449493) (lf 7305658325498614562824) (lf 16443449493) (lf 16443449493)) (lf 1153060608667254972))) (node (node (node (lf 13355835527) (lf 3375413) (lf 13355835527) (lf 13355835527)) (node (lf 125905692598437) (lf 1008918473160097859) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564855) (lf 972852294557827080) (lf 1564855) (lf 1564855)) (node (lf 14832738461) (lf 135249997512726) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293082253) (lf 3244397) (lf 95118293082253) (lf 95118293082253)) (node (lf 828755251310133384) (lf 864776900562878488) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852041) (lf 12349038648) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 17181638744) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944596496389) (lf 1008889885857701912) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308953267) (lf 864785697058684958) (lf 16308953267) (lf 16308953267)) (node (lf 14027415751) (lf 972891879123910736) (lf 14027415751) (lf 14027415751)) (node (lf 16577880243) (lf 9076843033735778336848) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988180) (lf 900827139401121836) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719541) (lf 7896107278036934131756) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151174) (lf 7969885227341442498568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248821441))))) (node (node (node (node (node (lf 90119) (lf 3260675) (lf 90119) (lf 90119)) (node (lf 101715094462601) (lf 1008900885470511148) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107875993) (lf 6715425586424339398702) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804250415303) (lf 8560262102494514708488) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 1135030259721961539) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304824) (lf 1107970729612066824) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 101166076067876) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936279962452104) (lf 7379454317788934766616) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99135754527527676485861384) (lf 13959913552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 17181769832) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516071190675) (lf 711654507528044572) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 8264925058224903012382) (lf 31339638464533) (lf 31339638464533)) (node (lf 114362766901390) (lf 1107999867945271376) (lf 114362766901390) (lf 114362766901390)) (lf 8389566517))) (node (node (node (lf 1597579) (lf 3293453) (lf 1597579) (lf 1597579)) (node (lf 1302683) (lf 1008901984982138926) (lf 1302683) (lf 1302683)) (node (lf 1007679) (lf 9298077843139431333934) (lf 1007679) (lf 1007679)) (node (lf 5973401625) (lf 135249326424076) (lf 5973401625) (lf 5973401625))) (node (node (lf 110512261111943) (lf 3260741) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218610196615) (lf 6641539514444890226704) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953832472922519257092) (lf 85221547294732) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140752589652176) (lf 129753513033766) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9731956875) (lf 3441021) (lf 9731956875) (lf 9731956875)) (node (lf 90673421238057828838834188) (lf 918839887301017624) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 972867689868099620) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241449) (lf 7305793448880598712356) (lf 15638241449) (lf 15638241449))) (node (node (lf 1237015) (lf 963856087936163868) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 6420241649148895789096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712329) (lf 6124958618387998687240) (lf 1712329) (lf 1712329)) (lf 135805189939383))) (node (node (node (lf 10000343173) (lf 3440925) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 107215270101046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 918839889314283574) (lf 4094074925) (lf 4094074925)) (node (lf 1007709) (lf 134149948997646) (lf 1007709) (lf 1007709))) (node (node (lf 7379454317793767399556) (lf 3293521) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727112241189) (lf 7527046280379342618640) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 85221681512462) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 114362363281476) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898509) (lf 105562780491792) (lf 44531361898509) (lf 44531361898509)) (node (lf 3154468879) (lf 8264898035527627112476) (lf 3154468879) (lf 3154468879)) (node (lf 1663115) (lf 91269867880486) (lf 1663115) (lf 1663115)) (node (lf 16980484325) (lf 7674728341350577111096) (lf 16980484325) (lf 16980484325))) (node (node (lf 118207768879239) (lf 918841536971112478) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669491) (lf 7896026211044618059816) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 134149546344456) (lf 14430134419) (lf 14430134419)) (lf 14020088513050675347548))) (node (node (node (lf 2617368583) (lf 3162407) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 123158390112352) (lf 1466531) (lf 1466531)) (node (lf 9298023808193998979228) (lf 8265105225299742343240) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369933) (lf 134150351650836) (lf 8389369933) (lf 8389369933))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57728185999369) (lf 7527091316375616405520) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 738675561106538518) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 118761215164496) (lf 16443580645) (lf 16443580645))) (node (node (lf 114358941237384) (lf 810731500307120152) (lf 114358941237384) (lf 114358941237384)) (node (lf 3020234769) (lf 963875883843239964) (lf 3020234769) (lf 3020234769)) (node (lf 114912724033677) (lf 1107993270875504708) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919761) (lf 1153040265016705092) (lf 17248919761) (lf 17248919761))) (node (node (lf 13745439023113) (lf 1008913530189774888) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813353) (lf 8264925065921484406828) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269854691524) (lf 7231952413996934955016) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 17181884606)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119307280490633) (lf 1135001672419401772) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288604825) (lf 7896017207143898185774) (lf 106115288604825) (lf 106115288604825)) (node (lf 135804116066455) (lf 7231790286609372577804) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 40134926082057) (lf 3277113) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 864774701002719248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441906360) (lf 698140415009931276) (lf 140750441906360) (lf 140750441906360)) (node (lf 12986944728738600517712) (lf 118758262374436) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234443) (lf 6641602569237720039448) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 15838961772) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 17181802604) (lf 15638257863) (lf 15638257863))) (node (node (lf 12147925139) (lf 783715955829489692) (lf 12147925139) (lf 12147925139)) (node (lf 93089501971846011145191444) (lf 9297969747952281223198) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 140751985139800) (lf 1712209) (lf 1712209)) (lf 139104664461493))) (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 10478164998020038606868) (lf 105565197197364) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564861) (lf 9297978767246163886132) (lf 1564861) (lf 1564861)) (node (lf 5973286937) (lf 81373390077966) (lf 5973286937) (lf 5973286937))) (node (node (lf 92919001325701) (lf 3211591) (lf 92919001325701) (lf 92919001325701)) (node (lf 127004935774343) (lf 9297870661063897497616) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758963909) (lf 698139315632504846) (lf 13758963909) (lf 13758963909)) (node (lf 827427) (lf 17181229094) (lf 827427) (lf 827427))) (node (node (lf 96217938927759) (lf 3383707) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915460010125) (lf 7527172385566955733016) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906121) (lf 90170356252708) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 1153040262869221412) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830433718279) (lf 1134992876326379548) (lf 47830433718279) (lf 47830433718279)) (node (lf 9002857884217955877012) (lf 7895981175048344272936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712273) (lf 81372987424776) (lf 1712273) (lf 1712273)) (lf 7986815033))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 855771350710796430) (lf 1135007169977540662) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107757) (lf 7896125297933001785398) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 9002758783581515202574) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476770955) (lf 3473751) (lf 11476770955) (lf 11476770955)) (node (lf 31338833174537) (lf 6715398548333900709904) (lf 31338833174537) (lf 31338833174537)) (node (lf 118210990497927) (lf 738675560972320788) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 13154238532) (lf 1990819) (lf 1990819))) (node (node (lf 1140957193) (lf 1008885487811190800) (lf 1140957193) (lf 1140957193)) (node (lf 61026049810471) (lf 7527046286976412385308) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 936849887965347896) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484269) (lf 9076734934150581715000) (lf 16980484269) (lf 16980484269))) (node (node (lf 118209782145171) (lf 1008893184392585246) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 1008911880922333224) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443400389) (lf 6789140484234552836104) (lf 16443400389) (lf 16443400389)) (lf 114852565098911132447113276))) (node (node (node (lf 4765048839) (lf 3309863) (lf 4765048839) (lf 4765048839)) (node (lf 88253503491431971867082756) (lf 918844288233209928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 10402988040) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 9002758786880050085908) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787531) (lf 3309923) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716168335497) (lf 963875883037933584) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852101) (lf 936833944711200790) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 135253889826896) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 105563317362712) (lf 14161191059) (lf 14161191059)) (node (lf 167128720539664) (lf 8265042150715703230492) (lf 167128720539664) (lf 167128720539664)) (node (lf 130305886822541) (lf 972886379418288198) (lf 130305886822541) (lf 130305886822541)) (node (lf 15839592656) (lf 8560262136579375169606) (lf 15839592656) (lf 15839592656))) (node (node (lf 48929945346057) (lf 783720897659125804) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655849) (lf 864791195556429868) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269451923604) (lf 8560117987306438590472) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 17249050849)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 972861642219094152) (lf 105564793757742) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 833265998702641304) (lf 7379517380278345973806) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1108004270018969750) (lf 107761535320076) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 79791760605869319544422404) (lf 3473723) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724199943) (lf 5829873768000938803216) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 747682759690207244) (lf 614467) (lf 614467)) (node (lf 1585320401323098192) (lf 135250937036836) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 8633859947400709554314) (lf 7895981166252251250712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 16510050422) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 17181868148) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190661) (lf 819740898585133084) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 918839887703670814) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 140753058881640) (lf 53331750363153) (lf 53331750363153)) (lf 2023543))) (node (node (node (lf 4630585349) (lf 3162391) (lf 4630585349) (lf 4630585349)) (node (lf 846763051944411276) (lf 918833290969448500) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 1008911881727639604) (lf 1564851) (lf 1564851)) (node (lf 119311441666201) (lf 101164599672846) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110511187435657) (lf 3424585) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322024707362447522) (lf 7379454313390888255504) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15369609413) (lf 747682759824424974) (lf 15369609413) (lf 15369609413)) (node (lf 1892581) (lf 118759604551736) (lf 1892581) (lf 1892581))) (node (node (lf 11745222795) (lf 734173610343907344) (lf 11745222795) (lf 11745222795)) (node (lf 846771849111306380) (lf 9298167903037351002136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262138234951729288) (lf 828753601303609382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792478797) (lf 8560118003799113007142) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84023517546404981246148614) (lf 105563719753758) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 7379481348182792060968) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206729) (lf 91268592222216) (lf 15101206729) (lf 15101206729)) (lf 7852466233))) (node (node (node (lf 13221798021) (lf 3490079) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 109964250579016) (lf 1335331) (lf 1335331)) (node (lf 12953559197) (lf 1008916280579457096) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 90169885884436) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2751766537) (lf 7895990169053459496976) (lf 2751766537) (lf 2751766537)) (node (lf 8486466154191170060422) (lf 882790749048438804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 114362497499206) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389073414974177288) (lf 702645109250031640) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 855780147877691534) (lf 864786796436111388) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947084) (lf 891820488761327684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 8560181070686570725444) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145159) (lf 774711505823563816) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 8265042157312772997160) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832836757) (lf 1153011673687425032) (lf 14832836757) (lf 14832836757)) (lf 1153060609204256988))) (node (node (node (lf 13355786375) (lf 3211569) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414894044026257412) (lf 1135017068199903304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581247) (lf 882790748243132424) (lf 1581247) (lf 1581247)) (node (lf 2072797) (lf 114359276273686) (lf 2072797) (lf 2072797))) (node (node (lf 86321394720901) (lf 3342697) (lf 86321394720901) (lf 86321394720901)) (node (lf 128105521160357) (lf 9298077826646756917264) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166948361) (lf 11007123492) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 14496415832) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 918823944382414872) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 6420223629252828135454) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 1098987171132375110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1990771) (lf 972891876104011856) (lf 1990771) (lf 1990771))) (node (node (lf 48932092846101) (lf 819749701120606252) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825639449) (lf 963875884916981804) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 8560172030501967134728) (lf 48934106488855) (lf 48934106488855)) (lf 17248821441)))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 972878684850651272) (lf 918829992434565166) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499739) (lf 918839888777412654) (lf 499739) (lf 499739)) (node (lf 6510288983) (lf 127552744914956) (lf 6510288983) (lf 6510288983))) (node (node (lf 92918464454791) (lf 3547567) (lf 92918464454791) (lf 92918464454791)) (node (lf 88859811084653856798556166) (lf 864776900026007568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 936833944040112140) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 108862791794726) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9961448981879765196810) (lf 3219847) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3020201997) (lf 7379508360984463310872) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035269) (lf 828752501791981604) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 8560036937906308562980) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10537312389) (lf 900805692213452828) (lf 10537312389) (lf 10537312389)) (node (lf 134702591025317) (lf 9298059819944828796958) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 17181139054) (lf 14027432137) (lf 14027432137)) (lf 135805995245751))) (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 1135006073083625524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466523) (lf 9298059832039456702516) (lf 1466523) (lf 1466523)) (node (lf 1008925627905540248) (lf 118756785979406) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7379382255801213173892) (lf 3457357) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 6420241635954756255760) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 936833944174329870) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 134152767569976) (lf 1925351) (lf 1925351))) (node (node (lf 6420178585566483398790) (lf 878296495001272336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 7526983236581629083676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 972868789379727398) (lf 1679563) (lf 1679563)) (node (lf 15906726093) (lf 8560262118987189125158) (lf 15906726093) (lf 15906726093))) (node (node (lf 87421443301511) (lf 900809546275553310) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 864790095776350248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761491) (lf 114358336749576) (lf 1761491) (lf 1761491)) (lf 1693418338057388088))) (node (node (node (lf 1543577607) (lf 3227941) (lf 1543577607) (lf 1543577607)) (node (lf 417827) (lf 117660630409302) (lf 417827) (lf 417827)) (node (lf 16980091061) (lf 1135019269169315916) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 118757188632596) (lf 1810525) (lf 1810525))) (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (node (lf 57727112224777) (lf 8264952072126085890064) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 1044920335634071572) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 13288456262) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697043081) (lf 774708756306296856) (lf 114908697043081) (lf 114908697043081)) (node (lf 104465350049934) (lf 864791194482688028) (lf 104465350049934) (lf 104465350049934)) (node (lf 112713566560397) (lf 1044942876092203076) (lf 112713566560397) (lf 112713566560397)) (node (lf 201218077835310) (lf 1153035866970128452) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 7896026202252887867526) (lf 105564391104552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 6641611587432091074604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443482309) (lf 7674593206973476683784) (lf 16443482309) (lf 16443482309)) (lf 1139544861982818492))) (node (node (node (lf 11208417415) (lf 3391797) (lf 11208417415) (lf 11208417415)) (node (lf 99517145063557) (lf 1008918479804039244) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 1044920334828765192) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 17181098006) (lf 16980353181) (lf 16980353181))) (node (node (lf 112710479126669) (lf 3309933) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044936279962468516) (lf 7379400274593406222360) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874249) (lf 13154607172) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 129757942218856) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004497941) (lf 1008913529116033048) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308920467) (lf 7527046288075924013086) (lf 16308920467) (lf 16308920467)) (node (lf 14027415695) (lf 1044949473161969744) (lf 14027415695) (lf 14027415695)) (node (lf 1108019665060905138) (lf 1153055658985029712) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10330573028832560988168) (lf 918828887084204067) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974313) (lf 9298059827641410191404) (lf 101717107974313) (lf 101717107974313)) (node (lf 103366625961301253300994070) (lf 8560181037701221892104) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3162371))))) (node (node (node (node (node (lf 155655) (lf 3293443) (lf 155655) (lf 155655)) (node (lf 119307280507017) (lf 1008900880973979692) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703145) (lf 864790096179003438) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441649815) (lf 1153040260990173192) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 22541666230281) (lf 3424567) (lf 22541666230281) (lf 22541666230281)) (node (lf 6641602578041397330052) (lf 1135030264486920288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 140747891343368) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332690018385) (lf 107763145932836) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 7527028270378879615000) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 14496784472) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 15838593132) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268876947) (lf 756694358065217564) (lf 10268876947) (lf 10268876947)) (node (lf 64325255864357) (lf 864790095105261598) (lf 64325255864357) (lf 64325255864357)) (node (lf 13960298638) (lf 140751448268880) (lf 13960298638) (lf 13960298638)) (lf 16980549875))) (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 1269907) (lf 1008901980485607470) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 9298167915131978907694) (lf 417835) (lf 417835)) (node (lf 6510288969) (lf 17181016076) (lf 6510288969) (lf 6510288969))) (node (node (lf 84122371432581) (lf 3293509) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005338443943) (lf 864777999537651728) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 1098963530625744908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 11140972582) (lf 843877) (lf 843877))) (node (node (lf 87420906365063) (lf 3473789) (lf 87420906365063) (lf 87420906365063)) (node (lf 95119232770189) (lf 963875883574804504) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 1044925283906158628) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638012073) (lf 7969876235535350530084) (lf 15638012073) (lf 15638012073))) (node (node (lf 47830433718291) (lf 1008892084880957468) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002857885867424759972) (lf 864785697729773608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 6789041405042750504968) (lf 14027399313) (lf 14027399313)) (lf 1112522164304265398))) (node (node (node (lf 11074084997) (lf 3473693) (lf 11074084997) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 918834384642531382) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 963875885588070454) (lf 4094074909) (lf 4094074909)) (node (lf 778315) (lf 135249460641806) (lf 778315) (lf 778315))) (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 3825541159) (lf 7895981161854204739600) (lf 3825541159) (lf 3825541159)) (node (lf 14430052551) (lf 1098963530759962638) (lf 14430052551) (lf 14430052551)) (node (lf 1925315) (lf 118760409858116) (lf 1925315) (lf 1925315))) (node (node (lf 1140973577) (lf 900827137522073616) (lf 1140973577) (lf 1140973577)) (node (lf 3154436111) (lf 9297915703657241051164) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 1098969578946330662) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 8560172056890246201400) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782161559) (lf 963859941058854942) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 900825489865244712) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564352197) (lf 135249057988616) (lf 14564352197) (lf 14564352197)) (lf 14020088513050675347516))) (node (node (node (lf 4764852231) (lf 3211559) (lf 4764852231) (lf 4764852231)) (node (lf 1351717) (lf 138551351337084) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9298122895628379537484) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 135249863294996) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716168335525) (lf 8264961079325340647440) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 747682760361295894) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 127557308317776) (lf 15638241477) (lf 15638241477))) (node (node (lf 114358941221000) (lf 878300893584719896) (lf 114358941221000) (lf 114358941221000)) (node (lf 167128854790184) (lf 1008911880117026844) (lf 167128854790184) (lf 167128854790184)) (node (lf 121510062301325) (lf 140750642962500) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248886993) (lf 7969930297422576746566) (lf 17248886993) (lf 17248886993))) (node (node (lf 31337759301653) (lf 1134999476013858856) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813337) (lf 864790096044785708) (lf 31339772813337) (lf 31339772813337)) (node (lf 990910679371776148) (lf 7305739390291907379208) (lf 990910679371776148) (lf 990910679371776148)) (lf 2097342)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 119309428007061) (lf 810743601377476654) (lf 119309428007061) (lf 119309428007061)) (node (lf 7084382990303170461848) (lf 8264952088618760306734) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1108004270019068102) (lf 90169349013516) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 7379382255796850196496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 10403020812) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 127554355527716) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7527046286980976582794) (lf 3375481) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15772000427) (lf 864785696656031768) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013063) (lf 15838699628) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257831) (lf 16509747310) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657349) (lf 878297595318222876) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 864791194616905758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395977) (lf 140751984877656) (lf 53331750395977) (lf 53331750395977)) (lf 16980549813))) (node (node (node (lf 872488965) (lf 3457297) (lf 872488965) (lf 872488965)) (node (lf 10478164998020038606860) (lf 105565196410932) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548467) (lf 900825490670551092) (lf 1548467) (lf 1548467)) (node (lf 15101272279) (lf 82472901722126) (lf 15101272279) (lf 15101272279))) (node (node (lf 110511187370117) (lf 3227975) (lf 110511187370117) (lf 110511187370117)) (node (lf 100617059360903) (lf 6346436645261274316816) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 698140415144149006) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 107764488110136) (lf 876647) (lf 876647))) (node (node (lf 10671497359) (lf 12886237251) (lf 10671497359) (lf 10671497359)) (node (lf 130304812884133) (lf 7896107267041817853976) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769540) (lf 1098968479434702884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 1153055656032239652) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832447000599) (lf 774708756708950046) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 8264916056523206393896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 6051198663690790535176) (lf 14027432137) (lf 14027432137)) (lf 7986683961))) (node (node (node (lf 13221601413) (lf 3408159) (lf 13221601413) (lf 13221601413)) (node (lf 87421510402190) (lf 109964048269347) (lf 87421510402190) (lf 87421510402190)) (node (lf 8389107741) (lf 9298077847537477845046) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 936826795201265678) (lf 1810643) (lf 1810643))) (node (node (lf 13624254603) (lf 3490135) (lf 13624254603) (lf 13624254603)) (node (lf 57728185999399) (lf 864786795630805008) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503909063) (lf 738671711003901972) (lf 15503909063) (lf 15503909063)) (node (lf 8929278100447367282850) (lf 134153572876356) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361882121) (lf 1008913528579162128) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026049777679) (lf 7895981168451274506268) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 972878684984377400) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 1153035866164822072) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615985488007) (lf 1134996726899245086) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418983) (lf 1135012670488936488) (lf 135801968418983) (lf 135801968418983)) (node (lf 14161584277) (lf 7969732104954111623176) (lf 14161584277) (lf 14161584277)) (lf 141304224719085))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044227608610) (lf 963880284506996808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575607) (lf 738675560167014408) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 1153055654958497812) (lf 16980386013) (lf 16980386013))) (node (node (lf 95118293049483) (lf 3178857) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160359) (lf 1008911879311720464) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 1044920335768289302) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 17181573200) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 900809545872900120) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 7896125283639350624284) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 1044943975603830854) (lf 130306960629901) (lf 130306960629901)) (node (lf 17181802704) (lf 1153040265150922822) (lf 17181802704) (lf 17181802704))) (node (node (lf 48932092846103) (lf 878297596391964716) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655833) (lf 7527091331768779194412) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854576788) (lf 7305793433487435923464) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 17249050817)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 972878684850667668) (lf 900815593925050414) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495894168) (lf 7527091332868290822190) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1108003719927611542) (lf 108861046964236) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 79791760605869320014209030) (lf 3506491) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 56628540203047) (lf 6346382602065745772560) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 828747552983023628) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 17181212708) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 25840603766799) (lf 3506553) (lf 25840603766799) (lf 25840603766799)) (node (lf 1417261) (lf 9297933715856727310360) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 2097307) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108013067185733798) (lf 17181884534) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 10268876933) (lf 105564056289308) (lf 10268876933) (lf 10268876933)) (node (lf 134702322573477) (lf 963875883977457694) (lf 134702322573477) (lf 134702322573477)) (node (lf 1513262256791060552) (lf 129752774852716) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 7986667575))) (node (node (node (lf 1409392645) (lf 3375385) (lf 1409392645) (lf 1409392645)) (node (lf 990878240020267148) (lf 918833285130903604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 1135012671294242868) (lf 1564843) (lf 1564843)) (node (lf 15101272265) (lf 107761669537806) (lf 15101272265) (lf 15101272265))) (node (node (lf 110512261177481) (lf 3457353) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486285992611741450374) (lf 7527028265980833103888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758931077) (lf 828747553117241358) (lf 13758931077) (lf 13758931077)) (node (lf 1990885) (lf 127555697705016) (lf 1990885) (lf 1990885))) (node (node (lf 10671480967) (lf 711647910458277904) (lf 10671480967) (lf 10671480967)) (node (lf 1062952877763674276) (lf 6346391615862070296604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769480) (lf 882796796832153638) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792233005) (lf 7969876236634862157862) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87421443301523) (lf 105564056305694) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 7527055300772736909352) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027399313) (lf 101164197019656) (lf 14027399313) (lf 14027399313)) (lf 7047159865))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 303139) (lf 112163072270412) (lf 303139) (lf 303139)) (node (lf 16980123837) (lf 1135017070146060360) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 91269397528596) (lf 1728667) (lf 1728667))) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 7046766629) (lf 8264925050528321617936) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 891797948303196180) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 118760544075846) (lf 7047258149) (lf 7047258149))) (node (node (lf 79724190736521) (lf 734173610880778264) (lf 79724190736521) (lf 79724190736521)) (node (lf 104465350082726) (lf 7527055294175667142684) (lf 104465350082726) (lf 104465350082726)) (node (lf 100344827939107644646129676) (lf 936856485035114564) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 1153030369411907652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6715326495144419672198) (lf 878296496611885096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 8265060171711282511912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443449541) (lf 6789149491433807593480) (lf 16443449541) (lf 16443449541)) (lf 1153060609204256956))) (node (node (node (lf 10134610055) (lf 3244337) (lf 10134610055) (lf 10134610055)) (node (lf 99517413531813) (lf 1135017065582231619) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 891797947497889800) (lf 12819292335) (lf 12819292335)) (node (lf 1810589) (lf 118757322850326) (lf 1810589) (lf 1810589))) (node (node (lf 95117487743109) (lf 3178861) (lf 95117487743109) (lf 95117487743109)) (node (lf 128104447385737) (lf 9298167898639304491024) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 11141341222) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 134154915053656) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 15944596496403) (lf 918817891968114712) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308936883) (lf 864783498035396638) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 1107994370387132486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 9076770976141740277840) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846089) (lf 105564660326444) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825541145) (lf 1008911881190768684) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254295) (lf 1153029265873731592) (lf 65426915254295) (lf 65426915254295)) (lf 17249050849)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 237595) (lf 918829986596020270) (lf 237595) (lf 237595)) (node (lf 1007677) (lf 963875885051199534) (lf 1007677) (lf 1007677)) (node (lf 53332287348761) (lf 129751768203276) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110510650499207) (lf 3178821) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811120682653817520134) (lf 7379400270195359711248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 972862741059141644) (lf 1728707) (lf 1728707)) (node (lf 1153045214430691536) (lf 114360350015526) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9961448981879765196806) (lf 3375485) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7315234853) (lf 864791194214252568) (lf 7315234853) (lf 7315234853)) (node (lf 114912455598217) (lf 828752499644497956) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 9002758795676143108132) (lf 15638257865) (lf 15638257865))) (node (node (lf 12147990677) (lf 918823944650850332) (lf 12147990677) (lf 12147990677)) (node (lf 134702591025301) (lf 7896125284738862252062) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206733) (lf 76974940848136) (lf 15101206733) (lf 15101206733)) (lf 16577781975))) (node (node (node (lf 4630683653) (lf 3522841) (lf 4630683653) (lf 4630683653)) (node (lf 1302559) (lf 1135006070465912884) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 7896125296833490157620) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 127552879132686) (lf 778333) (lf 778333))) (node (node (lf 7379454313395251101828) (lf 3178833) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2751782949) (lf 6641602564839673528336) (lf 2751782949) (lf 2751782949)) (node (lf 12027664485213765386246) (lf 972862741193359374) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990887) (lf 135252279214136) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 810737552788455440) (lf 1187857) (lf 1187857)) (node (lf 1062952877763625100) (lf 8264852999531353325596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 972868787232243750) (lf 15772262603) (lf 15772262603)) (node (lf 15906726061) (lf 972868786359828518) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615985504407) (lf 900827138461597726) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104703966975552176150) (lf 7379508369780556333096) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990867) (lf 118756383326216) (lf 1990867) (lf 1990867)) (lf 1693417238545760312))) (node (node (node (lf 2617319431) (lf 3260709) (lf 2617319431) (lf 2617319431)) (node (lf 1351843) (lf 117660629778499) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 1008923977160851542) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 127553281785876) (lf 6510321741) (lf 6510321741))) (node (node (lf 42334217707533) (lf 3408225) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825541129) (lf 9297969740255699828752) (lf 3825541129) (lf 3825541129)) (node (lf 40136939708425) (lf 85222084165652) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 134153707094086) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724123619464) (lf 774702703288090648) (lf 79724123619464) (lf 79724123619464)) (node (lf 3154485289) (lf 7527091322972686172188) (lf 3154485289) (lf 3154485289)) (node (lf 130305886871693) (lf 1062957274601717828) (lf 130305886871693) (lf 130305886871693)) (node (lf 201218077802542) (lf 8560262135479863541828) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 7896026205551489900678) (lf 918826693899681832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 864786797509853228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832672917) (lf 7969741112153366380552) (lf 14832672917) (lf 14832672917)) (lf 17249001663))) (node (node (node (lf 13355901063) (lf 3424565) (lf 13355901063) (lf 13355901063)) (node (lf 125906229469349) (lf 1135019264605519939) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564847) (lf 1062934733338279944) (lf 1564847) (lf 1564847)) (node (lf 6510338135) (lf 1153022669743390742) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552868493) (lf 3342701) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044928033423917192) (lf 9297861658262689251352) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 13154345028) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 15570157672) (lf 7047274567) (lf 7047274567))) (node (node (lf 83417800140907063963435012) (lf 1134996726496591896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8929043885775664726162) (lf 6641611579735509680158) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027382927) (lf 1062963871671484496) (lf 14027382927) (lf 14027382927)) (node (lf 2007157) (lf 1153049062452035672) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560971784) (lf 918828892922937388) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107974297) (lf 7896125292435443646508) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151126) (lf 1153030365385375752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p37060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3a86bc3b721ad38a6019802f1c5143ae04a881b91b6206a874c20700e203021efc71100ea13521eec3dd086a0f7a873c04302ae42a2872c6e50e51413612b904ca1af096486b50e388ea3f1a870c1dd03b6004c09780bca1bf21a4415c90d1055437630384d4a1b7004c00781d6a1b3003c0ec50d78e0201a414f50d585f214b406150d38b561a821d7c27d03420eae1d7842f07554346263860e9fd302047f450cf832619dc2f450cd8b521a920efc47f0fcd076e0ef801b03b53c5678a90cd1d1e0b6475b50cd85ba0b947424f159b8236dc16d8db29cd33c5474b838b1cd136b66d68dc5071636ca865c25f009a0a1a1f2c3f107ca2c7a729c3f7163507be0f78e5d1d6a079c73b41efa19639640f78e52a19707d40f48e70a19305ac0d146378cd618dc35050c78fee1a92862c92710e3242c43850c38b12160c069813ca1831bd414750bf8cee08da85ec5cf0cb542ee0658108a1731ddc3c950b78eee1bc43c950b5886610b412950b3826600aa0b7c1c902de0eb420942bb88f211f415d50b188ee0f5a857c6cd005542b60b581d88477088c11d4b7181be2dc247ac89b11e91ffe3ff88ee84e3095c01c832304e108ee33b823aa157032c09e50a9819604320b8c22502e2196a853c18b2139429613090a38e260aea850c6510b05427e33586a0913310ac44e8898910f2454443509d8cee3e2284dc337067e0c340854ff788fa3fda84cc2230475425e065810aa12b08a4111810aa127098c186802aa0eb018483a50919f2e10340d1508f88e21212455c12b02c91ffe3ff88ab098142362df877ca117007436750898e12130624984c0a10f10cc21f8334a10b0a7c841cfa310294206037904aa0ff024c42dc85b20fb247440b4877921a21da83dc71d053a3e8c47748c591b6231283cc91b10e541de2e3865aa0eb124c2609073812641c6455891b102941be36787790cb541b61f78c42a0d7237c3474913924a1eec406c80d122541a633087c4894f12442534e0d80720104706506790b2419648d88aaa0c7418c75182bf1d1d418e16b82cb1d05418632986590ae5417e12b82708f8f1f043e3505d80e202f282dc5c90cb5416603780750b091f163e087c4a0af345468387ab1a15415624886d509de129a829c82310b9414629e8572a09f173432d504d870a1b5c01e8272a0970c2c068813ca09341240a881431c754126704814b1c31411e3c787d8822712043f3410f821e00440894fa788f23e9a822c673095a15ca821c7a30fc941063f183cb06b940fe110846b035209123c3c78b0f0e1b3a321c44d0e6e1f2a2acc22504a1154e2a986430ab140f63fa903b88ea1f9a81cc5ff206f232c42850358cf21f6a401c4370e6112363ec87db0eee1bac367448b84be011c379839d05e60a32062c48d085a122a061c0c5001e030a400c00d1006200241dc915107540ce23f87e8a06309841e482ef057140be36b827090c7126c431502d88f61f8a815c5bd0c2540a630284d4a04f17342ee865aa04b0f54809502381a20d4409e4f7b8e223dde3bb83cd0f4d3d361bd84409e9719cc2ba4f4986e60f623d7c7af1e923d2c3d58f4c8f5f3ddc7b887af1ef53dde3db87ad1eed24160b581dc911b241444650218932097c02a802aa03f16f432d501d8ce6196a418c91d1061240648d8900a037331432d5019a02a23c280bc6f500aa12ea453c8db114d405648e885aa0271ddc3d348638c0e143c26a480b9016218a06ac22901a94016336853d0b3e15ca474c57f06b5204642b8691102223a2426d0051099404615d87130fd1403e38982b8a01b098415d500b82de075a804c16b03ad3e3e3388f8ea00f117c11c5005925a2372801c19d031600aa800c187032e00aa7ffc30b06b508e633b82389ffb19cc2f34ffb8f323fe63cf86ce9fef089409d82529feb098438a82ba9fe711542444ff18fd61fcc6314823921a208a7f7c45709113fb63f887f318b53f861118fe0914b06044528833920a20ca47dc90d11f53fae48e88a09fd31c5415c40098012000436c8739094e23ec48688a2918f24b44634fe79086237a7f2c92111bd233e47388ce919720344654fe3919e239c4444fd984463f627f0c45504753f7e45388db10c13f762298fc09f2319ec7c84fd98cfa3f627edc8a1123a23c27ecc46304753f5e3c284490f913f5643f891512493f4e18583569fa33f443d887b31d693f4675b87b51de13c0675e8ef70f6e3c027e7c80f12513f3606b87331f813f2e4908fbc9f93114c2424fbd888e3ef27e3c4091f293f16081823a9f87098c13284409f830c2c19d4fbf88c21d543ee4fab8f823eaa7dec7c10cd21e143e448439246210a7ddc2771f73116419a417182e2094243ec92310f93ede24e849f0cb53ed60ba877f0bd13ece1b98fb1861611642204faf843e19a411648139026231c2ff4fad86e20ef27d5c6690f913ea60cc821c9f4f08940df82509f4b21647d1c91b10c923ae3ff88eb0d653e8620280a10386086a7cfc16b00553e7611282529243248c4904f9b925a213242ac8e710a93e6606b833a9f2f101c7cac45109093e4e22c83369f23088c0838f8f88be08ea407c80f10913e36231867d0473088c0c982389f171b1435e822504a207040df87a69f13088c11c469581720872349c6950c7e1a4a7c3c731087e196a7c2c5430b05) (ReplayFast.packedGroup 6 0x467e03a8ff0a33b348c32d519b88760f828cccfeb0949465e2a584a6a27744ec25351959fb645a28c8d1690daa00fc8c4c8f1230f3fac2544b2f8c3a18ac597518380ca0d1c380829ca2d31b5438e515d8a964152895c54b09493ca67949088a2031bb425d50ed8a8a00aa870c0e900551fee3fd80c4a1bf19c411b50858236437c14e4f29916621bc14e4f2785c20b1c78e4f259e4a3ca426c8f269e4b13b42708f24a0f700fc25446a58cd61a92820c4811f390036419800ca05f11e47ce50118e2a13527f8c70d09a93f5e0f4912a82df05ac0b74fd1893245727e2c50d2311240e03289029e0301dc870492d859a4212491c47b20812476380907a92371b448c1491584c24042486cfd11e01242e24c919091db016c8b448e780be4402472c49921d9236e12b902e8c871f0432148d98fe23fc2116c21f045909061108240848f088412348d78cf63f123e6c7c10f9909be12b826e84eb095c13a426d84ae09b2139c25704e508be10f822e8463087c11844a38922128a252c491094912ae24884aa84930884124424584420912121c22104850a8612c82a08533096414c44c38926130a14ec25905390a6e12c829a91ab1f047eb47c98f821f22262c49309891f2e3e087ca913b13cc8c3488b913a222a42bc89d10ad212e44e884a907f227441f489591ce225244dc8e711c920f6473883c9013226c404482d913620b240ec89b1039201e46d88069163236c458482591b6209245ec90b117922de48588b6905f242c41748b5922a22d243fc91510fd224e4918892900b248c40248bb924622ea469c92d11a5220e4968882918724344614821923a20823fec91b0ff91ace47686b28c9b236432648d391a6193244ac8d70c99224e46a864c8857224c2154891912a10aa402c89108550036402800c8ffb1ff40064807900e0032404c809001942fe11190bea22b019c88a509f8c5e427a86ac21121a9440e036910287bf126c1ef42bb84c20aea860c25f218109c636d8270a11301b48444e0d807a3832826c2db2099464e2388fc890c701fc431502380f2408a7c7c2231f1d05ce1138172862b098c18a42b784c20ada15ac261056908d61118234846f088c11b423d844608f2147c25f051d0a3612f828c8513097c144428b84be0a2a159c2610565135624d84d486ff09941bf428784be0a1a127c225049d0936112824c9f57113c7d544bb893212ea1eac07d07a9457e388915ea06301f4818504388f6410a7fac0811fe9405e24c90169f7f19e47df51918aca12ea8c7c43b086e0f628c6c1b700553dee090802a867f18347bd4339867210c419f518b8ca2161a8c4c04909361bc425d85dd0b9a45628c3c03f22d541ee165907aa233145c24d860507bd3ece3769118912f11dc7d94849909210ac4738896a30b01cc176890490df226c437518385c21c72894c2cf22510f0e1e18440a30314f42ba507b84b20d2483d500f8092148c87443d584c20f54807517fa1ee1c728bec26107961c4c15a517b8a7a160a482c261120945e63e790b722ef0e040c0516d892645b285ec7130796404a2efc5df217912a624884a8a20b124436a9104853f096414f512984b21c0489451758282024a851c07d04c20f5485151738dfe1302354c6a90e393fa61308fe8a2e300c40f98094a2df04d4015516d8bea130a87ac25921e945ae24886d509513fa61e48fe8a2d31c048805167819e196a8b2c6d50df61c72482c713120923d640e88f50e39458e47a881ca29f082c8a75161a106023a86ec07f21b9172e2e5865aa2bf126c03f860d09a9457602984bb0bbe4562481c3470e120964249915b12062424486889b115e21a441684c5054206cc08f515b8e561d6a47cc91d11f1456629e865a904f246c4135157921a240a8aac3210db2153c890515390ca0da2892c20922494536384806d04b20d248a6507984b241e28a8c20d229f0114060514d8e560a748a5c75b229321bc44d8908a28f031c08d51458fe21a928a1c3210a9e039a8a0c1310185223e496888f085515e63398578a27f11d489ec7f30911094e304825303b5440612c82c9220144ee35384c0a273207444d88b3097f124c25f5137841a44d602280bca26711d47cb50fd80da43f4881513184c23fa22f7c201018117ae2f5864f0bdd43f687e886ea25f1304450c11b105622ba04cc8a1123a01b404c5079853a0dac432d07910c943c6384806d21e144b638782f122231494888512b807e05a425481b5113e20d648d8834a2530ecc14f51278caa183a88cc499009e4462892c609079a076a87fd0ff0129448e29e8586a2431cac39c425184a242aa88fc16903694376386849b0a2a437288ec6c30055446e24d86e3009e142c88cc56d097515ae2b5855d0cb540a624d870b0a2a40a288bc7050eb5445638284c087a7018426043cf879e0f4c22042b984c20ae2889c70d0a1644463738728813322b48444097812e000404c510f86921d6a482c3cb0571080e1018904a21b1c2483a510b89224412884c843109d41f683e88a0a20f00d48795105806a12a2881c2590e120a7a818c70f2061421612c81eb0766421404b5101868e0a7287fc81d21fb226c4599088a1f712042ac50f98b7a185a878d0f110dd43de83288eea1eb0d2414e50f389221b7425450f1913622cc26050ef8c6640aa876c7770de2)) (q (ReplayFast.packedGroup 6 0x45129adc9131f554d6637782889fab3f541c753578ce243329aac5b10cda451296ac66b25a94d4e22a909ca6a3168c0b1534f886210b49a6c2a306ad4d2e30284d4a6931fe40625347a2be16229a2c7370cca1f329a1c4630fb54d063328642a67f14f42b8533d8b5a059299dc5ad0262161a99cc0b3081608723fbc7f721994c8e2a29322a66f06641095335855e42c2359c8070d654cce3cd87a126631d2439f86cea65f029c0b351e588de479298ec78526394cb613b837507494c4622f80fb046a060c0c7809b0166424c988532b88f61f9a992c0f726494ca61858131264f11fc1ad532581d600aa991c12501a94c8615483d6a63f1fb4351531d86e24c321ddc29107754c36224930ca63711ac34181b30f2e09241de9319910e214298bc6f109754c567fa8588a62711fc1ab807906b54c4607d823506760cd40c7930f8dde0a32986c39110fe24943e4530b88ea114c984c7ef09114c1e22786690e661f2a982c277074d4c0e22992dea60316f430852ff8b5a059a97ec4cf0d9d4bee3bf83a8a5f30fb43dd52f7886a0ea297ac1990751434e335863921a54bce03c802aa5e31d343ed52ef9252226c34552d385e64b4a976c74f01fe0cea96dc47d25b54bae30e8692a5d305f411652e792422352972c43b066d4b8e2de85e48feb11d43fa8488a5c3067c7c452df88e2122296ec371111d0e0e1c18324a5b704b47ce52d98c7219ac35152d7881a03127f9c7f508ea3fca96ac62f0d454b4e02380c0a5a31bcc14452cf924e22f42aa52cd81f64262965c05322014b2623783fb1f294b1e151835490a719c484c482f905e214a962c6e124754b0e10090aca5831ba495fc04705154af68cf8519038e03028cfc519233d4aee02d8147011d4ae60f8923910b6025a7cfc0771f3d4ade91d814d20fd4ad6019814d20fe4a42959c14d012d4ac638092af8dae1c72929c03524a54ab637a851b12154aae40a8fa311d94a7e018929ea5530e141364fe39fc617fa953c4d709514a9616a86df0716023c951c85b04e51d7e028875ea5431b848fb529f89ea12a294ec6f500aa482294dc2b7112e0ae294cc0510de60e8c14652978daa461a94ac8c90bf54a4e0a39074a5231b5c91d528f90ee0da2946c6ff09d600cc945c6d711e94a2618a8440a50f1b5c37d921f247545d6017805b22e94a161738fe8a507181c2849010a50300bc37d814f11eb23d4049527f8af649f6301865aa41f483c139527b8a8e129a93cc1f7012d49de283890aa38b1bec8e252758dc2129c82f8547062e42a2939c6e70a3a242a938c0552415242e027890aa4df0c741b4526d8dbe48ea905c2eb241549ae373924aa4d3160432d50f58e0e43d2933c599118620623afc2f50dd20e6c146475d8e0e239a357c75d0d5e1d7a932c54724c71b842534bbf870a2efa8cbc6e1232d4986382802f029e41d292fc53f0e6149761b983daa4b720cc43552598a421ca292bc70d0a16439292ad0830539494e8c38094a4a31c3428a8728a30f461c40b524f8e1e1ca2926c07d2415492e28584baa4931c5415b50718e0a0184017814f20e21302923c05b222a41c68388090a48b01cc060524389c61c72920c8c30b3148fe103905ca47b129c7ed871ca46b019491a523b80720c7482f5239807e0e1413950e98a5a011c17b90e8a46f01a41d9829ea46b03240a19084a4671bcc146523186e611dc1ed522f88b23f02916c6e90a3248ae3868728a45306ec0b9522785960d1c5da522580e20814060522385ee011c039920aa4431ba414540998dba00fc04c521fa02a23c438e521d8ce6460290dc0410dc212a41c288a9101609ca90cc0410dc2461a90bc31d241948568e1871ca4270b5c279920ca42317040b9520f90be20cc0c0520d8dc2417c7ef84a8a4171c3c374920985720adc14688970515481e37a828ca40b012428f80bea4071bd41455201a30e22b28ffc047050d47f603a8519017d026604c84a8978b0f8c1ee83b3178947ee8c49168a3f3010436b871d11e23fac80a84a720be151c18b90e6a3ef010425451c78e02471a8fac3c91fea47a489851f38e020b4414e51f1910a0ef2794c70900da0d2479444a5807e12928f7c71502620ada8f6c74f0ed93dee0b58f7b215947ae01581c9027947a6151813b03b5479e8ca915c8b9717542e5516d80d645b2812c7132049479620184848b3718ac2cd47d38eee1f4c3c948bf8076152c45f4891864a21c4448513b8d1e224c46f48bf8b32230445f8feb20ca44ea8f1c067222a0d2c45051e18e260ada8efc37b2119477618986cea3b70d6c21d8311005605cc08fc6550b0d047608f80050239476632c8584a3af06e401551a3a2ba152c8d14b098c3a2c228eac4731f39474e2a49054a3a341548d1d1a30b31473e25e8588a39b11ec220512980d244a28e5c39f0bc947264698840952318ac30e8a90a38f1b5438e88ef1f46460a8e2d17f0981470e47791c1a0ca42228dfc7790f4d46f6060804302c546ee0c68172a2bb00ec8ae51b98daa24728dbc34705391aa614e88691f46455c47786a90eb546d602486e7097542161a39084a3671c2c39451b188aa3e228d7c03f21e543f61d990fca35b0bc403980bea35709840154f279e4e3c8c1658f18a35319ec11b51a79d12136474351a58bce19542b951a39186228a8d0c6ed2301) (q (ReplayFast.packedGroup 6 0x153c5f08bab069602a409e8cb291ff012415e88ff1a42153c5f0834906c6346c63f8ac491ff0af402482d7057e23fc2a78d5d131e34da47fc2bf0db60af4022872b005a088c5f08b4d0e720d8c47f8ac51016029c63f8275162605f46684ca382ee201a50cc54f0955246e48d8d10931f1c3c15b491b8ca619641148227204215dc0708047005a10cc21f833b0e56246c50c8c69131e325415b86f90e1e328417193e2931f0b244c74a19864228642a786d922aa2f845d588fd06920d8c4538ac5094e31fc63884f10b5a34ea63fc2b70e1e2ea62d6876c94330c8463a814d13f634dc15b87150e1e35546ae806109d61b44171928117522abc2db8d5693f70d241648ba4923701440238229044e408401682bd13f60c8450c8c7519aa053448d8d3710cb0d24383805f06d2219414e491b857a08a4113902105ce0bac6a48d5d03e21bec510891b22c64aca510c439087a135c27584fd09fe35546ab8d591fea404438a88630c0a0f6a50cc54f0db245544ffc8fd114e12aa4fdc2bd0e56011c634898f192a0bac65086fb27c5263e1a4870700be24f68a5829c81c310cc21f833b0cb2089c21c86530452038412f8267204228040158577093624f44c7832127d2329464c8c9b192a4f9c1ab834919420bdc3938c6909be28624c7c49b0ca619642bb843f044610e46518d971abe35c44fd83571a860d2451080e3131d27ee382803b057a0ba41758c7f1b22053426f89d780c2262e049916322d124f66868433087e0cec32986590452089c07090210aee27fc12f802b04ce10e49f4835723564ffa070c433087e0cec113843904524ff49f289ff19860d6c1ab82610056126407093f7127a4f746508767195524f624c854f19f903869f28223131612646518d2b1abe0374070854b127a27ec6bf8d9102b6275c16a8c7e99874f944ff8227045208944f793ff2356365c6958349069600e46a18cc304c204f4015813f0d8227ec15b8d91057a275a8d5c9ef13fe196411382290a9a5024a028d810b060d2424d91ab1a75502632c822704525004130802b280f126c2c5540584520894a01c5ad02794ffe4f78227045208946518ca506920d2c64a8c8904c204f401584990b5a4fda9f2d40327ca328a9fec433087e0cec32c82270872194c11485750aee1264015826106ae4ffca0089ef28064ff46515403863a0c846955401a8020d2c1a38d44a80319643298657196a0d2480d53ff845208942d1813ca7fb32546448c93068e4fee18f89ee9403089c1148a00a7f3420c0494a018516097c35c802a93ff089c11489ff140200aa9fbd3f70a9a152464c53f7993a153c6ab53f5a7e214949f9d3f3057e0b5463853f39a360b2463753f1a7e20b5c1658d1aa7e3349c15f8d40a7df143428582fea7db056c09e53eb8dfe41d24ebc4991abe1b8418e803b093635c44eb82f118fe137c9f549fb927a126c6b884991abe137416b88db13f6275c43080b7103631fc0308092a43f487c46d53eb80c24ada9f4c6b90936126411193e9064228044c5854f0a9a03746ab8d211aaa24f414582e905d631d46ae84eb0b6e27ea9f4cc991936324c36c828b057a0ba41758c69194200d427b86ff23f54f76219843f0676328c38c8227045232943b693e704c24f7401582bd05ae1ae41458c92a7cf329465186d1086610fc19d8227087208a464a8357069227bc18f8c9304be40840158c990936326c03684dd123927be113822913de27ac01553dd8df61b44113822904c200ac24c849b1932326c26e871d11de41941e993dd27cb0c7c64943d384c2089c11483d3057a0b8c634804700561ae414543d38452089c8108c990df609849f1802b09361ae464d828b09ba0ba41e98c68a7c708a411390211932011c0288c69191613dc8c853e1812a4aec0308c8927bf15fc64d53dd8936326c26e85a513f54f6e0d58242a08f19d422e9046a53b1c54040929c85130e7414453d981c608ba9ebc2a3080a0c0a9eac73d0e8e1b3a9e9c6ed0dd617929e8c26304c20d529e7c67701a6196a9e6c66325d14f2e7ec804b27054f260e581d100554f1e2de86310bcd0d761d1835ca78b0c441ad53c3893212742b853c18e8a1cec36741d388f2074c2ac53bf8382093a9dec1c10ab14eee23c81cf04994ee63318f68a09f118c33e874b0b4214f43ee904f0ae14ede3318f691fce1a3a9dac6631ed24ece7f38690a763195430953af848e4eb6426868ea75718cc9c653a98b42448a7b4c44b01b608ba701cf5b1c06137c7b44de789b213c46f353a785460d629d2c12b09a216229d1c7570ed94e8604e8164a73f118c3ec539d8cca4b3c9a253438cfa4d0a9c1c67d27054e6e07e9394a73302cc0b3435d8de60a3a1acc35d086e0d629cbc0d7272b064c85f536188b64d829c9c13106b54bbe03d84d48c87197c9778642a7231fc40ef538f8f464d929c6c1930bcd463e151918f06ad4e2e0e2821aa71311ec3d3538781fa3f629c2c66f218d4e0e2318f888fef19bc3fb53818fe243329bfc71305694df606b8234a6f7198446a537988ea12129bbc18326eb17140b946a18b3e1a829b9c4570fb54dc622a8238a6df20343dc536d80f20aca9b5d1310b114da68af901107b14d9e2d5909ea6cb071c1ed53638a8a03529b0c19104694bee0ba92faa6bf0e7c3c94415854a0abc20a535d8cd6) (ReplayFast.packedGroup 6 0x34324fec05d03ca023a47bc049008a179a475c0c90286039a43cc5d707591d6e68084dd1a151ce632986570bcd1c0e03086d105c613ac37f88f487a7218440d92b28513129c070d07d012500260708015002e10cc21f833b0cb210e4329843d0cae3e1c381835700120af41e982d505c60b7c3ad87391a5a364c1448d508eb710f432b8c931942325c144c6e90e1e241414447398ca6196407086571f0e10fc21c870306ae002415e83d305aa0b8c16f87390aee0d6c0168015002e10cc19d814d0eb621e42a78be090f30c840988ac48eb71d6c6ae86d922aa153c26f877591fa229c253475b8e0a124c190872b0e1e1d6c68e8d490dd21b648aa854f0d9e23dc4fe877511d51d6e387843d0cae40c4482875b0dd20a2636782890ef91d6e25e86570c2e34846728d310a9e17e45ff4739802a005c21e865700aa014c6498d271a3a333438786e7120a27ec367877d21ca495c26b851d1a4641c474543d380120af421f84390e060d5c32986590cae3e1c0708015002e10f41e98739094221e416b82d318fa31cc38786e7120a1b3c3be90e524ae14742c1473987a631a41908433087e0cec21c870306b6344439583410cb2194c2bb8c7522aa153c47b890102622b1488b8b1287a710fc21c870306b604c4070804727ca194c32c80490aee10cc21f833b08721c0c1ab80091a22088c32b83d310f2326416b82d31aba35248c2903121aa35946748d590c2617dc5a78bff01ba2b1a1e9c43f08721c0c070804727ca194c32c80490aee0114395800906ae0d0401684330676195c1e98c9322aa153c47b8ac5120205443ad8e8b0e0a23a48ce43d3857a194c32b82d705a60f4c2a793f71942325c295870f21ca43542f443d38db21cac4ff8738801310fc381834101c200b4219833b00120f4c50c8879063e1b6c82f885910ba240447d8c7f190201246b04c7f90f21b6c18f8341087e10e4395875b0e721c14589804927ee23a46aa4b13887e10e46348c7702a223a463c4a19886610fc19d834107a610e41ad8a1916261cac63f8c6902a2455463c88f711d2240488b8c7698ff011c67a4b139902011c6964a198db200b418f905f10b22174430890111f6229c5898a1919492c4e36c84a10e561d6c8aa87390e0a4f7c9fb43d3805a0f4c5898c690092011c64c93e519261b641b4905f17d7405443a4b1386420da443a88f9202a4554138887990f201540248c6e90f331d40238d2087a719643298ca519020c8402485771ac2153c5d580a91589002621f84390e060d5c1ad834101c200b400493e516261b6c82f885910ba240443b8369087e10e41a08153029a327465288e90e561d6c3828c9a801310fc21c870306ae0d6c1a080e108660cec32c82270ca608a481085770012054c0a68c9d194a31fc474872b19361c14030875b098222c4483400980a208a41139021068200b4112800917d60f4c63f832106d221d443c88f9103645540478cd503c607940f88ce91a92330e1e490da98ff326426f8cc287a708a411390210126205c40a88191fd6419443b83690642326464586d9253e43cc2538c9f194e4fdc1e98ca105d61c3c29390e497d732946b083210a9e2eac13e82a305ce2fac5f783e91aa1002611482272042001463f8d43012e205c40c8feb104221dc0048ca522863582004c05d00c200241b483211932322c64d86d9253e1c542538c9f10c64fda6a1c05d00c208a41139021044a078c6a1800903b2075c6af83c919ae07c46a54d5f80ba00249428d5f0c0e07c40fb8cda80131cac646800919d1357e3958c971a920026190854f0011350e02e806119be35cc67881f1250a354263fc061000a330c63f8d611ae613c4695c57f1b01330e64c8c9b09e215fc64e4c7f86420da443a88f9104245540738be19aaa15fc9fb4b13805a1964329865727ca324c696814d06d221d443c88f91042206c8aa8d2100a633344fd808f000a0184073919d0a9a15fc74549fb844e08940f181f103ca3474672891b8792075a381c91b0e0633d247fd16301251c0e47f891b0e060af49f982d505ae0adc3878c7c8e0723fc63687031236344439593e50db609c442e88fb0e72153443b8b4d22aa08a4112814d06d20d2467b89fb27ee500c65c49fba7ca038400a8017086610fc19d865900a627ec2c187151fea0adc38a8cd90ca6196432b8f87086610e421e876d05de1b9c3938ff11a9a0e94367838503e21e749b28b0c93f708a41129403196127ce34093ae8e0723fc219843f0676038448d8d1127ca194c32c86571f0e00b46498c690db60b5482f88591f4627ec3818c9500be43d2381c72b19261b6c01682d520be217447d8739202a23c4430881b10b220d412b8015002e2c4c650870f05de403464b89f319324fdc248870311d61dd439286ce8e071c0c3828ca9193640a42bf8c9f191207dc95d49f3992e324c12b8015002e10cc21e80530dce322c1d286cf070a1dd44f988eb0e061e6c6544b138df61c7426b84f709d613fc64c8c9b193e014c94190111fea322c64685f1076201740f2911e93f710cc21f833b045208944fd8ba5192a0d2c15b8c890e1e2ea409e48ff991e194c32c80e1009215dc219843f0676246c688872b27ca08a411288ff16261b6c138885d11f621dc8aa873927ee2d349f68cb8969b0d2c0a183689627012411482251a42)))) (q (q (ReplayFast.packedGroup 6 0x342c3b1800898d700bc01a8c9898d31c1483a4c39902e40544f48d6697a30b5416f8d1c96d719642c54b07a0a6039a54ccfa521e927b6019802f192527a616a92c487a70f4c113822913d227b48108a21944213dc27e8d56944331e42778c7493db27a41e98229044a27b46348c8118de31e418e82d72522054442e8877169a0da46358341143f059c09e49ed844e08a427f82e309ee13f427589ff1aae35ec64e8e291b023a2c6b48499063a4a4442e886110ee206c1b483491a760984941802b19da014c4fe8cd893d30f4c26b8009087e10cc510833516d613fc27b84eb13d2327c6498c99193600cc2b192cb0afe322c2eb912f1912329c02d92a503c607948cc49e98f5234442bf82e3143e27a469289ed197d287e69089ed197127a62bf82e3086610f46b8856300a6175c1d689e9199a32b44f6c31d25222fac5a649e9887e10e42bf835b029a00bc171822313d20c7465980c900b60d2c50d80e3181627b40be8b06943716b454c49ed81c605e450d8a1f100127a60a6802f05c62f444109015190632cc064805b069603944f489ed17ba05e44004bd1829a00bc40b887513fa2d341b48caf250650023d4c14d005e0b8c32c86530cae46746aa8d731ad60c749488d7100a621744308cd70bae21dc40d8d7506d227f43d48341069233ac6bb90a31a712dae0048765190d28861e9843f044e10e41149021144231a46408c7509ba31dc2bf8c6b06b6050c1a58b6b057a0b2c9248c7096d708a4113825f093600ac11185ad0b422ac454c8ad304f2038c55e4a218452089c810843f08720b8c27b84eb193235846aa814d0df615fc1ad8cb90192016c1a585ad210a2ac469b82e714412c1e40b808e95f3362c8b28d5891ff459436a91888d5b41cc88f46ab9b2233a21e9cc6d05c60f4c47f89ff18e600bc35586ad27d60b8c32c86530cae46124ebcd5522c63482356c02f13fe0b8c38c8659044e194c11490210ae614cc35693eb1aa91ab601786ad1ad21bfc4eb46ad84be089c111822922ba152c8f388a914da2f445b586ff103a00ac13e92b300a230e40be8cd68d5731b41e988ff18e6089c32986570452126c35586ad1a4a097c810802b00a2179a356c2e3250e362a355c3d318da23fc6398cf119ea1c6447f800918da0f4c639877113fe33c424d802f05c6196411382230ca608a412f9021005615cc02891791ac2335437d91430e3a1aac35686d31ac61f3c8d18b0719d2079402e89fd02d2205c40a88011f462be487a8d651a6d2c1e377827d04f21e4c362875695f32c1c06c8af89acb08a4113902118da27fc17191ab1aca1eb46a482e702ce18ec55a51ab8c0a18ec80851a3844e10e421e82251b22082430381e10c764da28a1c02f11e223cc7f5881b256627f40f18d91228545e624d802f05c6468c47888f31fd6206c8bc915d256627f40f18d9119d9468e8b291a31b0145e6113822904be4084015805119b2457466a5143844e08a46728ced204245746744cf185c64a4495a928710c2017440d92b303c636446784c7393fe0b8c64f914322f2324c36b803318e6206c479871d0df63292639cc730126078c02e9198a2f30b8c8a1849b044e08a412f9021005632640168051191645e463989fd03c646666c88c8ca2f3206c47991651949450e1138229193645e437f80612042326401a898a93ff054c0a68c9c91ff31b48a188ff029a323a47fc2e30cb2194c32b88ff22f227fc8c2d19d250e35ca4ffc02f13fd45e66498c9b22c7018494648ff85c6089c114902122c632646528c9b006a459403088fea2c708a4113902105c645e46b08d730dfe458a8bcc02f0452089c81082e30df6458c83a8d54a2c700bc8a5c6d523f5450e63682e307a6341c2d6857f0a1e10fc21c843d06b644bc55a8ad128021c54806901110c618141ed840115d144be0a3814d1911445e32c85829a6301b448e4ccb8192050c8f14c8580ce44ba641c2d72521166e30290bc87a7089c114859b07a631a463a902118de0b5c9438c80923700bc11382252566024c0f181f703da017c68e8ce51236346a639d3e122090f4e17186190012089c11487b70f621eac639902119060f4c6538d2f250e3662641c2e3195234c49438d9a87a708a4113902105c6178c6418d53195634cc66583d32521320e2f187770452089c81086ed05c610cc21e87cf0f260e943b28c83190a4414665c227044a078c0f681f319960f340eb5105812e4acc0a98c9c990b1bec32c86530cae205c40d883111e61c7436b8c931d163334017926103e645e48ce81690e2233943068f7699070b8c6528d2d19be4a440f983d298e7194c32b8d491ac6359c8828d648b37186400484a10f6e1ec43d58c7305c6166a639c6530cae31cc6418c87190a441637587770f9e4d7c2f3459ba20a3fac4789169228644147f588f122ca228c46186ff1ae6445c0a9859b012d450e01a9296a23f018426151179b0215fc6529175198942be2d38166a0e3194c32b8f878bce089c11186530cae472c0d14d978dda357a6c8c227044a181c0ec4d7f844e08a436590ae9ae31bb428d8d5f8ac612ea63fc06105b231fa6a1c2cd18ff07dc04a4c7d8cb21c342c14bff8d7a1d5a5f0c0932332205a5a7c86d11621312589c6e70a42493a563c85b011d2b161e98270943305442a58ac493ff0b8c9f540098012) (ReplayFast.packedGroup 6 0x8a413080810055336e370804119a741fc82f4bb58cb2088c3298229021e0424027857093d31ba492846b18586024a0d8c227045227a208cc259104e3e8c14e829902321ac40d887fc931728844c58d56957b2ed455e4cc99b0243d469d4cbf8cd2113c3e54bb5975601ec32c8583087e10e45d5807906ae01bc636807b0ec6324c65f85a515e62ed265fcbab001e342c27b84ff09d635546b88d6a957b10fc21c8a1f0ec61d941ad85a5197e33242d68bab18722af46368cd31b292af658e80750186084455e4cd385c62ac41a58d9c997f10fc21c835b1962323c6888d0b244e332c67b8c9d1a0132ae27b84ff1ab1327604092489933342c1658cf699270b241718d40990f320c5f5cbeb06d1320616f8d3498fb13949304c778ec6160a639c34922a643d2006c00d030130e65d58c8f02860534658806f18d9252e02086e112964b1255ecc39157a13742798d6a987335546ae84e71ab12af655e8d6e97d31aec0154bab80120f4c3b28d16968301948424b1d8dda012428f8d5e8eb71d6c67e4abd89b636224a5cfdf094d1eb6015849b0b090f4e1e9894b04c22a7c55e8b1d057a0bb417487ad1682324c6508ca51932010436b84ef231245925a0c3d31296098454f8abd163a0af417682e90f5a10cc21f83350cb2194c2b9858302a20ba41308a9f0cb2089c1118229044a126c01580a9016227fc2c3813d068231f450c84ef18711eb664e8d571b0235f46a68e8b250e13cc26e8d7b1ad244643d68d84963b2af432c865307a6252c1308a9f0ae610fc1138433044608a458e8be9193a35f488b849b249200ac1a08047066a3a2c16b8c8316822eac42e80dd251d2fa61e9894b04c21964113822917d2011c6394be987a6252c55e8b1d0cb2194c1308a9f0ae610fc2198439066a31dc022911724920d041ad8be902a231f40988a1898fb35746908c7d19022fac6414be9994232642778be898fb357416b8d2098ef1964113822918e700ac5a5c49b0b052c7618b8a01163a2d2a500c04714012c761308a9f13c22c742778c6f994230e618e8d26963b098454f89e1044e08a44618b1d093600ac016804517d2054418e854b23a2349a5f4cc931942329464582d717a31bec8c84abd8cb20f4c4a580090dc60bc43878abd0b052d2e64e831d1d1527864f08c98800b152c00249fb99ea0b4c67c494b87a6002421f8433087208a4112894b066a287c5798357222e04f44fd82bd27e21b8c63e8abd8a321ca24fdc13f157a27ec6474abd957a27ba58ec6590ca6195c64d831d23392bce67b83491a212b1e66083471a812b0e68d834719652af655e80a917492a7e1138229093201240154a1f8cb2161a4ffcaf3153e038c56149fb863a33d24f0c31d1a41252e6828229044e408432c86530ae6097c1e98047005627ec6478229044e097c023802b204233f40a886530cae152c26c894b14da02dc4f08cf705960b1c6858cf90a5a1d7c2f349fb893634024f4c25f008e00aa48dc43f087208a411283570279230e25e911691832b1c954459985924432002c4d90076166445f88c1000a2084073443d88160bea1e9cc6f222e0f4c21e8d0a890f13c463b89e8887b287c21e82ef120a2fa221ec0090ec2121c21e8c6f190e359c2788d86894b12946ac84f11af5129627a84fb1aad10f62438229044e126c50f8261005631bc004843d0a2a230c3b08cab1aa6363416f81f7220a205c61c8feb1b0e359c699854b00a2129467048c3995e002221ec009195e31bc32c8587143e27fc21e82eb19da0b7c67c443d98de287c8088487087e10cc19a8bd1087a437464788c3123631cc6a481f71ab1246e68e81f71a49230e8828817202a33f44f48cf4887b27fc32c8587087a323c18e88c2887b10e421e8ac302623fd43d183da91872f444ff8e8b1a3a339469081eb0a96499c882448780121b8c11482270936287c130802b18de10fc2198223087a40842858053066a404465789ff090e323465f8bd1074a2fa48af8219163a2d2c18e8e8b1a4a246c666881913f6230c57e80e30b312fa621c87e89697088c5a58be9162205f466d81f719a52c76219843d074a324c6458c9703e20e1458e4ceda49233ae0988ab4997f195c1778fe9195346cc3094c8d88722c3681487e8890f31bc0048a1f086610fc114822720420cd465789ff0a1640442f8849b04c200ac029802d0e2a121c64e8c93191613ec16a8c9f205243746548c8d00ba05a40f289fd254a2054653883521ca06d417783b5192d121e32c850b0b0e40441148227093609840158053204200b4219843d090e3a2c66c831d19d635ec0f98cbf20620e946a68385157e2c3409881c71fe932fe16a8ced13fa205c80a92a9197e444a675c2d50e2a4374676805d03ca27f495288171b06405487292a9197f0bbc6a644878a1640441148227093609840158053204210cc21e84fb090e3fd492482ef074a32fc6928cdb1a9e0c740f88385161a071c10c4cbf887210f481490dd07b5121e0988229044e408438a8487063a2abe3b08d32890f1b8c3b08487155e0b5492c8d24890f10cc21c82ef090e2b02657c761190d3226049908321e9287e6378659087e10e4114822506ae287c2c34c81a4de348263cc05f22c243d263bcfdf232d31d60af8ab098e700bc16a921698e3089c11180510736083c0d14c6f87a6)) (q (ReplayFast.packedGroup 6 0x24c66d8ac315f123b669d8cbd028e4fe4476459b8dfa1b54250836b06ba04641e9898b2802166c02d8af9174b051c0494af9902a206c7d188f323e631c22cdccb50b36287e02f891c9317021408a891b0b3604fc0ac86fb1a76017c4c546fd86d60d7424d811919c2012c37e8147143e33642bf8cac943f0f4c0a38bd10b3528060a38cbc93c3051c65646fd87a60d7436a836b230e1b548c4809300b645942cdc6590ca6195c695901a86d70d7408c83d313c22804007804f0096013450f815316d61b548c4916522d234b466f86fd2572366c6a883cb214a0d042cd88a310ee0daa2cdd16521e622746cc859b15f12dae1128d2119aa1b5c6b086fb0e3a23c447990151036413404b89fd1a92078c6618ce8943f054c08c8a010096003c4f0835d07a6287c049809700be01740f18cd119ce36440f98d3c943f0464500804d009e0f4c40d88f3143e2dac40d88f307a631c25b5c3d3103623cc9584a1f9a42346c36a87010e3928064f0835d093604641e98d0d044e08a46708a1f0a8e15b40a98b6b174a024c40b88151fd63e8c82a8d211a6e097c476802b00f628025d2c2270452016402f802b04be346a5b5c11913c2287c0a9835d093633841e98b6b1a1a15b42a383d3102e206c7f588f320aa4ac469b4a1f86ba126c67089e102320f4c11182290222425418b813f143e236c430881b16d7024c55ec05f19ed287e84a813f1a1a08a4111811106620c5c24d8ce107a6346c02f8c731a5927861ae849b023202146868223045200b401a80330062338447f856d1f66044428483311a4a32a466648ff9a423354377873906620a3c1cd83028fff15b467e46a99fd645aa1aec11906ba04fc1e98d0d0446054c35480610dfe1ffc6c0856918ee043c016804d062e34b446d906709811ffe37f83d31a1a088c3ff87a9212a043c016804f009a0c5c69086d7243d1ffe37f806107a61ffc8b246a987a634341118d731ad215a463b8d1d021e00b40268d55062e348c8b2901911b50d7608c83d30d5209841ae8a1f1ae61bec47f83d31a1a089c1148d550932013c01589e100b24a2a50fc3d327d5275e18b81108f5315a42b68d5686bb09841e98d0d044e08a4000802d000600d40198031143e27848f18a0100f200ac24c89d719aa0cc41ae87a91ac5278632c82230ca6195c114919d13c2355250fc223045235844f08d2c9403088c1148cb9196627862b6833102211aa64f08d110e02017c1e983490d51278608c808507a6343469c8d4500c2458c68d86ef0e720cc40268303051e0e746a387a98da6471208cc3d31a1a2eac61c800f00b204644f0807900ee1ea45008a1f192a34e46738d45005e1bfc93080931a76205440d906511e645b46388d711a79287e1e98bab13c201e468681190f52280450f8c6b005e00c464d8ca5191634c436985e3194d287e5d5805918720f4c04988151f4647cc1a483d30e0230e483a8d7294032eac02c8c39194235046c9802f19111ea65d5800f0f52287c5008d6e943f13ac27e8d6909ae13dc5578d548f532eac00787a909d6280650084e51af91ea66b78c9b09fa13dc27f87a91ad1280627584e909be36246b88d5c93c304645b5475d996644546964119975601ec50f80851756020408c82ff087201ec21f835500b2003c1e98d0d0a0e1d746a08d1b192a278469b45078a0e365a3aecbab00b21d746c98d2d194a35844f0c4f725691d764f690871756016461c90f510da206c0498c81069e2e944f084f718dd04665d5807b010201fc02c8c39010a3434500830318ea2b1c1e981190eba33146608cb5237232e23aecabd102a206c7d188f318e223b43ae8d9298e335046a291651a6d2b1e2838aae82330f4c68684d7155e31ac640811909ee32ac69b8ce918e223b466a886d103627f208ccc8118d632846778d41158e357406484f50231320666084f7197131d663a8baa823304646c4881518e227f466e4c7580f6287a55ed175191d2abe2b1901694032eac03d808107a6500421c8bab00f610fc04083551872021463a43d39a1a0af41e98c991926280439c8bab01020af41e98c9914021ce45d58c9300f22daa1e9c2bd155e1ce45d583d318da2af4640807901022daa55ec2bd155e1ce455e4c818592320239cc04d0e712abe1e98caf05aa2aba654c5e30f6234ba64cc3d318d9280667a82dd1a1527ee0e382168f5b080405d47398dde0cc414543d38e7233dc03983d3057a2eac50089fa8e730f4c1638cf887a70af41e982111a9a1ce448287ad20ad31de2b490948f5b08441028657120a184c32c919f18ed1ce61e9820504220af432b873919321b8c28c8ca9233d1ce664c8d4d0e72354c15e8d4f0f59354e0ab8baa8f5b1eb405f4d4f8a56445a39cc3d30422082c8ec8b1d0e713536037807516d528061988a0087a70f4c69ac00f0f5b010c5d543d39a6a353c6a98d4d1a6a0af406080bb07a6055c3d693f10a5a41c23d6c659044e08a413087ac9aa7353469a82bd1a9e030454f826127e9353e32c90589a9b34d415e86590dde0a2c1989059175534d669a815d175601cc3b18c989a6b2c7415e86530cae030c2948f869a671b7c1c5920e9a4f0bd4928429985920d1c0f583b32576420c14c4d1d809e159484a4cf1887e10cc11182290216043c026833699db137c2604ce582ba010c05f4ce1844e) (q (ReplayFast.packedGroup 6 0x210c490822d25f63eaa65bc45d03321e3c1d44cb5854642c2659c53d0b3e161a57cc66715f132be23e813b049932b62c1865b19571c4430584d4995346842b94ca799421b3c1bb8fb0994b03ec9b04ca1854e3f4a64fc7f32075326e240812f0fd24d1c1274c998cfe198c3474c97a072091264ac437085a0cda649c5870ca21a7a646c45b0471003606480370019322e34181ab048932263fc8fee990304bc7ce4c7788ee4b1a63ac4810fc931c60df847907ad31be21d842f04ee0cda636c35706b6032c9794c6b88b24b941d34ac38cd208ba510c475144231543358ac308ea28848a28c5497a301e48524ac388ea28842d48c54957b2af42c34a2188ea2ba4240842d0d0a2b0c5e88a210b263144632c67b21312b0e24084751726119c23f8c1b15d2045c3408247109e210c5b093b917e211d4574848117a216342c98ac318a214f43a78f4a97c31d5481a4bd18d0a11d462a843917a2197c330866318a2315c8278b6097a311d42408ae918aa2e4c340846708fe306c08b8b6b9022091a586c5a123012be606e822e944311d45c9846708fe306c574811718aa1a041238f9b11ba2884561c47515d211fc2c6859318a24ea429e8abda15601ec2c14a2188ea2ba423f8c1b06c22fc40838c51143f197c3484a1b88fe1f8a210c04d06620a3a1e0c2e712090efe1e08421077d0aee15d85589403017c8f949ed8a263392197c6ef065e0a2a4f0d19f0a32262c8da49d78dce142c92580811fe2262e339853d203d246e48d82e30592392a48dcda5059636a2476c62d0c5618946324507844e08a42834273871609ca461c71126951ffe03b81e081c31b54279891c805b00b40708c6c87a7103417d40e181c20f4c3aec06f1aa50f4e6868d4d1a6a19645d583d30b0d1bf667e8d0709b63402070c0e11a9a2eaa070cd3501c234322cdc1a919c5129605e80bf04220bf21e9c15d18ed0d7602086e120bd0386111822902121d3c085402d805a038488b402d8cb200b45d5807b06b9046603d891a805b00b426b8d0d1f66046421c83d30afe01ec58684a487a719641aec58701c334343b18118805b343408c8763005a166c680402d8dfa00b408c83d31a1a126c670911b11860d7448d813f157a33f424d8ce10452089c015825f01c200d404988151f4643d43ff40e181c234da1aec49b005a33841ae805f00b632d21aec49b005a33841148227118600ac12f86fd0232343488d83d30eb9038611182291a3603841ae8cda91871bf408c8d0d2236126c0168ce107a6088c114805900fe01ec476875d0e720cc417a81110a8e230c01a8be0918733a469b8d611a921c1c496475d91da1ffc3ae8d57199200d49fc47ff844608a46968d610066336c0498317102e04447f592648ebb088c114875d062e04442a380e121ea490443440e19a3634dc01980e124c51d766398d1b19b634da37ec65917561bf403d85868dfb0f4c2cd8bab1872016464d802f012620547d191d900f234e487a8d728b37046437e859b005e00c46458c6b0bb2327c4f6875f192e178c3da8ca68dfb166c0198cf51a1a00b42cd8035044608a419887ff0221166e030802d02320f4c686822304521bf4461859b0ad231dc0ac8111027e0c5c1988093102a41943ae8cdb197244546b048ff85d61ce2476c1531401218e04281648f53007c84546fd87a630e4686811920ea1c143b08d9c8b3714746cb435d8a8e275a016c00f17560134025804f005a04641e98d0d087e10e41ae859b0e1e1bf43d4835b056e0bbc431806111da23fc0f8898b012a239c40a90650eb9262e6b08cb9028e491a47fc00f1756012c0168cdf13c231a2476cd51196e1c1494948e78cae07c4875886090c7355466b8d231976352c370814725711ea6111800f1756013c1ae8d0d02321bf43d486590b0615a40878317009a00b41e98cf5241a33f23d4c65902b2160a2cdc7a906ba0f4c0078bab009e34dc69c84df005a35142cd8705252632d23d4c35d1a1a04641e986fd052200b4007859b0f5232ec7948cc48f53017c0a38093102a3e8c83290f5211235ca37ec00f1756013c3b186fd09be13c46b446fd9aaa13946ab459b887e10e41ab8bab0452089488b815902790d7608c835d0b351aae37092b88caf1b8491c459b8cae194c0078bab009e012c2f3435d801e323208cc08507a6343421f8223087204641ae84d71f66342c27584fd09ee288465587a91aaa166c007802d0096013466a8d211ac215fc1ad86d71972016c0a3834b14361aac0478c79102e205469b9015106a1c548088ff504e6218c2f883b102f206d467446ab83c60794355459b89360f4c68682230452338463b81111a6e056418b83310e0232e469088e700663e9446d450784be0134015435d86ba342a1b5cfeb24f604421aec119010a3434111822906ba126c1b58507005a00d4019803119c21ea447f811111da0cc4745450782320d741b5859b09360f4c2838ce1009e012c0268d5716d6051c2bf8cb88a0f04641ae836b0b36141c1e98d0d044e08a437e902111da3a2c6c08d3b0dae287a37ecd371316017c65c81470dfa024a476c6ed24ed1bf6a008af88a0f34343d483d3001e0164040807b212a23b409f8507012634dc9558cb88b370dac1ae811907a63434111822909421bf42cd800f00b201ec476856918ee044409f83170662) (ReplayFast.packedGroup 6 0x491e1329142a4870ac47e952419f9e2b0a917c921108619a456187cb01ae1ccc9175239861e1102913c435085a0ea28c6c1bd2319487e03780bea42f42cc7ce5107820e441a909c1b7242142ce09b90b2a3bb10d43f451c784ee0bf28e2cfc50bcd433e31985bd219d32b69d4853d026e32b28ccc6690f9546262368246a2df04e48b74fb1844e0dd47d850f38cd2113c8fd822c9fbf0a040ca83aa8b2f445c61a84d721e62ca47ef8bf722360d042d28d7316ce447c2cb873307ee360c5e64fdf94ca462423d9199236e16948e38fdea36f299411291c51b2946265948c49231211fc185931307de45845cc81a919f239c48058fb0a3132ca461091891732045c8db91dd0e4e09dc812920385fa01cc18251dd984231245e6936d07d6480a8dbcb2918920fbc71a5189989230845949189179a0fac14985a5241e3a628c4c4810e4e46228c8c27d005543ce8c88bf721e630d22cbcb67223e3aec75987370b2d43ce6b98b671ace447c4258737125643cc62d5191a22e30d422c8d5d236e0dcc23d91991a7a47746108c5f16ce1fa43d08cb9109e46445cc8d81822e11b46c0519198e206fc8c882b6a36f445c61a921308fe46dc81952139aba415a907d36d2629483671a936d1d31480e1498e98a3f73f3c7d551f383320e92879cfab0efe43ca8f7c5af23d9479e855800f2151478e25693c69fbf3f7c3f451dd88b211ec1b98223032211041d283270469474603e82b6a38f08a432c85830b0e132c09e51c588f63f7e1b984591f86110482c830f1b1a1c8c1418fde831306240cd802a976b14f45da85830ce61de28dcc2230a7a19ec3bc8582a36f0c2c7e98713218235763938d5ca36b10ec1ab45978b2e1aba8d5c6731b35362e3938d8aa3471e446c651a18e461db28cec7231b1946661b9847f06163ec47e98653005a30e413090330e6633c42d28d592786497c6c6519783320eaa8c8c079049d462613b82fd060a029448a5187922a01e47ce518588f61fa28c1c1af03f545e606b8ac2a2eb06bc73f507f887610c421f907ea2db10ec21883a6a2d706140155169893a501a3bec3770ef9458e1d383a900a20a2a502ca0514121b3a8b0c47f02763ffa8a9c5430e61450e1ba802aa25f11647d88fc306ee1b3a88bcc350782445a6b4c673095a35a42f2511b97ee0d84610511797ee445c399911b223f11343348d671f9e1f2a88dcd7316cd445e5fb85a51b0644361b28bcca20f19ec11e51058efe0eb2879c1991b3136363d08d8ca1d719cc2b850c186ae406c1ad50b18e221e9a3bcd0330cb61c443bc860b0f4d2ed63298659176a15d284ac47f0f421e6c83f508b809e14e267bcf8919ee4262842c191075941fe7e191dd088141ce0d28291077d41c603c8904a03701e415c4cf78096043248cd0991f12012c85443c187821d3c62d86650e921cfc3998a6114ca116401689191732406c610846d20b2312482b840b165235ec42789210f96113c67b8b66a0b311ec99987e8a0af2f3482ac3631841406e23f90192066329c80d4919a0aa1d8424087e91fee2462101c20307592466610879514c2299422c83e30ab23e740d28077214604cc1b18bcd081609dc59482ff010a02c49e4802b18be05bc312877f03fa1eec41f8918a0ab16940ef877120aa30821e0c3c1184216943b690558e4e414e1b18bcca09f066420b503980f20bfa812d04b21563eea80dcfd30272241280cc47f1ffd40460658fba918b0ddc22045978b2e23144834fef836609027f4c19907593f7e25887910ded1ade35b86b50f4d3e1e6b083ac91f723ec42e4e4b88823f0c18786ce969712745a54e2980fa24521e0c45908fe0c2c7e99313066e0f043f44da992021d626d2c06f049d367603982b29b3712b42b8431581a20c526ccc4ad0c7617aa6cbc3930881365624087e89b27067c11e4d9192021aba6c6c79b0d9d32f633b8cbc9b170a8c05c83029b130f342ac4d8782ea1dfc2f54d858c764e326c1c7270ed9360634182469afb16748224d7b822e06a41204d7788f211026bac5af095a4cfa6b9c45b19ed35be0d98683048935ae22c827718de0eb26b4c6550ae1359e3348f689acb337c14580470a71358e25685ea9ac310ec19e4d5f8b4a1dc26aec0b904ee0c126acc4590506355e18583369aab0b5495b4ca5994a4c426a9c03d254922fe26c88be98f30b2463c429980be0a626a8c223279d353e111904e9a87017c6a14c7f89d231fa6a6c0412425352e37f92429a930bac9264d4589de479a6a0c4ef238d24b602f892c995314f465449d799c2275a139c6df04e5121e019848699db01846764d3d88f64e3a69dc5bd275534e634193da93fb00c44fe4d37888e4ba2697c459260934b601e92a89a570b5c9434d2585ba458a691c08123dd348601c9196965f189c5974d1d80ca46da664c44b19912b0e2278ac293db01d44f64d1b8082498a688c4f5220d343603892c29a1711349a24d0788be4b3267bc67725c133be337931e99d318248124ce78596460a671c7050696456a46bc22311ad1086377842099c3126c6704cdf80aa480a66ec67d273d336617b92c099af14948da4cd581024042668c0552181333623f8ca09993199c9ec4cc58cc6111c315868f1fce4f32661d0171f660cd2660d0992796043265ecf892132032c8014cbb833a08f265cc44f0cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x4d1603780ba8ae346042b8804f21754c7e1b08bf6a15742ac00790baa5c314f42d08d95256b457c2c14d1b8a92346a1fbc3f703f947ee8fd8d66a513212c9ef4de188a24de218ac3150881375e06985432511372e37586e50ed10b6e6eb8dcb05b63782901d3451d6e48341688db69af74d146bd8db697772eec1b08363175d2eee5dd836517c94416077920300550e7e1cf9382876b0ed43a69104a2674acc025909a992f1a0c64b5117a156003c84b5105876a11643c792b4a0ab131c3084e339fee2e626ecc2c51d3136ae037807306a90e5e21d8397066d0f065e683f716510e4e22c839327b90ed61e0847f0769369e2278af89af70b8c1648f34912f0b1c6ec43b58782119c899838108ea120423d8c21173231241da83e3222e315444b840b165235ec0d49104912f0f0423a8bcd078211d482a43b5878211d461084811732045c23d8c49086a44cc22c8381112e0ed413b83a503322ca40d4931f201236861f78e70876b31245e6937f26da0acc6ce92e11b56369c03e83b51b41225e1e08475184212045cc811708f6312421a8459027e38cc13b83a503322ca40d4827708b20bec44b93691c5d38ce1e08475184211ec6248bcd05260e0489992e109022e6408b813f0b2e36d49af8e32a7cb113c7d7522f899216226d2d331194f454c367489780de40921e0d22f1b4a298453283c1194e0abc44b4ca787820c2c6d2922f14c2299465393e4a5c304fc04592e09b4b0f046d283fb080e48bc18593e4994f0c2c22c8277066e1ccc0168ca6a7cb40cc38990c0a7c713746fc522f9fa60f0289ec44f245d36968c983c09a5f0dcc1eb43c1a2660e0469783e307823694610913d173211b49f19056a27b34bc1e0913d07fa461a89ed17d1b293696203917d0fe61f8a1e0cd2f07c644cc1c0913d18420f045cc846d1b4a4f8e20583fd165231240d48d7b10a2445c41d8c55011218b40fe510590a20224316883b03f9369689e9056878344f46108363227a2f341e0811298df01c46d243c1a27a34bc2058b29027e44cc1e08c550c5a02241f18b290ab23e740d281fd1072210c4908d7304ee11645b38c6f089e44129f0c4cd26014c8606b9320a7bf24ac3e653dd865211029edc55900ee3e729ecc0bb279e011411a513d88b244f29e7c04301754eae859824ca73f19442c5538f8a7a162a9b4d2c100e2075a8dbc7210d9d414e38587e8a023412c855833a9c87131c2c14d2f88b204fc2428a6514c23084721905304ee40441b982a9055634bc1d291b7060a1b949b48b99204a045c6d18cb1029a48e42208e090d9e012c3bb909302d60f6a9b4c3731a5e09dc22c83a5090a44cc1c0813f03a63e9c62f85db165218946df808925c3165c62a51b7a0a609dc22c901106e60e9472182a9090a30845329133070204fc97091b71732409408b8cb10882424c0c28597017946de9708459090a04fc7d391b70179404682982771c8611642428c211fea4044182870f201a01e403e824d1732045c6d18e39029a054c7048e3b24e61c9c71b84df18a9404622c84851892414c13b8e4318422984532813f00e64da459490111732409408b81a91c5e4b040eb50118ab24b8413b845925824c148088f9ca5c309dc22c804500864b82808d3c9212640429b4ce4300e64ba482982f11fea11642428c49184204fc05680b918aa4da45cc9025022e38e47238e3f1c6a0ed42738e2f040e38f2829c459090a415a721c459090a30845308a6520a609dc17d82fd1c8631241b983d907ae34bc1d2870b258201c43bb86e5008a00ac36782292471390e22c84851842390c59483ef1d320d2475d538d808602f2721c459090a3084829827705f604fc05680a126d22e6481281171c660d24721536994c22994955505388b2121482953658e2601e415b535f80de02fc9a5c01102794d1e9a382d9059a3a0a9a3cdb5058236ca9a2d345059e0b346e053459d460b946da45e18d9e17847db5333861e454a876d0b3049a161c0de90eca55715649558f9ca643203c561531f80f201f4717530580e2077292bc3ef165144ce9828c632266101c92b531180860cd2982cc632266101c9824897827e225c7d88229005a30e40158733020a33c2899d13318c6464c982cbdb06c6309a97dc073057144ce8998c62994f356439f8ca6a5e70c1417e92e980e64292972c1cf264135663a48d58a5c33eec966c43b074907fe044862d03fd364e33b8d92a56f11ec95b52cb8cca15343e552c7a6fe3fd4159807d0c292f56043808917a94b0e23b82a31fa544167d78fab02ea4412598c08701162cc28c3c481230d4b061ba816b07494ae621d83ac98df09dc21d8c6f1f761d3c3b0909700860bfa95bc7a30fd14a0e21a9282a56b19d43ee4d6188b235841d252b384ee0ce2955c1b721654aa63a78338a54b1bbc1d6480b9016242294bc31322a54a4e21b87e8a523131c2984cb787fe0dcc65b528f9f6e1232946c27d07554a2e23f83570e263652933c67508ba499a943c79520654a0e1ba9216a5031fac0ef527b832a0e9281ac74b206949de3f59046a4df11743a5867924cf1e3c3ee5265822a4ea2931c04f0bcd495e185931308fe495c819526180de01dc10a52598412156292bc9051fa5493e2638588a37316848dc464f8c9e19542bb524da78a00aa925c19906ea484a924c13b2751) (ReplayFast.packedGroup 6 0x2dea58bcbfd0c522c5aa6cc9f3296653645c054e595822bc43218aeaa9bb53745bb54e39dae36fc70d8ef31de200bc0a68702a9c3189c5c954dfa9be2acc5d38bc9179e2ddc2c986810c85537ea6e89f308d62b841b28beca9bb2dec1b28aa6a9b70d845534a4588da27ca4e9cb7707da2e3a4e2c46b148926ce4e289b32682274aa6cc46913e6535e553836116f553562d28e432162160aa69c35f06c22acaa68c627178d533e30e8ab8a99b164c62c54cb8c3a2e5a9d7cbc317962ddc341846b275d532600c85452985531e2d680fb02cd5316037802b169616b42d280bca98711ec3f487a1256e162c2c385a509a92c5630e8b14a9830dd490854bf91361a4aa5ec62b0f79140e31480890b2a140aa5dc61d0c4e2f4a2fdc67f0bf54e7639b844d27394b0613b92c0a973070495586cb0d821e9aa5bc36306be2b02a5acb0f16320d8454654b398262b841b08beca96344246b754af8a7a03fc2d18f4aa95b02cc0b2543f8cea50fc3ed54ab88f23202a54c12f2081529e2368c8aa81f503c46a530f8676014498754a599be4d648658578a8bf100c06247d98cea1e1c3ec5199889e210c4908ac32332035ca2f509d82ea4272a09c7852825341e33b8d06a94711cc64054a1844619f49474d3b8cee34ea473c03511cd527e04a885b20bd523ea33948f0d9d4d2e037934b01791ffea4987fea7bb524c9ee549d9f8642caa4dc101031e08d2a4cc4131d81080e1e693c92506404c1015305a82a4c12a4bc0470175525631a9054a927008400d813ca0df3edc83754918dd23c12a47c7a9004a04f2a46c42d0fb1522e205827d015a0bea1bfc77b06fd4c662359318a91304e41ac548784d22f32a42c2b31b3a01f41094b3f843e088459f5483a77a10b411c547d8cf6063ca3e5437837250da883c45f220d51be22f946e997719dc22f8101197552062398558a8ff384c8658e84a8fb040c11b43b98cee407a1a1c343077151ee388906ea8f31e543dd5477881a4d22a3ac309088a2012a39c66511a951c622487cca7cf1ad437793e6a8df064c8834be188c22f82a36cea906862012a35c2070ab151a613d82fca8cf008c00e813ca8cb1d0c3a98d8ca8c715fc758546187ce0ef2a2fc73306714b7623492dca8bb05d42f651838c4a460a424c3711091516e6c687e8a8af1d34a0487d6a4f72d9c594927b02fa39c4a2b8e58a8b330d41f48c48a8af436c864545586f60f62a29c0dd1c2551463c29288a89f0df4220544d8042004c085544b8cea1f6aa24c279015a0c12a23cfcf1b4d511612f826105f9510e021810aa883114c24454178cd2505aa05c7a3206541ce0d581fa995f32bc839940aa87f10b43f3543d8ff240ea2b8c6790e9614f42b8442b90fe10aaa1dc7f303bd46d612181a5236a32d2a1cc7f301894fc69f888449f5f113c7d7543786f232d2a1ac1c70f4643baa17c3350dde50baa19c337009a50c6374828ca85f011c146542d909624ac46a542b8dd20ce2a14c7330af1509e425892b1f7950960e390eea82f505c7de54238e9e37827d7c84312423ebc1c48faaa84332bc1ea940a9f9b113c334884312423f326b7c46b1add507e3c291faa83b1ad43c94fcd95863f343e5541b908608b2903c055240d4c660d98683077a4c6412254198dca1e4aa0bc929101e34daa0ac013003602eaa09c66926194a26334844f25122b0aa04c33b066e50060269232a66b008c00a810a9bb3376475b5257893e12642f24b51809a012c1d245978fd6044a1dac59724ae3f6422e83b50fd62d4292bcd7324ad49ee5cc8b290352312292bc13f076a495c0874c8988e2322292bd26f0b2d417600c800f02191ace13e927a8b2f1acc7fb85969fdb19cc2bb86550bd92cc692b8c488b2f165c5988c62976b431402383a49663165c1da9413080e50022cbcfed176a0ed42cb83fd2811165e7f686b3176a11dc1b98381027e41742cb8b31054632d41ec835727fa4cd43d1843106260764856802927da3632598c13f01860f04598505d9fda1acc5da847706e62994530905d054632d41ec835703721e6c3d0843106263004367819527d941761da94089fdb4b245dacd73176a114489f4bb5976a2d9a598cb311b6d359e86d905c976b1acc1da8bf7027e359c425892b03be447c9a087331fda16845da54138d663e5623f8f94a8230694121540f8c8217fa9c7c587271e16748af540d8dd21b941d5400d889e3ebc0068ac2a81704ec1ac5409a21a2fda9b5d36b06b1501e36286bd0f4d501631885bd280712b47fe540198060d945ed53ff8e261e9a9fec26304c20d5a99ac2af266a01dc1ac4c01a2de3002862c3a527da0a2a192d0c5064935f65dd90ba839f073c0e4802a98030d649e282af00552eee025804d07551ace1da8bbb0d652f56339901e96e314f46be4b3196622f545854b51a06a389c5b88b5101ba30021cfc39f19b92eee5dd840722352dc606d8b7098df31bc05e4cad995a36529fcc5c50cb5485e7db9216a7ef131c86153f590a24fc641d81faa5fb161c2c4854325f929f653c8a7d00554fb61d286f307514fae29e85a115794b9623c92e49aef0dcc6bb53e99f3634e29f3c2fd060a01cc80653df8cea1d2c3ee528d832a4a3290ec0d70e6637862d0921c8d670ed46f0911a852f0a5c14a86b2a7bb01dc0eb537f831a42ca9afc18d0751)) (q (ReplayFast.packedGroup 6 0x242ca93c339174d4dfe137906316094aae9bf826ea1db3654a108d89a6fe45fa5ecc4811f3a2d2c2408d8917b2487c061804921da160ca35949ca1db362473b4bd98d0a1fcc6c490ed026e04eca9b8d9509021fac73b85830a7a15645ec90171b9e17642eb86090756496431e4bd98ab2160c29e86510caa14ec7c28b4b0d0a527430c86090c7a06647d382090bda1adc3bf878927461e9c36192ab05020b04a9380d717b152763288655044a179c2f281a1031a0e84a4e553b8b2631426e7cdcf26ff189c5e3cbc715d20d8c60d4dcf9b9e2f1c55b953aa60b4e8c376876c97b31db43998bc7156e1a4c46f88bb124241a45ec865f0aa939de6ca84811ced43b65a58d950902414c39486bb0f221b9c73b85830caa19442f681a126fd39de8af85589b1304dc09d8b4b1b2a12043f98e77260a42846c4924b277a3e9c05790ed26bf1b3436187a69b1302ec0d084b3278e3622982c13702762d2c2c084c71b12492c7d380af21da1b34a6a4d898ab2525c05d930503420dcc6c49283874a11645d352178332179a73bc4810ab204dc0998d950fe639dc90b85330a6e175c25884b30c7618c42ec935f082e07741d5837525054d7e6c481c920420eaa90bce77169636542408581242e18ec7d3853929aa12cc36692aaa42f131c2c08e770902156409b8d950fe6485ca6a86b7082e07741bb8789002606341d59283875211641455217827608943f98b4b0eda2e9c7bbc4592a6139de240855902762d2c6ca87f30e3e555c2c18f852142195429e8e77277a066431d821d1eee17a273bc7f31ae61c7c39195550902089420b8ba708b239dc7e182810d9e4a0c90b878926bd5556aaa8d94aaaf1c8c38f84810ab204dc09d8d950b02131c88985152aaa53543c485eb033206340ee5555890208941b9879b1c962e9aaa9d07d1a85392e22c8e4aaaa31e242f45013898e444c80985ea95fb18ac57e4b839b7e3b1c7508ee51dea53ac27883491705546e778951b0df63bd2aa7c7990c2555367728ea11de238f46a08ec6aa9710b43f4554998ae3eac5b0554788f654541ff807f1a5d5516015843502e5550ea8a8ff4887b522c21e8110aa47548c182554184c20beaa9fc11102cd54f64218cc8aa773d9c7b884eb1c012cee59d858f167954e64de858f138154de90791e12309375e12f86ef22861d5a5f4cdd707fe0b6c22c8d2f07561d5c0dc819517d12eee37286e90d7650345dd916b02cd513e366804d022200ac22c8327289d46fe00a81109baf0dcc23d95311bad182e93487110c1646faa9ac417160a3ad4a7589d2aa671e643cf9330a28711641948281228554c623d8fc320b145ae022916b01812eee5dd8c6b022154be77a8ea11d1a3b5c15f8f28aa5b3a646db8ebb1d5e00d463c552b9dca3b1c7508ed71c3601b445f5529a9d62ff2a2ac47b0f365152a93c19500ad54964f98bfcaa470bfca90c3fd122954260a381431b3d3fee12f845905060a04085833b086e3fec3f451d78af649f42688cf117553c6e78d91309017116495982771aae445a137ced71de63bd47468ef10e0a1b6c395831f05ae1d64405826ea2ff3b5c6df8ef31dea3bc4763870509d633b436882e322fd47366e687df0c0a231279ec21505c93cd6218843b041e0ffc80983ac9e5705140a48d9e9e4701d402380be909b21341224f1d9fea0bfa78dd2b719a93c6622c87610e1a54243944e7788b21d84391909b06720cdc00a804b087610dc36783ad0eee1fa26f6c681275a09126efc0df01b62cf26e8c047243d365e1cc8d969b9b0dcc8e64b21840a05ca172c0c3082e3c545828ef11dca39dc7508dbf1d6a13f41d981eb16410b7610a839b04350b6e12f837307fe36341eb828523ad0b1655b8e0285830b041728dcd058a0b7416d42e585820b9416782da9b9b37341688f18858337446ef82c105b20b6a6efcf35058637b26e8cf231e3a0b346e84ab78b2a163c55b4dcf9e56373c16282dd1bbd373e6e782d11e353cae7958e0505863cf2582c62b0c4e2c12a8fc6090ab1547670d8e1d0f563892a8dcef11d8e386c6a28ee4aa33546470c814d1b7954660a881531b3d545e03d87df0e22523c3cc84d4aa2b4adc23d84d50f421fa2a89c43b08620eb2a88c7472341543e22c87df0f3e1e647e19331291e540c14191170671543603d87111756182c26a550b9dd63b9c70c8d2b1d15523e36793fd291d046608c9268aa131b9484d8339066e012c95c550786ea541a305c60b24d1541e0c28172aa0b070431a8610aa070c2c6ac93fd1b4928667798e1b1dca3b1c1908a18a33b01dc03c8d2e95a711ec9fe87e916961db494b919c95a3386c7728ef51d4205441a48ad10b1e2b4aa80c76d0a5e1bb43ab54ff86c2307aa7ecb77216253aaa7dd017073a17aa858c6610cbe31723bcc5810ef22af2462c7e9118a42c2a7cc45b044653de7e19143a28611028e3c40b238d3a9e1a583471d4d53d689894f386b22e9aa6dc68111a5534e5ef8c230c863072a5bcb7b29b62e025d3d4f3296e534c5d354f397be2ecc1b28ace9e7f0d2c1a38f3ea9e301dc0378218a9df09dc9598fbb0ec210dc48a82fea9db2ddca75d4e913e510f613b843ca9d311b42358c1296ef2a9c5c0836316ed412ea33871100f6412c80888c52661319607e8c64a9cf0d7c611934118392ff65bb8b8106be) (q (ReplayFast.packedGroup 6 0x4adc99b863c80131ffc23f86190d0a3f4c1ab810f0012537c21d84310b96416c37383a88fff1984331865f16e51b9e95b83ff0c790e5634988df108623747cd811516ee0b963408247083611b460e8b5515f22b3a162c2dd17b21fac3f98b4b058a01bc95582e508fe40cc09a93fd1fd2446439985831f0a00b429e8dd7072a41c438982b923460eaa1cacfd306ae1d5c21d843124050b9603790132186145c90f42c596960b743f98d7317b21a143f582c508fe40cc09c813527fa1e541ca876d0e6600b437390710e260ae494d92b70f364f5408782e51f0a36346eb87910dda0eac29981990c790b9630c84bd1e3618eca8c82e529ba1a043478a8d15da23740d588c70c011b9e399802d27fa04d409c8b4b1fa60d5c21d84310e5e1b9c2c1853d1bae043c831951915651b9e2c085cb20b64a94930439588fe4ff409c903316961fcc3b0905320524a5c2c186550ca20e5483882b9256e2b4c6c6863d033250321cac47f20a64ff45a58357072a1ca487286e70dd217b48b68199034206346008416872b18ec69742c596960b7408a87f31ae62f6434287eb20262c5457a876d0ffe160c7c290c30a7a2314880839520c62f1c55b82c51b7a13dc762439580ee1bbc197828b072a1fa438b84350f523c563c4908c872b0ca4399802d0fbe543c1c984410c7a0e5410948c58b0614f47c2876d0e6600b45a586190a664c147bb94fc8fff2bd43b68733005a2f64809946705ba04543f9858100f6172c82d8abd027a034446295150ffe3ee45d347ff8eda18643f587f30dde0a2c8f687fe918b1db4399802d16961fcc263863b099223141d58ba71eee105a462c6ef065e0a2c6e691cd118a4cc421a908c95eb0b745ec8d730fd61fcc3b08af4962b01e4a9b4af5a026519c5a58619022a46742c18f850a7a445ca9386e92442116419d84370fd236343ffcb772a3253ac172c6610cbe2bd216ec7f31ae62f641c082dd0b4216943b287670afe0b9423f903302724ff494b87ff240a4aac90f8dd10bd6005c13787910f121b3c3cf871320c652ea3ffc2e520660e043ff907107aa3ea49808b09202e2cbc8bf4b099e2a2c1413747ff85ca0e043ff906329a209ba3ffc47f06ae3f4c9fe8cdf22fe1ffc0d0818d05161ae48b747ff99be10c421d903308fe53ec2f593ed1f5243143c4801720fe1e7c59742e5a026487c5d38bc708b2426c80b862722fd0b7616e813905ca4aac81987f317b21fac7f487330ec200b43ff90710e260f5415c929b042e07bc95b80c3292e02ec9e784b31e7a2a4458a836516113cf675a8e8d05a6546a3ffc47f27fa40cc7e98357087610c43978f3d0e6600b45a585810ffe480c93052ab8332068405d52618eae19cca3d4fe988fe4ff409a813920662d2c3b6929720a63fa483882b915a636348b5940c9fd311fc3b69053252e4ff409a813916963f4c1ab8cd9087610c493087231a5e3fa4a4752618e5245ac901c791075946062f383a30bc9458e2f5904b831a00aa172cbd905ba04e419f8135206611fc5a5876d27fa1ccc01682e520461c4c1ea90c106e6412c2c18f850caa19449e98d8ca0972d2c2c08f1b0a7212cc2ef921100550b9616e8139067e1db423f87eb1fa60d5c39782e51e7b160c32a86510a7a4f4c3ab42e58fd61fcc5ec82dd02720cfc3b6847f1fa60d5c3978d6520662d2c3ff951522be0b940cc8f3c9acb14e425684b189621d5a3ffc6ef1aca545a19fd03308fe2d2c3f9876120a64ff494b833f05724adc6c68ad31b9e3fc42c1433fa52e11fc9fe905316963f4c1ab843b08621ffc19f85831b9e1ca43678d2f1fd31e247f44dcf8ca219543c886e70bc90cfe5a5847f20a64ff494b8fd30ffe0d5c218843b2066373c0cc8fa9042a0cfc1d64dcf88fe0d5c8298d2f2a2a1ca420b879122d934be23f8357086210ec7e9929727fa414c5a5872315a61b3c20b878922c51ffe374922119be1b3c0d087890bd50b763f98bd905ba19cc9f591810e9e2e9a16ecbd92026519c5a587f305ba01bc90f80bb218604f426481990a1a03442f587910f1236945d342dd9b9e1fa423d920f087210dc216843517b235cc88b8d2f0fe60b7419a8ba685bb1db480994670dde0a2c82581991f520b7493094fb27ee1ffa825c115082e480c87685370b02412a876cb0515a1412e5a585390992177c6d287890751373e9b28d2f0eda1ccc01687df17b235cc88b8b4b0fe643b45d38459209614dc6e750ed8eda1ccc016901316960454377832f051654c41c9904b0652480c7d4853719862c14a8d4d2f97b21d848768d2f0ce64fac58650eda02601bc90f8519218534be5ec8d73222e1d8480987f31a5e1fa4216843706764884a9350138022003c09e4d2f8ec22f646b987f30fbe4d9438591172a4e1ba43948d2f05ba06647d48077079a404c8614d2fa22e549ca49946721da34bc9ee919d260254645488ee51d6a386c7508ef51b7e3b5c1638c7ca33b01ec5d38459202134be95b919d03b234ba876c41716961ba41cd839d1b1a17ac8898f8497b312047ce8d9517b250842d28481044a1fcc2be90ed0b96416c34285590c1218f41048fa70756097ca5c8281174d416e2e9905aa1db36545ec94210afe1d9c3b285a50fe60e048768dd1255543b66ca9421026e47842bf85a50b4212041c090ed202e4dfc9de8fa70d6e) (ReplayFast.packedGroup 6 0x2d2c3ff832709aa16f40b387c7118a2394053802b22d61a1a472d0632a69231635d86c90ead1f1e37792be87471a04123884f1f36248446e87cb07451a1e1ba922887471a4462b858f18b90c9e35a8bfe856b078400485ad024a04ac5a58d730ec20ad42c186550ca214f46e78af50e521b0c829842d086e0cdc193816702220684931432799ae45ac2f342b58e1a444c39486bb0f2217ac0d0904a83c300242d68131162a0494095812f16961fac0f085831f0a195432c853d056a14dc05a815701561db4a808f770bba1b0c38b802b0f3e0dd40c681db02e50ad63f580090b5a07842c1853d0cb2194432a8131024a04ac097811516961fcc3b0832702ae02ac66b85e70bca06341d183a100560ce47e18bfd08ce1a0415a8246864f1c7c00485ad03c2160c6e787610a7a194432a8f85024a04ac5a58d730a6212cc0b3811108b20c9c19b843704c6424c3f4818d0bab23942f443278ca2195412f9021064e36940c6955083c3135c00485ad02622c54092812b025e04545a587eb0fe6160426384c903c202d40ab80ab0eba1464286876d208a17742ea86bb0f22458a2eec7f308b23ddc20b83d5066a10ec849818d07490f5612f83d50f124cc22eac5cd0e661d5c14586c90e5e418c015950b29960dd42e0818d0d0e05cc2f581a503b61dfc1218dcd109e110c49087c7179d17367788ea10596546a0f0c5810012049409585ad169635cc0f08539095a12cc5d48733005a177c16d81670e72044422c832b86560eb421a94f687ab1ccc016825f22864cc421a87df21190b6e2ee85cd24d1078600485ad0b021d8488990eb0e461324263812b025e2d2c16d8199042a3ea42f583ff0f12078216dc009027e16b40988b150ec2444c3f98d7302ce1c8c26484c70b020494095812f16960b6c1ea841703b6175422c80f7118a10d421b87df066e097c78a8da4918b1fa4a6a87891afe513c63545d58222068402681ef2a5a4d1c58143d586e611ec3f4879b07aa1164725843f0a0e0cda1eac62b16062c3c1af8b1885b73bd47728dbf1de63a8476382c9069215245db42c58d024eb412141e18f4e07843f48027086e329a15ac84f124227dca7389da801335cc3f587f317b200249d49169058a16342d287650ece0ad4061819905b61864108869311ba237c4708f9b108620341ea858b0caa19442a185452886175423f901906b610ec2188bb48bab030c0cc8b77174e0b9422c83390676097c0238283202e10dc05f85ed0fd201cc3bf87951b1a3a9c60992f917650f560618211033215ec4f680751e462eac46242db8b4a030c0cc93a905b6162c32a86510bd2179c3c8804909750b6e2d289ed1e363c8c19c94f2856b16942c693a90ffe45a448d86190baa162c2a1854515aa066431982b504260b6c55b903307aa0d6255bc69311ba3e6ca76948515990b6e1b9847b03861fa41ea835905b64a0a15acad50c6606642c586510caa18649d486850dce0ad423f903320320d6c1ac8713217a3cd466f85ec856b1a4c46e8f9b0ffe53b45d3845916ee2adc15982b5001e1ad484d84bb16130e742f64ad58b1615142a1861927521ffc8b486850c7a4adc20b8ad5021e537ca8494dd0d02539256ac4591ff60ce419b909b08762d422eac58d0c321a4c46e8f9b0b4a3c6c1ac85d50c66551ca768acd96ee2ade7538ab7028e36d46e082cb17652ade5668d6f15a917562d293a90d0a18f495b91d70c0a105ca7a85d30baa1fa422c92f6923716948b493a91236162c32a86510a862bd455b81991f5208541ff85e90bce1e443c4890b09760ce4009800f002a2e9c0f086cf15a71e7c8194ab78b1619543288af507022adc584841715a60f2c8194af5a02e4602569d17d230a105a55bc38126fe0d6480b8d88923716949d4857b1e360d6448d81991f5208541ca915f0fd210b421b8337174d246e1ac8ba7062e246c6bd8b051c7a3bd46df8ea100b6051c639491ba752105ca6494c3001e042c19c8395873653ea162c0090b0e162432a86510cb20b1403a92ab05ba446428b87e901863c8c19fc435085a08441d242dda38a17a2162c0090fe635cc3f582c505ba246c2c48f1b0b0e194432a93a906b20cfc1ca819915622acc83190170bda0e746bd4ab1828e052c6de43958b121a1431e84d1099e0e5248dcd730fe6002416282dd0b121fac917863b09960e562c385450a8619642c4916927521db41ca8261193a0ae423f903306b60dcc6c68dd7120a10c43c883a6872b1db42c385450cb245a49d48359174e11647bb84171af62acc824933502164cc41bb8b5085bb16249d487f30e1a14543948f1b0dd20d6478c8ba6858b00243f98d7317b21fac16285870a86196432886550b1245a49d4876d27a61d5c80c8f77193a0b741ca84171af643b45828fb32a990e5622c8199042a179c8af929319850cfe71d891b156e2f1a16ec589193a1db42a2922f0a72131c26584b30216412416e833f082e2a446bd8f3f15610cfe3288655033208542f481e10f12009c99842dd9c7a246ca6742c58b0e194432a858927521fcc3b0870d2226373c2f385e50e5206841d183a10996426c19f8ba680130b7430c8bd91ae61fac3f982c50b1a16842d287650afa0e5409c800919ca4aac6e880c317560844462d05b0755002630c8395027240cc08a8685001241c438983d50572)))) (q (q (ReplayFast.packedGroup 6 0x2dcc1ab82ed05e20a8c3b6951b21b61ccc0f78b110c4e2a3a588c62715fa2ccc88f8b1096e711fc189907f0eae414c3b649ff84061fcc6b98009021e278c5a582bd01a211fc8198b7320460a9c5ba879916ee27fca8c8bb38c4e2ba25d4c1a104fa015a4ffc10f1b7e3b9470d8ef12a3213f44ff4b778ec21c948a9948e96eb33545978ed71b7e3b9477a8c7d1c352dce23f8341057a0d5c58a8b2f0f321e7c83f872504fe0bfa58acdbf1dea3a8402f86af229243d2068c20313c6034403c954321850346101800913c62d2c5688b2f256e16f49ee861326021f7c03d813d01a22c14a918395872a0c0a582c7610e4a454ca8b49e3969612046ca813b026604dc2ac915f2146160c7c28ad1293a2cbc0e587990f3e274c35d84b90055274e25d80150d9d1cbe4a185e194260d844fb4203801235cc3f587270eda1784101853d23da1cf482290bb008635922f0c40b03321a52101cd7300121c9c3b687eb040617844e980b121021cba4e9c2770a720bfc25990230e5f425c7dd45e18fd635cc00487270eda1fcc1018b4b057a043c46283270bc201bc058872f22de0dd42e0818d02e6274c7c2950093a711fc263850d23d2076c2f5835707fa51543c8907e8e5f430c286951b0d8b18aca5a45e19ae6043c3f580090e4e1db43f982030ffe1ccc0168d650a7214dc36285430e5e0b6c26385e108fe40cc1ab82a329a9178629b807b022a17847fa83fd121917862f0846708f65364a8c8a9084071ccc01684d716960af42408d95027604cc09b85592146274c22c82771f860bfc17e80b128864f2410187112a5e2a44a8581511c4238447948e1693a7428c24088c50bc202c49e491eb280e239635b87568bc31ccc0168d652a460c0c1eac72f1b2d0cfe3c486ce8157189c6294009801216b405585870a8a194432a858916961a141ea85e111ca1db40b2816300ea446439c91bd22a20cfc3f448e58e1a444c39490e50d7617b40cc81a1031a18f49d2802a8bc3145c0b243d5801216b405585870cb2194432a858927520f5478d8af50bc21db49e988e503323f448318b052a99239616e85e71f6605822f0c70d1b9e1ca21eac7eb001202ac2d685870a8a150c32c86510caa16249d48b4b245e132c26388e50eda4f4c3ab929b07aa059405a850d05ba179483187890bc255344f1862512b523968cf81648e2f1a044f9846d0d1e307c58c93e911b917365ca81e196f6332459c40ab8012049409585ad169602ac2e6876d0e6600b40f0853d0ce6262c2c1865b09aa2b342e086c30dcf03e401541e1801216b42e6876d0e6600b405581e10c3204c458a8125025604bc08a8b4b1ae61fac3f986850ffe1b9c4e981990c6623940ab80a70422440438b8b7291cb07843f98d73022a002409781310c3217343f587ff0d0a16b40958125162a02ac3b68733005a1b9c4e9863302ce16b43b687390e6600b483188e496e70c9c26a85831f0a1954328875716a31e442f649d3882e53ac4e98eb71d7648341a482cb16e91b9e5a592b706e611ec7bb86e72a2a0f6431e88c50b063e146c6879117d11c5e22c8b470e2e4b3419a471784be450c1ea87df0e2d2d1e2c084d520b61c448ee83a890cb0dcc2eec47b07ad173605581e10c3200242d68131162a0494095812f022a2d2c6b987eb0fe61a143b088650ffe17742e6815722a22d1c05382070c6608447f88bbb0b0646cc39486550fd21b0caa24b47882e54a406080471ac1219629e90eb2226160a2eec6190b5a04c458a8125025604bc08a8b4b027e1a143ff81670b9a177418b80f7168e18cc7f885830caa1944432819908b208245848337087605cc8494b09a02e2c225a3c41710cb53ac4e98db71d76483416488648bbb1ffc30c95288b9b16b45a5837308f61b9c1ec8bbb236502ae0f08009024a04ac09785ad16961fac31d86310b9a055c055875d0a46145c296917b0b063e143b686550ca2246c7bb85dd03b62c86361802b15ab0dd48dd491b918a1d5c0158791031a17b22e6cd73001204bc3f981e10c6218642d68131162a04543f581670b9a1db43998739005a418c47286610cc62d1a472c5ad169623947bb93ae91cb54945fe846d176517366b98009025e1fcc0f0863b0b5a059c26b861902622c54092811516961fac28a871f0e46160c7c286590a7a1ffc15a841729d6274c6db8eb11d763a641648f28856b0dcc23d87e90f36363472591be83c31fac6b980090b5a17342c1853d0ffe078432a865115ea19647c282b502622c54097811516961fcc3b693d30eae3ddc48d88e50332029c88085e692371db43f587ff15ea04543f9816711ca3ecc90b45cd83c200240959515056a16b40988b15024a04bc08a8b4b1ae61fac3f9876d0e6600b42e681571f661ce448d8673131603e49348ab7956e135248dd0630ffe53445c145cd801216b415a876d0e6600b40f0812b2a2a04c458a8125025e04545a58d730fd61fcc56687ff123611645a885cd11ca0cd40cc80a70876098c01583a50b822c822e6c00916a21fcc3f58d730b5a078415a812b2a2a1db45a581250e6600b4566891b02622c54097811504be450c80b83d522d6119c2f584cf0efe1734a658681048e213c490906915a92d4697f800895ab318430d9548959b19cc4c5905124d2135425b8ab78b82447248dc131162a0494095812f022a) (q (ReplayFast.packedGroup 6 0xf5415a816701ee10f42c186550ca2182c3b68203220209842f3818d2649182e13b84590ec21c9419b84bb212606342f3443d84ee11642d68b4b2a86080c3b08ff1066e32542de90930fd2183456a43d59696102c0cc83d50b063e1432a865115ea17a42f383050f221e2439089d287ab102c38b81992a86522c101802b1fe20dd62e08686856b1fcc3f58d73001205bc2d6816701ae04440d0827d009e17ac3bf87910f120ad43b087570406550c7c242b5802a1ffc5a5876d0e321c8436785431f0a1cc4a8a9543086e2e0c17d87e907c61e543ff826f056a4dbc42242b5845e2b0c2258b1684df189c57e416f8b5a2d2c05b87270a7214dc3b684b32a7e1ccc01682771eee3fd49f740d1801235cc3f580d102de14f42d0858300f609bc15a8375118640ca1bac5a10a7a160c03d8673157a550c82885c702310ad62d08b4b0a7a160c39390452a2247bc3b693eb0e661cf423f903327fa00b4930426f8b4214f42c1807b0ce608946ca8cad20b6182c814904523de0ff46be416f81a2186408a80091ae61fac3f987ff02de0ad42c687650ece15f4137880b0d26043c46e88df1f36210c490843d08160664a2286c500de081c0568bab20b60eac17488650e260dd41ea46c58816066430c869311be210c3ff8115042606943628779172a2e6c6d38b388ef31de4551443d8c3209bc34988df1242210c46e8f9b1016043c3ff81150d0a18f495b8713087a16f423f903302724ff494b86090f321e7c5d58ad50d9e416c8b786f784fe12e437b4713936627144f9443d822a0f5617294b684df1a142408d95027604dc1ea826f08160c0c15dc71321460aea15ac16f01a200246b9868516960ad4037913707aa10f42058633040e02b484b8bab0f5e160c861865508fe4ff456a916e8f5f01bc1ef954b168d10f60379137169618f405e934b0b7a012423f903322321e643cf85831f0a523c3288b5087ab12046ca946b04dd0ad60b780d1001235cc34282b513c618f4205819904260f54065810b222e10f49468ce920650f56068868502de278c31e8d7300120ad40cc840b042601dc1ea845904ee4094185833487ab0024068868502de278c31e83d50fe635cc15a81990816084c03b87171696186408a87eb0f5e11fc819916f22be1704a1b85831f0a1adc3288757097617b43b6878911c91ebe3d795152185278e3428d73001203440b782b51696278c0879335222e202c3a4830b199a40cc3cc8da493c74adc34287f31ae60024068816f056a186408a87eb13c61ebc13b92b3204a1d8481c49e38b7a2d2c23f903327fa1814304879911ca1e7c7c28ad50eda523c8b786ed175123963b087210e4a4a5ca4747af8ffe53aca5b42b5969608942408d95027604cc137840b0c66492c38b90b329164a341ea918719aa1c4c3c88f8505691c5e12f954087ab102c5d485d7251909bea8f863c82df03440048d730fd61fcc2d2872716961db40b7826f00de02c429185170b063e1486186550ca2151423f93fd22de3ec448d426f8b4a1c9c3b68733005a2d2c13782770e7e1d2417f8079204a11fc650912e84df1ccc0168b4b0c6218ec30c8115021e2314137903309620f5489291e9060512c67c284b10a650f562c085090b962ea41bad4c122dd09be3ff8717296d05be2d280090e4e1db4399802d0fe635cc068863b169618c426b86190fd612046ca813b026604dc2ac8795214609bc05885171f0a0dd4a218dd708b20cd417e950b21260f8c0b7877f07aa2a749ad8af087ab05442c98e211c220d2460e4375918a073c472426f8e6600b4a91830307aa375a068c0091ae603442d087650ece09bc065810b021e510c007827d08b2202c6ab84812a4509be3f58d7301a216843ff87650b4a163408a80090fe64acc137840b03323ea410b80ad034a2c4436294e106e91de654a8cc915510e5606e8b3686eb386c779832116f509be3f987eb1ae60024068858d0b4216943b287670afe4acc3ff811507020dd41ca81390ef209bca71827d01791de659785bd0c220694a7086c58d0220441214395822a519c9a58203204601e48a9813d004a0e543f4846708f653649ee9301165d0e563ef90a52a4609fc6c64375801203442d085a50eca1d9c2bf83810902365409d81370ab2428c10180bd008e09bc16dc7f30d89080e1ca82fe81a300245a5820301a214f4339858300f6545416d837527d61de4819843f005a2c14399876c86eb089465642db81a214f42c1807b040619cc00482bd20a254345d585df05b640cc3f4898b2a8610d421683ad0752102c1798b2f1dea3a841a48b1481a3080c5a580091ae60dd422c82770f5e4acc19a90870ec23ddc21b830b01a21fa420592f281a300241ba827708b235cc10187af066a278c84080d08f5f2d2c065810b0342013c2f587890f5e445c23f8ca12a051ebe5a584811b2a1564a4e92b481a300241ba827708b20cd418580d086eb1fcc3f58d730012080c08789ff081606647d494f1042e02b4588837505d20bc41d5876d0f221d5c7c2954322be40ca1bacb4b0f5e11fc81993fd22de0d5c8af83750b8210c42c183a50ca22bd23d7cad12186457c3f48435085a0e9417b87af17660544a8e4b11890236549de8fa726be52e24ffcd73021e1fac004820316960af44f189ff00de02f49a581a1009211fc2f587910f12) (ReplayFast.packedGroup 6 0x17b431e87910f124adc36790db0f3e185a129c00901a203e46b981ef0d0a4ea403a9515017a00540d08d35008e010c02482530b1a1d94959827d08fe0d6c1ac843b08620bb41d2427da0823fd4137c7f30fd61ffca5b86810d22237446f8f9b10860b9475382db29a5094e8b485870caa194416e85ed0c7a1e443c492fc83df4ea415e85a50e4e02e405885870b1215142868517098e042c8248a912a3503e63f58d7301a24ea43ff916900121fcc07c85a50ece07bc20581990e2e0c0c182827d04fe09dc80b82030b16195432885430a8a179c2f686190f121b3c15382ad0556461c15a94b6840706648b4808119aa550c2de868708fe49320f7c0f90ece1d942d280d1275200246b9868503de162c137820308b2406413b833721360c1421b800f2a41080e00480d1275203e42d287670d0a1d940f7858b04de09842a285430cb2194432a8d7322d2043c101847f20664e9c1ad82a7054a10ec218832b0056063456a82530baa179a195c1a117520cac2ea42039ae603449d4810f001203e42d287670d0a1d940f7858b04de19543f990410b1a1fac3ff8203067e0c141fe83a30c321a4c46e8f9b296e1a04a5a903f29650e8ea718b2f26020e6e851860e867f162c2a285430ca21954820916927521a1413f8af50c3218f495b94b7056a01f415687a90f32185a15ac2610056245456a8467034a37b2137c6510caa0c0c17f839b1611080e007827d2a4610d421687df0656183c59794e283df16948b493a90af607bc130808119aa550c38a85bd08fe40cc9e2835b22be1e6456a907f00561e4437b41ef8606080c17f863d04be09fc1ce85bd0c0a133c3be87e910061b3a07cc0d10012162407c840b0332084c7d486070c76437466a830281f31fac6b9800901a203e42c385430cb2194432a858922d24ea40f78459203209dc15a909b0ec209ba15ac277001e00540d095152a8653bc17f804f0e421c9419f85ec83df1fac6b9800901a203e42c385450caa16248b493a9021e07bc23f903306b24ff48af808119aa2b540158799175212e497e41ef81a2161c2a285430ca219542c49169275200243f582b50eda1d5c3c8827f0dda07bc17f808112350ad63428d7301a216242c3865520824ea408790490fd6002407c85450ffe45a415a861921ba18f456a92b70c0a13443f48435085a119c195802b126a250449981a91bd90cae0d0827d10f22ea215ac0090e4a1c843b08d7301a216242c3865520824ea4087854322d20ad493582db14310ad600780152a2a3fc436790db2a9d03e62c484cb0e4e161c2a285430cb2194432a916927521db407c9019056903e60878d6501f2142448d4327890205be588855881f312cc5d440d1801203442d68131025604945a5816f0a7a160c19380f902ae1d7456640f98b5a14f42c183272a8614f42c186731696059c07c80ff0656262c55b865a865700b42838cf515e64fea193c5ad0a7a160c3398b4b016e1c9c264876d0e6600b432d85bf27aa097c13082fe82df03442d68b4b024a04ac0988115001235cc3f587f30d0a1ffc0b78619064e0e8c0598157015218f495b85bd065653ac2c18f850a76194421e876d2202246c22c8277066a10dc1d7443d9ae604bc00480b30152055c2d68b4b024a1fac3b087210e4a335c959843d0bda0634a6289af138254e44c180e31c3110f63bf87890d9e26bc4e09539139e260c071939c87471fac6b9800901a205bc19385ad1696049409581310746102c3198717087a160c7c28655096200ac56a81670222116496044b188161c5c13e928d060a1e443c491b6887b550c7f8830287471a143f987eb1ae60024068816f064e18643ff85ad169604940958131025e04fc08a863d256e059ca7580d70656160c7c286510746044422c827707aa1ccc3b082ff2a46098421a9325031a0eb43bf843d1b7a3b9c76a8d251d1510f659d9289173a163c5d143d584ee11642de8337192a0ebe84987e90c122b521d1c5bd002a068402790db0bda185c3c887891ff10cae2de85810c0e181456a87e9086a10b421c85cb20b60eb412f9190864f16b45a58125025604c405b87270eda059c399802d064e14cc25885d70bb212cc22c827706550c9e399802d0b02416c0f78111056b09dc137cf771e3907be13e83af05fe0ff47fa416f81a216b45a58125025604c4097811500120af46b9816f056a02cc0ab80a903de116413b92b3066a1d84880843704c6546c3f49533165d07be6b980d1025e002408a81310256049415a80b30152055c3f5816f0b5a2d2c09f81ef0b063e1432a865104de1db4880891a84df160c328865505e2335ca9585e7165e063495b81d7260107be3f98d7301a204bc0048115026204ac09282b5016602a40ab87eb02de16b45a582bd03de1db439983272202231426a951b005616f456a915f0fd2119c13783d50ffe0e8ca7043d58896113c58b41ef81a204c409587f30fd635cc004812f024a05bcaa19515022a0ad405980a90eba1ffc2d6813f057a1d8417b82f919ae3fc42de843d0c262b543ef94c51f8607bc221817507aa3bac74f8e750e0e0d24034907887ab54e434094eb04de08b44208f9b048e11ac52041ef824a2b54a6281570b5a07bc1ea8ec51c323ba42a78974887b457caa5936887ab2b540f794c512de163c4ba42b59ae600240b785ad1696))) (q (ReplayFast.packedGroup 6 0x5d43998d7727c909762ea8cc884b7096c12e88048d2f1a5c68289bf1ddd33a605a85308bcb1794537c49b093a16942c14a6d8ce6495a50cca191a6a126434d8cfd1f6d286624c8ec4937f1a647db4973929e0ed451d49478b1a2d2a329c44f108624849658ac28bcb194c50c8a730bca251c4b9858d0b2634bc5364973943229cc3298669093633a434986910d0219fc4df8a6f26020704315897299d3194c24c88df1086248467445e5943229cc32986690932127c69288df1aca1a442c68d7f1a2e17926bfc49b214135f62a585491a8135de7e78cbe9acb1a04a5489be9433194c24c849f0cd6286468bc5e715a31dfc0ba90f29433126424f8ad08d3b16e49ae46538c32126c24e85830ca629b450c8a730d2f1a7468b869694331634227869311be210c57c85ad128d194e3298a191aca26fc112869714e619fc4c58a6e9acb1a042cf8a729433126c8bd46539432163432986971aee29ca34bc6971f6d194e2c686531aca29cc34e8d169acb19a424c849f0d1e291446f877f108651749f24a198cd212646b2866d14e628643474d7789321a4c52288df0efe210c49093e5158632fc0ba80d70e663fb26b2c49d09324f0c2b987331ac3035c6a0d241197d34d624c8ed29a5f127424c849f0ce6179487585730efe1ccc06b92889a4b2484421849919d33eac6c393e499c3126c24c84fb09d23d4266fc04321152c5e36d8b1699a71d8c19c43c3878e0f0a0a0c073229d023e0a0808e999b016c0a484fd012531fe02e8c7e998701840198cd298ff00cc0f582d901292dd638b89da9297152c4a545f78db22dd22facc7f1de23b942718ed68be717cc73985f71dc117ce2fa85f31cf5329e77882e11d69328636d8c7c99371ecc76f4c95a02e03fc66f4c7f98fe3b9c2738ed498ff13e42708ed8925b1c242728153125931f618f82d320bd31b602a8ce1253931ae10880c08f5b01c43d64bff869228025fec2c9029a017c92a8afc97d3019c8b94b7580762dd25ecc061006207c404a4bc5a27202525ddcfeb17512ede458917297531b5427b910a973b41b45914b83893651ea5bbc02f029e024a5bac54f094d2dce28b8607040e3c025a8c709057e34747d2835c968f01cc17680be96770c7c82f4b3780e6011c17480be9667115411a4b2d835240fc1f393f4964314f480e4275807a1b7c13a417f83ce05a401f817e962f0c7c16a949e96230e74a0045ef80e201142f74b0996122c446ff4b159a3a23ac411886895e72bcc7b58f5709da3dba588cf5709ea3dba584cb091c0e137c7b24b0989b613a46fb4af395e63d9426c8f7895e712f42708af2960b1d3ca5746b180661ac257ec05f0592024a3bac54f00761dd48aa4af39eba136c7b54ad59d0a3a641618db695a319ac2f24acd88aa08ea55bc6550ca21792558ce8b1efa0e1c7a74aa38c561a4a54ac1a908d637b2548c45904ee3e1a522c6690d163f947d54a1991be210c4908ac3197e035ca1449ff9a6e442464549e386e60ffc97a49d388a647924e7c2251315271622b87f9206927063f78be0856b198c15a943d153926cea5282691d15260e390876c92eb1d2c3f587d492df1fac81a47418e82497a3a8c7510f161f724abc67f0c3a1a3a4a0c447045924d603c898e923719dc6c24915880a362a472c03318fd230e1658d40912f11ac7f74879880a50da432c18724252136189925e84e700f4139480b888e4f32219c43f005a1ccc219833a90074f448ed47df808249d23d7d3fd18d91e260d28bc48efb01dc7bd477989223f5a3aec9c70c3e255a389c58f0d251bde097816487ab181c1ea46c5889a1f22343d34116910ab622582ac8cb3006400781108c2f33245f64375830a0dd2309c6131e620b246f2461385be225a305c117148917567e79340899732e4561843b1f3113269a08ac08973045c8c444b18a1218f221ec7670b110f5603f84d4875f54246d1814d1c110e8e2f485e70f220e5e02784ba867f2ac46d181531c750cae367830f1b4907be6f981ef1c090b9632a86510bd1080e12f820285bb19f43ee42db8c7614da15ac6610cc62a82156c44f17f10a9e22d8d9284fb189c13e42818b822b5213ec62b151d09be1128d76831306247c442539972237a068c34901a102a622c82811fbe02a41d241b183623d7c26f8f6c8407098c19b41ef89ba37ea0d8c4eb09ee3d4a07cc5930b2a18ac59640d18e0e41e2054c459072d027622d924707520e9c12f818880131a143f987eb1ae6002406893a922d21ffc07c85ad0b0e162432a86510cb2151499e80b3013a02dc05495151936058c088932904ee3fd40d8876d05fa3ecc0f786190c7a181c56a802b136e1a04a75868f1d4e237c5159199131907be8e582dc83631d8430583d51fe103e607c80d122d24ea40048d7303de094c2058199015a02840d8858b0b12195432885450ece51140158ad5040e179c2f48791097506c600480f904a60284056819908161fcc6b980d103de41043f593a90ffe45a413785870b1a1d9ca22820306b2471c17e81b104fa446482d92270fd109f610b94b7034a457c34087e90d22119c426426f8332195432886590a8a0b74319820716421352129cd730012034407c81ef22d24ea4342904104a6162c2c486550ca2150c2a2858d0eca510c959827d017a01cc1ac826e84fb00540d080490bce) (q (ReplayFast.packedGroup 6 0x201c4be817512c205d424f84990cee17b435c86cb1ae64e0c3c94961935205f44b08a3a937f118c11e497381f60a9a4b0c9610d2d0ea622883a892cf12049de49618932127c3c7894f8cea17b249ec77f28f124c67588db709d63ada403c80714c923ee1b883e90f2e4c62403d43d100e50e454386c10d72007c00b86cb04221024201840d14761e4c4f282b9051a1e1445282690cd62822452cf1f0592374a403c1b114e61a6c4a781750d721b2c24c83b50bd61e4c24c849f0cea179a1d4c37307f60ea23adcfe70d251a8e77b8eb5070e3a32350d34715a91a6e24d84990b6e33a234cc66d0d4107be17b828c836306c435184e10d361a6454c81ee8d3306c435184e70d361a6424c87671d911a8e24c869b09363b0a34dc1b109b613cc276849b15323b6234cc1b10936126477184db1da51a5e1c48a868c6f19c435145e58db62cea0f7c49b093207bc7aa84f91ea107be27384e11eb506c60d8849b093218dc15e86990d36179417886971e6e2bcc2f2876103de45347b046c7863a4a2234bc69909b21a6c34b8f730932179424d876115e51a5e34c869b036218dc24c85e505e2136479c806d05ee1a5c15e86fd10b23e8c87a8f748d371d6c31b81b10d360bdc7968699100e01b43ad86370d8e0af424c8f651f021bf442c8fa321ea3e0a403c75b036218dc34d82f11e811d6e3b3869a8dfb0c7c1ae469b8d363bc2363c69b0ec61d947bf469b8d32137424c8ec68d33126c76b463789363b5c26b86c10d721ca431b4697893612647928e8a8cd7114c89f463789323bc426e8ec68bcb17947ac84dd1ee1179627184d91ebd07be7ba84d91ec506c624c849b03de17940d88767161106c60d884e909fe13d47aa41ef8bca19ac3b3863703dd19ae24c849b161118de24d84990c6e136c2738df48bcb28142f241ef893612640f746379bde13cc6fe45e5893612642f28df31bf6136470045e5893612642f284e509e23d4a2f2c49b09323d6426f8f668bab43f475f45b58cd64e02247c5b50c6d0e2624d84990bca0e2424785d50dfa340426c86968bab1754247849d093e1a6c36386990cb51b1e24d893d153217d234dc49d093e1a6c32d45d5891e126c7718ce109b61a5c77d448f9432126c24c8ed31d8633f427089bf1d8d0e262f284d70936126447d8a990baa3b0c7628ec909d6139c6dc8ec70eb60e2434988df108624849f28fab197e1dfc24782110f663aba247c733006e05d406b849909363b0c247801f002e02f4060815b1c6e0c8403380c918fa1b1c403817902ee259c54889608d8f096412b8a7c87131d6c2ea849909363b0c2f288fb15323b242738ec709d636e476284d7091e007c00b8931071225cc0ad8e3700ce032445280c112fa31f43638e5b006e328a363c017003e179426b84990baa126c76188fb15323b242758db909ce3b1c1c48973114a030451d875b01ae176c3634c7d90da21846738c8314fb3a6c1748e86914b126410880b31d5e0b844f243898baa126424d8ec30bca23ec54c8ec909ce3b1c2758db904561f0c1c088a51cb605f41c4897d04223aba452c029002e08340d1438987021ae4365849907121e4c767475b8baa126424d8ec30bca23ec54c8ec909ce3b1c2758db91d8a135c00f801715863854421884b02ba237c4959137017a1a4c7d58e5b042225cc1c48eae8bab179447d8a9909ae007c3ad84df09b613747738ef11b8231f475b85d501ae057456191371086212c72f88df12561a4c7d5838912e517562f2875b09ba23ec54c84d71dce136c77884df1b8231f475b8f050052007c00b80251c3a00ec68b8c9b226e48fc05e8e5f1cf2078c0b488a511be1a4c4b98a7d07021752452cfaf114a349264dc5e511f62a643ad84dd1c3a3c147738d2f0642326a697c5e50eb6137447d8a9909be3704773815b1c7e3c1470e8d170076136c014801f002e009447588231146349446f86930b4629f2692c9211f561b742554d178a9e326e3b28efc98fb007c00b8211017a03040ae815b05e60bb470e8e3f1d1e3a8c18e8b508eb7179447d8a9909ae126c00f80171daa3b6427b86d509e636ec76b875b1d62084405e80c102ba056c15e82f305da385c71c8e891d3a339c7d2923a8eb7179424d88fb15323b642798ed709321d6c24e905b0bca126c47d8a9919363b6254cc49b15323b543b38ee29533345c26b84df18fa3bbc6e486b90d821ca43b182bd05f20bdc1788f0d1d823a5c7568f110db22a6263ecd1709be135c36086b90e520af43b387611dd636f477482f905ee0bc436c8eb31d163a7c54cc04100da2a6463e4d1789323b4c3b38ec491f7179426b86c10d72345c47d8728927b13b426c8ed691f7179468b8ce1093612643b0893d09e235f426c8edb1b763b7436c82f905ee3ac48d38041063e23ec63e493d857a345c24d84991d863b3476584e50e0a1cac6dc82f11d3601b41a4893c9a2f126c24c8d171d86138c7644d1789b213bc76c4ce18936126476984d91dc52816502849b0932338247dc8fb2241341627b93e299c333846f784e11be1338627684db1bf1281627a8ce08bab1f0c35c86cb0f261752363c6c70d821ae4014801f002e1b2c01285d514fa3414494880f27ca33240ba8a0508b209dc95c8fba9a0b1b1c36086b90d9632fc9a08733256628122eac49d0932127c33985ed0aee) (ReplayFast.packedGroup 6 0x38d23e9c26113363a6412f8e8519f239ac4ea86bb04ca0ec41ec83d71f861f4c42c90151f4623c48818eb122be135c39392b11d6d1f4e01c827104da417c75c83810dbe1f4c75e499b9cf2266c1f1826104ca280c4d7822503a611e463883d912ba27dc72e86c304c61b342288d7c9407266c4f5813f047e045ca338a0313ee25746588015004e11bc7e1845508a226240d189f102fa38b2501c25f133627ac08b813f047e519c7188cb107c639cc5018d81109e210c4fb846f1f86115c22a8451141626244f8838527c939e613082631ceb11dc1ab4e7384ca34f272ec3f513e1268e190831d1d21266e4cd89a3029a097c18e8db2934704fc00a801d017a02ec1f187272889266e1f193971336099412f91f301b611444cb499b9cd64e5c72d80db04be264473980b9133639d410081c7040e268c3108e8d070a397273ac3e30bbb098413285dc9ce739ac9cb8e5b07c61c5a736c46f08aa3f0a735c3651cbf0984131836313ee27ac23883569cb7275406d89869c970dc4a304e3f8e761f9c21684370fb619443984e3b998240b271cc79f0fc138de23b8ffe9c5f0a8c7a440198032003c0854e21a7e24f92703c1b307d21e5c2358fac9c0b0ba497d4df98032003c6fc47ab9d7e3ad43d58eb68e830c4c3a04e018c3616543494dff8356187c6f64dfb825e093a50fc593143d2a8e2ca8aa29bf3346c093824e9bef187c3474de588aa19c44298de51f1137ce7ce93db194537c63cf87990d9d37be30f8c989bcb52046c991d49bb31a0425c4dd7861603bc09a93629ba714f49c740179f3a005c2ac4dcf908624849f28fb50f9137062788a6a8d5b00cc0a984e50d59028e05780a3005536f616490f4851300d4278805f0511369619080e69b27032c02580169b1b13d493c4d8b9f3a10b484c4d8980ca43d25d2c05b17492a1e3708a8720fa47da047cce721064aea017c05b005e023a6c3ceed1c8e05246e344af895e040c2b94d858372070c3734d7f82b242a26becdcd0f4d005e00b8f9e8313005c0c4409d802e02726bbc0171c950cae00b832a9acb005c9234d35802e53e23ecc0170fb134be00b916a9a4b005ca3241cf802e073a68dc0172319345e00b945a9803005c6004d01802e4eaa674c0172209338600b916e999f005c8594cc3802e41fa660c0171b1932f600b9094994b005c82c4ca3802e32f23d7c0170f5d326e00b9330990f005c9e44c85802e400263ec01727812f8600b93d496ef005c8014b4b802e4c9259dc0171949200e00b88028efb005c3be4b09802e424a3c3c0170f0d123600b848c8d9f005c367402b802e00aa579c4f11a352b560ad921e9533012403a850d09aa262c25d405180a2482a0f7c04703dd2a468f083db05652a1e019805d012929f60a5811a94e7012c3ef4a6f80e205ac84f81dc94db01cc178915094d7348483e8b768d63017c3584a6587fa1e4a52dc2ed18d5295637f92ae949713946614a3b828e0c7c66d4a3182ba4e320b8c143143105b60b68171085a3e22514c24f0c1a16222aec23d0bce17a402786f10aba12ea50cc2d7063a321a373c01701da1b9a504c01701ea4382502cb0307ea2ef2283c0170a0e2eaa001cc85000641d24ffc01321b127964f28dc105923a8a4f2c2e3059636d24ddc3ff246126a6096847d1ffd239e16c88e68eb718ac3ad434f9d563c3c1a78e4692fb03ec19a494f9e4e0b4c6ec494782620d62440c62b0d1d007e30e89f2802f16d400f80168eeb1b643ba480789c613f46f747f588f215623adc75b1015167e2cf93848f9b114c3fa46cb816a0592225c44b064208ba360c45509091ae60d481171c5d1a5e2758df0893b22f4471449b80121f9a0d8c7eb265500963f584610e9a512a00fc01f0b5a2d2a00fc9470936007c24e80250b162d2c5378c9f0b42295452d81b10cbe186434b813d1376077c34087eb00121a2c5358a310d374b9c46f4697993e29bc52a81b10c322d2c2d08a5b0cbe251c08987eb001229ac51888d5297e24a2322c43126f114d63a59342893f3cbc15f8f42879b11ec2ac8c75079a031224cc46d13fd10ae0be81fa871311843a687d6856f1184978428f8fd62f82118c74d1981005e53280171352083e22a913e805303f415340178462114c1c48a0504561ae424d8029002e126414781a30416083c20681b108560a345398a6d0d3614d4298876321350a3e11883890d2e28a45028a3b100e1b0400f82b7149640341b8828f081a10ac4f2849f052639b215bca3b100e1b0435c801f002e10044f2828d056e127c2158e6d057e39aa215c6b90d964c2c3c9428f87120f8c5028a3b088e201c147849f07210a3e43f89251102203c4be8a051476201c24f828f08564f9469b8a870cba4dca215c38907c6281451d88070ff2504c543428f8462281451d84470e661d3454386690f9908c61c483e30d2e28a45028a3b088e08ac10f88070d7200a400b8a09051e0c2450c840d0802068c525837108d210ac24f839110f62204447880f0c8a0c74118449f8932127c3bf8785129e2a1a215cccf08560e3250cca0914520d7c4f2438987124d24543469794321fbc34b4a1988e2281435c8017260603142448a09051e10c422b8a87143211c4360840d0806430250cca05147608ac4038029002e068c72a831d063e5142502c389150e25863f79046900f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd544f78a0b1a8e0d1c663449f8d761b3422a84830f26282c254849f13aa103438b44a9802a009c10581a2893f098412f849e8913097c51e875d13551216190831f1c550f4e06884850912031422a845107a61a84254475d82fa1d72254c6bb04c21b3412f87930952275418f8f2e8d43098412f8a0b131a0c7c6ea82c91e410f4e35d8015004e1b3412f83d321221e4c3508a0b063e3a5a350c25f1e5e1a84737475d863e3952244c48509111a8618f8cb0890b034413182650d421104350848504be09849f982230d76005401386cd19ea0c7c4ea8f9707a6424450587930e2f32c473246a188a2115424187170d4221ac00a8023027e0424a8c826104be1d9c4a746a189061d7412f82610d411d76241871708aa1144221898713b2279c4ea89390cd21cdc4ef85b302ce3ef406b8929101e08ba254c4a9114903460168fc30eba03423c7c4ef2479034622880d104c2098c3c789f106be0d5c507478f84c21aec13186cd0f261b1c3c28a0b06be0d5c51546c784c2097c75482bf1d25034622a84510d761b3412f80d10f1e261c4ec89e713aa1e4c3c286c68f1f115422886bb002a009c36687d3090642443c7879312c51f4e130801504c61b3412f8023288a03143e994190ec204240ab8eb91d223a9478483551c820e1c1a38a0e8f1f11542288015004e120c17c90910f1e24fc51e89f11a82097c4d188c50b661dc2363c6c71d251e3e35d86cd0f26097c73440d188aa114435d8261002a009c366825f0f1e27c44ea898905f60f4c848879301a225723c7c45508a21aec1308015004e1b3412f878f05f60bfc1e9848321221e4c4b1895b12a624fc068893292c7097c734899092b735044bf80d11479254e12f80d713461d8c0b340d184c2097c6d6817d1cae017c0688e628f1f115422884431272261c4ec89e70cd21e3c425892b111b1e14a38478f93ce19a41178cc901ae277c2d981668ebb00b47e1845508a200540138023027e04243ae888d0346254c3c78e5b130e276461c895a8f1f1d7422a8015004604fc084826104be0bec17f878f0ec654624a9c027002a068c130825f06ca257465880871b5e0afc6d8488d84c2098c1e9895306ca0d8c1ab89ea87a7098412f83d28ebb1d7444649539cb6261c4ec945113cd223622a84511cd621ae00a8023027e042472d8a1c8ebb115400a8023027e04243ae886b288a120c71381511ddd21ae22a8015004604fc084845105f21f4e06287610fa51d7622a8015004604fc08484510eba1e3ca2287d38d9a097c70f8eb91d22268ca0c89f1070e3c223c7c45508a20054013825f081a424470f8e61134632c23aec015003a23143b185af017a1034a2246a3802a0074011822302122eaa34ac75508c2080a254c2d5057e378a1d0c0b30e2d07d651683e712d5027609f8261002a0074132825f00461f4c5018cf903ea1dfc254847b07ae0e8404e83ab0212080470980bd0e4e1ecc70e43a1874211ec4f893fd06c2283a1d0c1f50efe33e43e9813f002a097c01186950eba0424086867b074218c425692e2874304fc12f87d319f207d43ae84a914061a543bf83a08bbb088c2318fc2874302e400e80270d460e8411f81d90bb91a8e2969444874300540118109021a088c12f86a30d321e3c1198fc308f20e823c7c023002a358c086475d9c1e0e1c7094695827e007467c826104ca12a400a80bd18e207d43ae923f0402071c73c825f0efe1a8c09f86bb002a519c34a886b022e26f44e3861b0f1e272a435c6bb002a285c511861b144a1e3e2f5869909751d7667c85dc8d2b38d41c38e308953280c67c871687f328cc3c28a7483eb11ec0fa43a18eba272a0fac99b19f2280c15e87d3027e098400a826504be008c1d883d907ae344c0848e0f1c22384c0fa85db0bae382c70a8e0d0dc2195c42c88611f46229c88184a91c2e135c8af41f58fa604fc00a80231336344c0848c8f04c60ec45018cf904ca09841ec83d70882384c708825f1c1e0af470d83a11c160e140fa878f038e1a5410e83df1c2e440c435888d07f11e3e4b1895312ba1e3c8fd897e87430e842f190c91c2a080402086e11b3e13d4aa9910a9a27098467c826507b2088c35d801504c6007413280231a6a110423190b8933733e43e9813f002a098c00e826504be008c7118d131d7a3a4c084899b013a38b422082331cca0e145164e2d84c23aa423c84771c8933e6501840119f23fdc2f04cf994061aec36683fd19f21e4c716840104c2098c73a82611d5204fc722d4671c8a0d1c5094cf9827e005401187d314060ff4200840519f204241118e5c9c5b04fc00a80230fa6280c1fe8401080a33e408482231c5a39762318e5c9c5b280c1fe8401145a10047164e5d88f63f0a67cccf91fb23972505c9f10f0a282a72ec6bb0d9a1e4c7118a2d1c5b1e145334d7d92c61e144bf4cf9802a009c0d18e0b145a25ac0be8996996327c44ae817d1311280e5018e5f13a9280e3e9826304ca0d945018c8f13b611bc220845708a2287261cc17d1c1528764ec89e70d761b343c987851c45280e09f8015004604244cd836513b5266e1118e6c931b27643c289e68fa739e43e980db01be035c61c8a03143a266c4c64a0386c21f4a4cdc53d0cf646a42ef85a120a11f4e73589d50fa610044fb47d3933604fc73c89eb0fa611e44d79467022e) (ReplayFast.packedGroup 6 0xf40b481e71a6509c600c806d057e2c749398f0b1c4a09c4512c8591f46288e87a8f0e8b33054c2cc45658bca139e3b18f0a8033280c7818709057e099c14884d709d6138c26e84e71b8e3bb47688ef90072006402484a5190601bc42c8e471f46347200ccf0304ce0a447128a2309ae13ac26e84e71b8e3b4477c803900861594252801920ba19dc22f85d91f11287636b8a1c94471b5c38482bf24292876477871c942f339c7234a0fa386352a505c5e31e25280e15f89f19e523c3a01cc709057e05740ad8e251c8e0c7401c8d1d162a2d4443385471da2405466b88db1e0527be43088a72541175615f89f10baa01c405f80bd05f208044f78ebe8bab3b8415f85d505f2435477c89f58c2a17cc5e945d59cf60afc2ea49f1857e0a4403a91fd017a0be475f89f11cf60f741d98ae31e1e0a441a487df182a3bb42bf83588fbf0afc7948ee113ce371c03a8707027e052c0a88e471c4a010c4f58ed123f23c0c28c91fd017a0be475f89f11cf648dc4338feb202a1f7a4f8c20113df486c73349eb80ea099c1488d1513c2143478180bf017a1b5c48e82fd040a01a473d49e782a61ac635889dfa106266a4ecc6fb04c2054c27e8c6911ea1c74770805d11e639ec40d8d93012e399c0f181f323ea181c77c49d5857a0ba41988eab21ce3624723489f8f663afa251c5490df613bc36a84a30e5636a444f49cb8f6e3afa473ca6b11ce38946c98e66938f16fc590456b844616f42b58d3a8ac319843c2891311a90b7623182dc8ab712ec2b0855b20ed0e761ce9232800f00d40039219102e02524dfc013001e07724dec047248926be4058fe71bdd26ae90386730c9e51724d1c7eb0fcd256e23b895a9273089449c43558ce60d5224fc49f005912be33d84ae895700fc255499f89de34124cdc05f1b7926463f58e3e8f5b01143d647518a5a29b20a0c2ed02811b962718be88cf319e43a8438b8dca42e213ac38b04e90a5e21b8cc283df1ba40f7425984b20a5a4c6c10119d1256e9fe8c0092731684656478985221e22054c1950151062622d8188925f11ec68b47f78dc64f9a3e2c3ef23051d0601c8d548d570b6435546b388161aca363c5a313164764114822709a21b9c01584b720c1161e29e85a30b0d1ae62de863120a9120e111898a86db1fac9a1434d8fd650fa199d0330e82330214ac661193e2f3a12ac46112b5080e07f92a883af10b464041798fee05e422982030e6600b4131826508ea11020bcc7f704c6097c0bc820306723e4c230845f01ae28b453389970cd250b456141798e6617843fb817901ae0ccc12a874d14ce35044cb80fb03ae1ccc0168fc283af250c4b58a13003a009c23d84831482075ca3386b9136d09563a6833301ae284c39986bb04c21b3453387c11a8226344cb8a5701f619944a187c506c6247c4ed8255080a102c5208a2d0f2611a41b884490f0a120ca3389b70442045c4478e51069a393212ac9db0d761b3412f8b75288a24e405c87630ec228b43c98a510b222ac20bcc7f704c6097c19a87f708be265c399846114ce35042f08459145a32fc494880f27ca19a469b896b0e9e295c06c89910d7605e401b8a130d9a1e4c3c286c7128624bc130825504be276c1b683a101660bfc43a84050ec2200452082951e851f16132825f0f961f14224877f210a28b24c8c23114ce1994221845f0f96511c4cb498d81ae041c6a089969313102c49c497d88be25f23fbc0d113ed177601c8b0720bd0cf603490f51e1e435c77f4231867a177423d87f7287a0cf42ee8463131228b4118884f0902290453089b70d0240fc11c896a931335cc19e423190fa08c43bf943d14820dc419e938302ea26247c889f7088a0fa41c84989867a118c33e813f0046256c67b4231867a118c33e813f00461f749ef823092b71d34101433d8bc20cf234ac47f08811786130826312b50cf609f801500461a5419e943d0bc11a56084869526690cf6131825f08c21d3419e4987888e2be24bfca4108d2284a4adc47f06ad253e4ad894f08a227da4bac61b1931258e8cc88de92bb1b0c36687e127121f9a4adc459129d254e1fe8e2e929f099412f893f874e2b441d2493984ca097c8f949338fe24b52462c7f1022522962dc914490d73f944ab47d393461d7470f477384be3a1418f94451d821d8475c475d86420c7c7074717863a3532351c7271abd1a8635d86cd14c9166e31287970f75120e1128482895319e44ba44898d0218ac242c6610d1d120e2408fc287a719f44df41f583ea2902068c47501a10d562d78d9a81a303442ee801500460074131826508ae11045d589c50221034635d86cd01a20f4ca1c83550b36114422a84830d421e4c254801504be008c24484850212057435187330ee512262548733002a00746be84890e6e1a8c3b9858d0e2e02f42d985ab14f228d43ad899e8e2f147c29485ea8d471b0c35d82f90e52444429685ea8d430f4ca1c859b08aa1144254848306aa034436186bb04c21b3412f8211081a1e4c350898d0bd6444483146a18d761b343c987330d86005412f8023090a04240ae80b50e521dca2cdc35501a2098c132844104be127e18f8cf486ab50e4131801d004e09941aa8409259211444ae89f5088208944d781d70b350d56a1c83d30d76098400a8263003a1b34132849f08822eac351879302ae)) (q (ReplayFast.packedGroup 6 0x1542869017029601d4179922505160a34791828116120e6497640038dea01540178f031cce34540a382e300fe07c40f281f31d7e39ec77c80031d56339c436881b199a2bf477684d70ab5000e1e482e7250a01f415982b91dc20d0437c84eb000501fe1718d15011e3aac03f80e51dc24a7428482e701cf272c77c40e580fe135c17192bb102a419402d917280ff0b8c95d881520ca023c75581471a2a405c03f8ee10e061b9478585631dd901fe4c58cd4805f399c68a80e71c8e07bc77089e11b8e00c40a3802f1d56002c1648e9500aa0eac03f8e7b03ca05a414c89fd1d7e205c17a883122ee50c2017cd1513c2371c0a3803100b602044eb83ab009e3a5471282d5063a0324017811b068232741778ebf04e234b442d92ba805f032401888291056208480a881901ca09b40be802e83df039c7238e6703de3bb4939851d1c4a00dc2528eab0522335c80b8dc71d2a0a7c1ae8ef8852349cc71280c90286151c2b182911e1512969398e250192050c28e800b1d2a2abc80b8f0b0a8e0a466d2881f1202338c78741ef81ce16348e740e79cce07bc03b806f00f601e473d8dc71dc23aac0058e95006205a40f28059001e0b240738ebf05ea50c41c08f0f0302496c87a40e7806224b4776827124e638940a680e683df0a4474a81ef1df2148480b85c71a2a2c821eacc6b1d7d07be68a82911d2a0eac0f78ee0875701542858ff1131649aa0f7c2911d2a07bc6e38d1524e23aac1648e6703e600c402f84e921fd07be68a92711d56015417b8cd913c2149466b81ef243e2b5477084591dda13841d5922505022c2497643ab9a2a27847708ebf06cf0b1c4f842919cce002c75582911dda49cc2bf851d1c4a3b8414f8ef906ba371c178804915a90d7616a81f309d22b14273429f863a00f48968dc705aa05340308b1305de3afc13888c08523399c0058eab05220a7c77c912d1b8e054c58982ef1d7e09c42eb8e671d7e0e146e382671e260eac6a98a8b00c2084c86e8ee0853f399c0058eab05220a7c1ae8dc705e2012405f435d8c32021416a815309f607cc55a8a8f05de087214fce67007a135c292850b1b8e3b8416a815305350a4601e813f0522135c292850b1b8e3b8416a829b98d23c3a148c2911df20a6c6e382f1026224d214dc13f0b1a00f404282d509f607cc0b380971f66205c78590150bc90a4609f858d0a4244b46e3816705aa013c7d989d71e163b8436d831f149509c60fb81f11df2176473340e181c23afa0a5cebf0f6e3be42eb80e18f663c4a01cc2011ccd00662e39268801734540058ee10032371c01c8ed113c23c0c0a58e471e1e0d24070813f02ae286471240e180723b4400c8dc700163b8478780e11dda34544f08f030092143403a8267052212944f584f91df1052e00c8dc700163b8468a80391da2278478180e11dda143415f834719ce05c40a588691c4a21dc7d98369063e3c2a070c0191b8e002c7708d1500723b444f08f03057e2c747878f0b06920c7c0708e4719ce21a443b8366807300e41388eec80733c3c01c8e470032371c0058ee1057e1c1c14d894b1c4a010c0ab91f91e0614642ea429b853600e4723800b1dc200646e382bf1a2a135c27784ed1e063be4386919f07aa180c73d926900d231cc18b831f063a3c2c712856f21cd0a6e01c8e470dc2010400c8dc700163b8415f8d15027e09c477681511c4a010c14d85e506ba3c2c18b90a90a8e15bc2af8f0f0e0e1f7c3c784ed1e063be493e919e853721647d18f0f04e23bb401c8e470032371c0058ee1057e1c1c1a487df21ea0a6c276806907623be45b98e7a84e300e472380e1801615fc77040398082002c77080191b8e01d415f82670522019401c8e25008609c409f814b1dda144c78790f510ce40542f28f0b0ec63c0c25280e11df109c602082711dda230c7818065057e3c3c639831f053b3c2c3b08f1684e300646e380391c4a010c03282bf02ba3c3c38390f510ce40542f2835d1e160c5c2b4810d018e2d0201cc065057e2894962401980163b8401980191da209c42788eed0afe00e4723427180323b44019800b1dc200e41388e468073051c01c4273923a3c3a00cc05f057e00647818701144600cc4338fa3202a287464185e509ae38947d98f0a803300cc02f800b1dc20afc285801904e6391c1a38ba5102e205480a8fa30bca0a7478586a71f6648ec712427380163b84138c57f1dda279c787401980163b84285870d00be0afc00c8e470afe3bb4787815309f643d477c886d0bb20f5440d8e6713fa39ea00cc2711df213ec00c8eec84e3051c0058ee10a161c3401985d907aa399c73d81e501cf31e47874039868e0afc01c85e51e16039c78187631e1e3bb40f3c4f10d61039e15f870109ee28047d18a1c8073017c512401980163b842bf8e47057e49cc7128f0f0e0e48d2005c2bf00da0064501800b1b8e139426f84e91dda3b4477c92731c4a3c3c87a8867202a175c9368f128017280c00c806d057e002c768804109b23bb45118867202a1592005ca0309ae0064384806d057e012466b854703ce04fc01c8eed09c23be42eb85d91e26399c01e827310b221747d188231a3a0a7c723815700de389418e80e7001634cc0f180c105f20fbc75f41e78032280c26b8049057e09c477684e11df248fc86a85d70bb239ec75f8f131cce) (q (ReplayFast.packedGroup 6 0x660018ed11dda13c40428115029200640b282d5157200cc2638ee080330b547768149022a000c76884f1010a0562003c0031da23afc00c8dc7000e046c0a58eed1b0e13c416f815982ca2ad20a5c11b1c8e00646e38ebf00063b4468a82df02963b8404080510af63a540ac84f50b963be20acc7631e16016c0018a3b1da1052e0018ed109be00d45d2881520ca4454787411b800e00646e38ebf00063b4468a8079126a014478782df1d2a014c776857f0ec63b8478584df00c21c1437e90670985014e0018ed109e2054c67540078032371c75f826100063b4468a84d700a63b8428a8511010244c477c8eed00a20ec416f81f71d2a046c4a581531c4a36346c988151cf620d402e80070369046e0018ed10dc2371c0fb8e4700b6494a029c0191b8e018426b8ebf00063b4468a82df00a601e40288f0f1d2a1c1437084c30d5a1d044568eed1c4a3fac80a815914e5014e75f80191b8e0b7c26b80330032371c03084d71d7e000c76885271df212fc45688b31fd6207468888e51e264a6474a40339b8e01840018ed1006a361c89c8092803309840398045131e0d0400c85ef02d61eb426b8519005604fc0918ee1018e391c03388a1097d0066039898f06821c3c97d84771a2a488c74a80451d7e09840018ed11cf648c41ed83790056031c00c84d70a5614647768ee100d600cc72380cb1c4a0b4c4a54033897e22bc4158a7c8033011413080730e1e4bec1bc802b131e34549118e950ea23be40018ed1235a03040918e3700323b84a12919e803312f426d861517a630ec1348bfa800700cc6e380191e06000c8968eaa8007014c00180191e06176477c80331b8e149408d85ef0be6185473d800b1d2a1d7c75f82c70f11046e00c8f030066371c073c2f700ff002c74a40538066371c68a89e100323c0a019c00300323c0c2ec80331d2a1d7c77c8ebf0bc61ed478940338006014c00c8f0300663b844eb808e80670b5400185d91df213a403084bd006601fc73d85f303da2f1203fc00b1d56000c00c8f030bb23be48188ebf00fe282a047c00b1d5501fe36f803311ca0e1c16c92a280ab39ec6c98e46806f15142ef40198006178c7898019005f1ec477c40198bb2000e03f8ee10032023c74a80550006391c0178f0301ce148c2eb8f1302363bb4271803682372b54179889e806f00bc781808f1d2a015400c80031c8e01bc073852301ca175c78986d300fe3b8437f80370e39039615e82e107a900de0478e950dea006407385230006391c03780551cce23c4477883101ca0a3406080bf201e0e040f181571cf638940b480370301039600c808f1d2a01fc0728ee081c33be407089ca81cf00bc78180191df2023c74a80e701c3122c07040e781ce3c0a072c2e923823aaa03fc019011e01fc74a40e18f623c4a00cc0031c8e00bc7818e671a2a371c01880e101ca3b8408d84ff1df2174400c411b8afe371c755805f1e060b8c7768153012620547d18bff1e1d03966e380e11d5600bc7818e67006213ac07285991dd903960178f0309d603847558e670062023c74a80031c8e3c3c380805f00aa0d2448e8bfd0da23894785856d066235fa070c02f1e060b8c7338031011e3a540728f0b0da23c3c37d80e11dc213ac38180610e3a054c0a688f31dda389440d92ad22e23be2070c02f1e063c3c37d80e51e161b44171808f1d2a000c7238e67023615fc38e8eed11e6206c07040e59e1e00bc78182e31cce00c40478e951a2a1bec072881b11e6052c77684fd02a631a438e8ee10da64a7478982e71d7e1edc2eb8ef8829701546b88ef90f621edc7898ebf05ce0e72072c02f1e060b8c0478e9500aa399c0708eed158e2abc6b88ee109ae3be4030917081c30b8c01884fd02a631a44fe80971dc239ec0f892851d7d023e0018e47005e3c0c733803d00161b5c16b8eab011e371c0a58f0b01c223c480a8c8311b6413471283171d7e013c2b68d7f1dda276478740e19b8e3c0c16b80e101ca3b82070cdc71e060b5c070414b9b8e3c0c16b803d0bca405447880e51dc2038608d80e082871bec787411b89fa15fc77640e589d62952047cf03011e216480a890111e203947858f031e1e1bec395875881cb002c75582d70dae34543768b1d1dda352c77087151531023e16b8c8311b6179471283171e1615b48734003805e3c0c0018e950dae0b5c04780e51b8e143428f8ee11dda1b9487b8d4a81cb023c26b80031d2a00bc78182d71cce00f45d2881b11e6038678786fb255d023e0018e95005e3c0c733803d011e0d2c787408f811e371c0a380e11e163ecc0b88e2481c30b5c2f2831f17d5023e0058eab05ae345402481711c4a3ecc0478f0b1dc2179418f885d1f8a21dc7898369027e2d1c44f408f8092002c75582d71f663c2c2f2831f10b2217483288770dca0da4776813f12162d1c37880e0800700bc7818e670dea000c0008037006238946e3808f1d56339c43688b100fe3b843728eed0a3e242a047c11505d231b439c8ee11e163c3c67180e5120e135c5db4003822a00bc78180031b8e023c1748c6d1dc2019c78780e509ae45cc66588af1c4a455c39c8ce31e1503961749017166e32549a8408f8006371c37a802f1e063aac673886710da2084458807f1dc21b94776851f163a405c4858f0b0a8e38940a180c91b4901fe0178f030dea) (ReplayFast.packedGroup 6 0x339c8948e471cf6055c6c9923f1cce227477c4019800a3c0c0018ed11e4627b40ab8eed1186391a003c0051e06000c76889ef209900160028eab00fe00646e38051245a3b8400380051d56000c76880330ebe122c0298e66806700cc75f405381323c4a019c0191b8e01449168ee1000e00141b38eaa800f014400c8dc700063b4426b80331df213b426d8eed1dc2001c74a85ad1e45014600c8dc7000a039c755403389ae001c74a86e9006648ac7704033800a3aac0198ebf000e3a5426b80031da2136477682c7000a00646e3804715aa0d3c7558ebf21d239ec1d983dd06b22ec2019c0051d5601fc00c8dc721aa04fc26b82f90422001475580031da21ba402390e924a2030473d8ee100de13647878e471dda240c2734019800a3aac0018ed100323afc01984df09ea3b8477c800b1d2a1ba46934033800a3aac1648f0f0066006475f80051d56017c0038e950ebe399c4ef917080670014755807f00a239ec00c8ebf000a3aac02f80031da200d43af8e6703ca0b2404a88151f4600ca028c0051d5600cc77c90dd1dc200148788eaa80330014755805f00063b4401a82cd00a60144436881b1162350c04a8ef903d639ec86e801880a7000c7688035000a3aac26f84f509e23b8477c8eed21ba15fc73d82991c8d01460028eab0067266c7874019a1123b82003c08f000b000c7688005057a0bc417582ef1b8e3a5475f8035000e137c27a84f11dc23be477690dd0afe39ec72381eb00664aea003c0071cce000c768800505d63a5437082f11b8e00d41778ebf057a098400c8ee100c21d047128053102e4054028806b0535014e0018ed1006a2e9463f805480a3000c768800505d63a541788dc7006a0bbc75f8ca109cd00660018ed1000a0bac74a811b000e399c0018ed1000a0bc46e3803505de3afc1758e95057a09845d28c7f1c8e39ec2bf8d931dda252c712400780063b4400282f11b8e00d41778ebf05d63a5415e81f100b6218440d92bb1c8e001c770857f1dda01ac27886aa800f137c5ec400580f23a540298051003200146e380031da2001c733803f028e391c2bf8ee109be018458b84e680f3014c0028dc71a2a05340a38e251c8e013403c920a80b70b6432b4053803200146e380031da2001c733803f00a6391c02d807d1152207495d809105aa137c27a8e951dc227a477c407d80a2139c0028dc700a6391c02d80510032001c733870f00063b4468a86d9253e3be429390e51e2612ac8d78d530a9e137c74a8e251dc20134040920a80a7014400c80051b8e000c76880071cce00fc68a80790afe3c3c77084df00c2014c7858b170eea3a54712804d2415014e3b18051803200146e380031da2001c733803f1a2a3bb4278806b00a23afc3558e9505be01f403c893524163c3c029804d18d2059c7708a890a2a087203eceed000a01ac0288ebf1b8e0b7c0038e6700063b4427886ab1d2a006468a8e4702ca016c55a8a89043a084c28a8d491dc2013445f8e2480d73bb40a98dc680a300146e390311cf601740018ed109e200640038e67007e024440b8feb235e3c4c0288e2516224a8474a4051800644ac7684019800a371c0038e6703e2079475f90311cf500160018ed1000e399c01f870f1a2a488c74a80191c4a001472380511c8e3894776814500063b442a580c90dc20c7447581630bba208c16988a31d7e348486a84ed1df1014629587631e160c8c0018ed10a9e00fc475882510c2439413a8f12800b006471280031da234549118e950dc201cc4c7870f25f6001c7338f0f000a3bb43b18f0b0a9e455447e88a70955001618e80031da205440028ee1233e1464a1291408033000c7688d1524463a543708073131e1c3c97d84770762001c733804300fa00641a881570f5e47f48d680bb1dc2135c29681b91df239ec035805080fb14ac6724019808601cc4c7870f25f611dc0038eed0032200a028c5f30ef1006602180031da234549118e950e1e4bec03980071cce40c475f92bd1dc21364169921a800f1c3c13080070be200646e3875100e64bec022919f1df2263c23b85f304021eb4686877d1f39006600c8eed00063b4468a8085006a13c403e8e7b00ba052c74a875f00a24a6475f80791e2607ac6c386dd0122205c7f584a70a92152c78588ff1c49052e16a80191dda01f473d814b1d7e01740018ed109e200d43878d151b82389402581591c8e24d480d83511e1e0f0c0a98c690466336c77083171a4642ea0acc0031da213c401a81490126205c7f58af30539052e0018ed109e207ac16c8a8680fb0064776870f04c2000c7688d1502d640c403e91d11d7e01441a082df1d2a052c77090dd1df207dc0ac8e471b26121c712415980063b44278803500b605246e080951c4a20540258827228e00aa0a5cd1500fa014474a90311d7e0b7c0018ed100323bb42788035010a098403088e71b0e024c08dd219102d00ce40b90150065001e00c80068067000c76887631e160b5437e40198ece3c5a003c0031da2001c3af8e95003224d44c78c9d00e63b846e384df05aa00ca00cc0031da2001c3af8e950dc201048188e7b0032371c0a084d70a323b840359201097d006677680031da2001c3af8e950dc201048188e7b0e1e345402e84f10032391c80d835107860b543a081530126336c7128817062e032c025823306d5)))) (q (q (ReplayFast.packedGroup 6 0x19a49aa8a57006a4cd457c8fcf008101e64a1823104c600d499a8fba80a301e4028899700b6097c533807f01ae2b0c425892b1f7a3eac516877f0816465a03fca6704be01fc205894f07421d7488f894280ff299c35d86cd04be28b43c987851d26388c18e81788083098c12f8fbb067228b4399888c806b1b2435d8015004627dc08880350eae010470f407980f2019402d899714c226dc340807f080a102c5208a2d06e223ec52e85bd0c6602041188675128602cc12f805b04c20bfc12a899714c2198c032808f1d1a189c3938a50811f097c4fb849f06e2265c223821f002a008c18e8319063e08bc420888f1922343c32d855f022102065168447043e1aec366825f14ce1e4c3e08fbd0f0a247c749888f063205e203fca6104c2097c17d83a10172250c52882310b2a189c53393b50d26258c4fb407d8fd6095400a825f00463a5c0bc831d063e389c786874b022101e636186cd12ce3e9c3d38d9480d71e5c001405184aa03441188051128501a608a931a80cb014c03280d10bc225fa032c0d1013a250c2f08a1308da017ea5489b680bb0024089405b93b601560688053862e05e2028c66f0b72431a020ca670e6e295a01fc4390fcd00ee07e867b025e362a01ac9f7132e038c52b4033932e25ac52e8def14c100be3f893568033116c4c4400b84f6355a003cc852011001615294888007002c0028f0300063b4400384f71b8e1374770807509e63be426b805a8017001478180031da2001c27b8dc709de3bb426e8ee11e1e135c029807500163a5400c886710d223e48ab8f170eca3c2c39591551c4a3394174910f1d5500660028f0300063b4400384f71b8e1374770800b1d2a011c03a84f31df2135c00c86071cf60cf47558715166e0ba47028c9d018226ec99491fe8033001478180031da2001c2778eed09ba3b8426b8cd51d5615fc50b400b80323afc00384d700063b440028f0309de3bb426e8ee100a613cc77c84f71b8e124468a8257008200bc103820d1cf6399c0b4904d070a216442f8fa3106648dc0bf8eab045633542bf857b1c8e49f400580631c4a1ff4021815d0ace031c085402f800e135c0018ed1000a3c0c2778eed09ba3b8427b8dc700ea28c4712800b800a3c0c0018ed1000e13bc77684dd1dc23c3c36a800a8033001478180031da2001c27b8dc709de3bb426e8ee11e1e01d42798ef909ae1b541088a311c4a4b4c74a800ba4760c7442e8877169a0152003c0031da2001c6e3803500ca0014781801911de23cc832881b174a391c005857f1e1e3b8437d8cec801701940038dc700063b4401a801911e6206c5d28e4711e23fac0058eab04c2001478186d51dda054c8ae8093012e3894787805d13b239ec75f8d9300a1006603280051e06000c00c8ed08017000c76880071b8e001478186d500be09ca003c007000a3c0c0178eab00163a540198eed0a520382019c03b1e1600bc755800b1d2a011c12f80051e061c0403280031da2351401988c31c4a3b84723815701961084198807521ce42ec2b7818880770014781802f1d561c04032800700063b4436a871d11e223bc7f591c11dc2144c77691d3000209ca017c0051e06050c0018ed100ca0014781914b000a3c0c0018ed1007600fc0208e251cce3a5417492990e723c4c785802f113d019603480651b8d01a600282e31e0501960028f0300ca01a4785806b1d5601cc78782bd000a3c0c68a87390dde011c3e38e25051a4824197832905c21c5475f8ee107260f0c6658d9d06a6391a035c00505963c0a034c0051e060b8c16b82e11b8e3a5475f802f89163c4c78780051e06001c0348eed0a5200ba034c0051e06000c2518ed080a307c47334007800e371c0018ed1000a3c0c5dd805080ab15fc7234053800a050c781405191e2000c76880071b8e001478182e30031001e0018ed1000a3c0c02a800711e200668b28f0e800f000c768805100323aac039800722a2399c01f80050d523c0a003c05100323aac0028f0305d23a541768ebf0f663c4c00385db1ccd01460028f0300323aac77c805105da272a028cef900a201540028f0300a627d491289ca80ab0014781805500cb0b5c74a405580323aac03980051e06000c02382e101ca3afc24581410bd5014e00c8eab00e60014781805300aa016e16b80e5008e3a5202ac0191d563354029860700b644c464e80551d2a011c59b89bd265226ec143405580a60064755807300b645447338c9d2262335430380551c4a010c52d8ebf24622efa02dc0191d560ba474a80551c4a3c3c0028f0300063b4437d916523f223bc723890106961aba02ac0051e0634ac78740539df2014c00c8eab05da3afc00287b71e05014e77c805100323aac66a8073226250940604051800a3c0c0018ed10086011c71287171d2900e61bc93748033001478182cb000a3c0c0018ed10daa00647708d311e1d00ce0028f0300063b4436a8a0e8033002c74a8047000a3c0c38080031da200e4723803300322b547128d451dd900e60018ed1000a3c0c36a806504e500ce03a800b1d2a00cc7858047000a3c0c38080031da21b54787891d22ca000403488f111de48f473d8feb1f46151c4ea8e251a8a3bb40ad907b007202f2019c00b1d2a011c12f80051e061c040018ed10daa1c7447888ef1fd63e8c2fb8e2513e23b8400c82f31d7e) (ReplayFast.packedGroup 6 0x44ea1c2d37114d10db69b882eb13710bc624b849305e10dae0178367a6e2298a1aecf8d029305244aa802f12f60d7433089810cbe353c4bb435d805e25ec249849706ba1e542fd88cb11c219fc347435d86ba26041b387ef12d90d9e017897b0cfe125c249811312b21f9423d82f112d10d762f8918512d20d746ca81da86bb1f04017897b0cfe125c24983670bfa06cc1ae4367892e1254464889304420d7687d895886a7049c9dd4351892e1254110913a829305240d781ab193e06944dc87f514850d3e330886b11a90cf6111853d12721684257833386662c82197c68f093a154218fc7370aad098e4e8832314d105261318493092e19fc2fe88cb11c21a4c2c6868f0cc2197c18f82230292233445b8491065e274453f803b12a2140c53b853d1642448c25783338b820242197cd4f02fe270a18fc1490cfe124c24b85fd1196238424289ad0b2e2612132c65f0cc226844e289ac8293124c24b867f0bfa232c47088d1107e215c11082451ade1094148865d0cbe19840a48999287a26b20a4c24508da119c121814904ca46c40ba81fb03f30f8c3604149829229a45218a1514b2118c33c8188829346c40ba81f902921a4a131c02f134e19dc6b98a39065e273411086830356098c53188d11fc246c442b804b02ea062c18f894d165a3604524895b144d0c7e22a8475005e319453d831f26122a1218fc7c1063d0cbe017832314c50cae02890be865305d40ce818b03f6069404c432788f2052a191c45508e6052a16cc3b512990a4e14983be82ff43ec7ec938302fe4102132c26514d100be81e82d9005e266216cd03d1266123c191896d0c720b62191d03d1266297c2478a530922124c3118323137243ec73b94a9128a022476b8ec31b76012491f4323926640f452f8683043e123c52986230356098c4688857191610942368291142a19a453487ed03bd0b5e24b849305ad0c7e3328290863b14fc0114319a7ca19a48e44291892e124c14842e98c720ba217cc53d203e16f4114822705f20714268930085f3016c00e84b70bcd0bce25b801c85e306cc6b790370bf90baea3e832685d31fc431b42d98fe21f842d48c930d3e428438892ee85af08c494a42cd8dd61cec159c1590fc10a96338845f1f1e03bc7c48101053f120400b429d89664f1a14dc4910926131c2a293011ea612cc02f429986e60ffc69e41f7895a07dc3bf8d69156e1ccc6b09044852308c446485fc851b4d0439b8927117a155a145c221092e1254326885704890a26078810300ea007213ac7a321a109ce0ac85e90de24f1a138c0b5043109b626389a484cb29644a293871331098e24b8493035617f2130c7111531097e13d87250609095e185842f06f20cdc7e0804d0039095633b80510bd908ee7f3898684671d341b64231892a125c449420388ee463a00cc4ad0c7619cc0c9891b003246942e085bf00a603c4051871f0a7107de33990f31f5605d44949321234907d622f80fb1f8107ce1f783e9163507be7578eb709ba3ac20f6c07b1fe107ae0c1814283cf03242ac416d8a7a19ec048822302da196a0f2c5ad0e9a1dba0e7c01d034603bc11d41b588be42620abc2c71bb500560ab93ce800f00540034189802a0cca0c0c0150d8d05fe00a8d9282f300546fc4171802a38ea051c0150145056e00a8d8482b300546f84017802a005a0a5c0151be5051600a8de4828700545044141802a1b9a08dc0150655042e00a906e821300543ec40e7802a34ba072c0152941038600a8b8281a3005469240c9802a073a05bc0151a35027600a892e813300546804097802a263204ac01519c1024600a8cce811f00546604081802a4a3a03fc015194901f600a8ca280f3005464d4065802a2a7a02fc015190d016e00a8c8480ab005463e4053802a2f82028c01516ed010600a8b4a806700543be402b802a1e1a013c0150919008e00a86ce803b0054015401986aa1954a01401580aa00540bc835f0bc2284a00ac0152952008a00ac0230b5a006402d8033008200543b8944504c6097c011897d00aa1b2435d87eb003a104c22d8c65274500763f5802304be098417f80b7288a0154361801d04ca0ff423d86a1004e0f843d1863d09aa29842fa8b2f07f23bda013c01d004e4adc0ec40158032016c019805504c200740138265002a0be40bc87731ae607d423d83d707b21e8c0ec40158032016c019805504c6097c011897d027e1b2435d8261002a0bec0b380fd0e4e12ec028876f0fce1d5c23d839f08250146130825f0ec205e4028831f1d163a1c6d98e830a921b64144405184c2097c7488ea51b863ba476581e71e0d010601180358ce22292011c05300aa1784397401980b600cc36186bb0d9a00d43f580190f2608e49ca90cf200e10b401183a1080a1e9c3f440238bc2005401194672752043201acf8d0d761b3400c8793219e2572019c05500fa014402d806500f200cc0298034806725ac0208a61132e097c2d9820313ee00cc06b816702c602dc08a8a510c52198c4f9805e8067097c24f899714ce0104561884311be262c019407994ce016c0288997002a098c12f8023128601e403f80d702122b0c3a7884b1f2624ac7de8a2c80ff097c03f89f70eba447a03fc25f255101e64a1896b132e00540138a57266a01e406e81a3187228b2020c9970d3a250c1188a67089e)) (q (ReplayFast.packedGroup 6 0x1934425822d112a24a430c828b034a07a44bb821708120b0e7de8a36805f042401b82650cc60b0c17882d7005e12442498d0919fe12c468142f184ca18ac30e8978858750f452f943d04ca1a0430e82f1148650f4132861d006e198c16b8425083e255c46f8843045a05d4249849711ba231c2fd87951bda0694470880d11c622dc7cd82c3128a36048198a14858732dc3ca82650922124c1a883e3080a27741b382c314a61c6c28087bf0b1e1dfc2548a5885871244249863b016a34fc6b68d5b18f60b0c168850b240e34a21b3c49306ce18ec6b6903319390d9e2498cd51a050d463ca849307ba09c466a87eb1af109c631d8270863f19d401587d4863304bc2c342f9806e087c24b849506310b663f5948d0fcd020623d879b0fd100fe3f3803f085a020432d872d0fb50a6e319819e84eb12dc19980991ba63652132c02f193e298a0cfc67305f10526263853d0b3a160a01bc037005e269c0a4819f150218941b3897a833f00bc01b89a70cee088c0a486190b7a196c0cf8193219e34ec37882d904ca42e413a954b0ab909d60178037134e067c8678d3b0de20b6413290b90b7a052430c90d084cb00bc01b89a71f1a067e01b802f0b7a052430c897b0c5a29c413a802f006e09944e68221029225ec3168a71134e088c33b85bd0cb61864524846b03520fbc14d8455287a11d454287c1063e05d40cf8a3906e21e14224839110f6220c4478e4b060e1e5422093b10c1e1334805431f806e00bc9a989a6853700dc1a84265806e00bc0a4897b0c5a29c44d382230cee16f432d90fb05360044069826485b300bc01b89a7029218640c882d884db117c07d823c814302b443c80a10039062e2c78690806f062c18f81490c32189c30e899d134a09b42d285bd0c2206ec0e28037070e19442a293c7096600721c3c5a51c8500de2de8611038a071ca828201000e4a441148036863f062c0a4862b12a90a3607881030039062e0c58149051a0c7c7c6861d15050c7e1468619070e34ec259831f038a06ec00e85bd0cee088c32d80cf27290e1e14686271a76433c378819314ee0f4c1c38396863f34ec0c990cf0de2088c877930104c2085214dc67703a2017c028829c851b18ac4c0943d12d9062e0a48491092a198414686771ae618ac4b2818b0c4e187446a90bf1f1225c44bc892701ae117c8f188bd12be0c7c4bb418b9ae619843e08619092e12544b286270c3a23544b88979123e062c4ac822129b50a360a4829b0efe0a342a38661200e4dc411c93950886035c3e48927117a0e4a14dc61d26e2433c52f428da6e24e5452c856b14be186c00c8a5283af075c11c40198b5e00620c8c19106ea4d840a181c5013608520c5c5bd031606741328d5100be4f8400e42658b7a19dc111824f1b16459c02f42638cee16f4146424d8d361a3a11bc6331df505261268149005e08dc1318a85059a2a02131c24d04ca098c0a4823705360b363f59343059a33721c3c56b03260f4a14dc65f0446262c53f42638292093411b829b14d20bcc16b826285e71fcc68c429ba87a0994126817f13723e344b68a95256e290a146c6310bd109960a4824d046e2a0ca1e8a5e846f00bc11b8a8114be099419189c8846f0bcc13282f3053608dca5486610922125487d9041070e035c065805f020604044a4828d12750e1e85f848127b641042de8d5100a108de11189370cee16f432d84830b5a15149d280510cee1984683823701ae0e6214dc2f305360dae64f89b88537198411184910926259c1b588d5124a22d4191896d0a0619dc2de8a530cb618c414d436b89020dac22a814a86d7120424d8a2e85e700bc1798a6286bb1e543f442f384460bcc4c5839c85e700bc22a86771ae608e48d88a3912f605d43c283f5261a0dc495b8a4885af125c24a82210d0244ea148c98b030208a41138cfd02560bca126c02f134e09344c28149134a09944d681098fd61f9c21689911c720422132c681070d09364cc8149134a124c87d87f318ea18243068f6e829300bc24b8493029209344d3867f04ca266416b898508e643ec7d381a5132a17f414888c911a2108c20e84291242222c3cb83bd06ba0f8c9a489ac86bb1f243c28fc713250b5e126899908ea0884132802f134e19fc0a48497092a0a440d281b3132a100c9a489ad0f820b5c4698795123e497446a8992852309344cc8265005e269c33f814905221f044d687ef2692363c1048cf284cb09341328998865f232c470869284cb00bc13289a6849b05241ae824d1f1a0cbc0c9937106d6251433f839d0922125452c85930d16190c46f89f91176117c9be855086a300bc531432f92a229fc0c9802f150a197c33f859309221254197868d11be22ec2a880df141a117c11a432f805e2a1432f867f0b26124424a80d7065d09361ae8149005e4dc47c6900704724e54217842d01ea03a41268351073a29fc32f8a84873b00bc330866514f50d4606b802f0922125c24a8351150a29ec4e68a070f820884341873711a622e42ab43518cfe0e741a88a68838706e40e18142873b0e744e8424d90ca0db405b824c873f0db4127439d81ae03d407480fb073202dc6fd4399892212544d8828d13850e4e248849513f20c7c52c43518f820d421c2cd8b06db049c090801c86bb05241ae836b0cfe0db41c283878442125424b86610f82) (q (ReplayFast.packedGroup 6 0x38e43cc807902361c943b544aba0865262254c2771f250b9e19c833b05ce466a0f9c1f3163e0fd461442618e7e1d2413044a7894e34ea131d3c7216e098a253d317219d12963d2879d0f51128e701899f0d2e3d4224fc5952a75125e0e28496868703bc1a1449d838a184403a821480170c2c23f9033256e1e643cf90c100f2002c08d44978376007224ac1bb0306085a051c635014511ce584844081470074051938a883f0374a1e839687b3178c9c140e581ca1c447ec891919ee033c2c5439781ba09943f5802517ea0e5c5b280db1c4e1f9c087842d12dd0e5e13280dd004a2fd43f584630cfa14d448c8cf71fb20d840669327183d0d0e080801c854b021c1f881fc82a3432472c40dd993e318406e826502a20a941cb9391068610343fd4397a7220e5a152c1510f9a0a949c88150854b099415281510fe216a48668771231642841aac72703d90a965e58363183d054664f8265083e054462f8bf516ca53fc23f849b054a47ea0a8c3d9083e05441328c5f08fe3f4c2398c590e9e168429e835519aa160a0a8c26518be307c5b28b970cc21a046ec884f1f36210c46e8ac302a21a4220fc0dd04ca107c24a8c5f17ea0d942398bcb18b200148dc85a10a7a0064a8a858288fb117c23e449588be107c23ec223061611fc2208fd30fd20f3e1e7877b27fd107e13294ff17ea0f641328c5f183e2e5c6ec8f9b11ba317c5cb868104ca19847c894cd0d210f6613283d9083e45845fa8b6504ba11f220fd4ff17ea2d942408c5f093630cc7de8929101e369c20f8c5887b33fdc1ec4493836e15621ecc26529fe0f6406e4491888e08ba247cdd91f3623743408a1e891b1fc496c40a18e4a02849eb448b890205bc243c45f293512162f5827596421704240827488fb492462c44738b2611cc5fa84290d023fdc5cb44738b2619848b08b970d021a4446f892111aa30cc237c47f093510a633086911fca4d020fbc63b03ed109622993788847210c265441f8e9e14f42d0848127521fa409b917b0e2246ac26a441d89720f8688493b887b3401c5fa43ab8d0220446ec40dd81ba318481e8366805f05cc00e400d805e003212cc02f04b10a360178808828b00bc400410588be0be206ec0dd193e2c9a06ecc9f028a0d9c13280dd020a4d5462c41058b520f6206ec26516ca03742d8866d044a04145fa911f0e66378499f804f05190416112874f1bc20414146c333196503765b2826518b2369c06e825d109635045fa892b0e663eac3bf9161183e0eac22c826506c62f2c6b58277226505160a28ff306cd05161b383e1051a0512152c78518650a369d481390a7a16c433882230cb61704152828d096e40120a2c36707c2051429e86710446196c29e85b10d322af42e39004880311ec1fcc7f10fcd0f861b3814518b216a413283d9972e1fc43f3847b03b6311c0d483ef1d0239fc2c884170d46314a152c11f0b8202520a2cff706ce051460f8265028a0a941b08bf486cf0d9c64f8c5e86cf327c1b38b26867b19ec19e93a887ab0c2c23e822520664a2c2208fd30ef60f3c3d343998902052a1c9c4691c950d9e1b38c9f073212043f4849b0c561e541c98c3287871c9c3b843b382060caa1d5d41718650ea625683a18c7a0b921cec62b07270fd42b04367993e317c1328c9f06ce0e645cb8b2707262fd4340847f073a164c62c849b1f2230cc6628b64873b1a04330869111be24841ce88d516ca44f46194393964e1a041c98b6509120e7633088df124223546b98c328733327c630436798c22e5c1328b270cc20d9c60f4397a9fe2fd21c9d3b704ba4ed430c862918b216340fb8c52870f0a8c9d3811523690dae3158a9486cf045c236862b13e50d46330869b09110d0e1a18be306ca2ee21a1c36106c62eb217cc67110a63e2402582f388f2079c0658f9c84af01e412b42f188de100436042d7909e2144402888706850b0e22c827706e624fa145c3410fce1f8423d8f1106960d247248bd11d59099664f8aec820f19f43aa8fbf0a7a041c88385e30aed094e561921d197d08c63348841123e112c65f403784a61222017c02f04ca00dc30e8c9f14bd00be0178481277a00dc132862b193e25b201bc02f0902327c13282310fd21e5401b867f14d2297c3d18a43093628bc1f48560806f08c464f803704ca198c10f8497092a44ec3e08a6884c305646ca42318b2e00ba0f4c84111ba247c56192cb0d2100be017836a80cb18c42ce81f6805f00bc01b82650cc6019416b87c105e629a2032c0650f820b0a032c02f006e087c24a849704ca198c3408895125207a4032877f1f5608c20f4c037043e09943408663092a125c326884b005e05d417c8941147e0664315898080cb00dc13286630d02125424b821f0c9a215c30c802f0bd607a420d8447089e0a2c5348a3f034a0ea4526903f1ade260454184090b7a40ac10c91970c2201d403286f504c107a60f48037043e125424b82650cc61a0444a89290e6632fc161c02f0463327c53441e9806e09943318681092a125c10f864d109608bc06b86190bd60b9411888df0d22163444a8929005e3d2c0f48cbf14fe163c53b876d0a16160a0f4c03704ca198c3408495092e087c326884b045e08c446f8691112a24a4017854d14fe29640f4846b148e0ea416141e9805e29fc01b82650cc61a0424a8497043e) (ReplayFast.packedGroup 6 0x4c425f41e9889e197c0f4450d87f63e52285d43b0045080606b820089f7008c27d8471026216b4284d3c502c60594283c043022113ee238830b272512ae29d84aa89d314ec1dc4383889a1cdc3e08cc901c621044239289111e21c41c144cd88aa03ec4be930f166511761f58292872b302c69b8b5686f7197c22e4023993e008a155c0df072907461ed83dd08760de41bd82ab055201e40e844b1868e38f2215c3f508550a7633a829c886b117c21a44798e9213ea159c7eb056509d611282748867116499641e788f2079a0f2c7eb03c9108e005841e802b01bc00a434b861631da19ac47712a508068c9830b08e210cc2298334829b0804537410987de166a01ec03d1a65034e230874d0fb9001e2638006804704240698023029a2e545928c510c5242c454a92b718890536011814d01a6127c084858f17262ba42c78b2318ae122446f89210ca64d049bd8b6117e225cc6174273964a164c54640d3829a008c263858d000f4adc274924f1c863e140698655098e1ae43188077000e09cc307427d97362a54625414d80460424858814d163213345c0414d821242c4011814d0016535c34083ab04fa2baa0a6d2b7021242c4211814d022a16b41a584b089fb1a04858869111ba3e6c27e88df1242116c81f850398964d045f644fd964a40fc6224423821242c40118b01172a2e6c315869311be24849a08b7b17362484261827712e62ce213bc459233209dc21144cd8d021a4446e8f9b207e4adc60944bf8b4e493a20bcb391a6e2e1a13bc277082d12c67278589068e3fd479d445d88524d0439b8647259d116e5928b2b08522c3a011d4a9256e008c089443d999234dc5f342c98c2e2d7213ecaf108522b02125c68716d108de5b4937b16b108d622e878d0fad0746020833a8337116c0cd8234839f2f7c06f8c1c829b53a427340238012008c0a684b1098e16942c4414d8826008c00585a5098e36547c281590e461db43fb8ba6808f05346db40238012008c00581f3082652dc02381152696479c6db8e13029a09f4575865f039e27ca023c023082607cc0058047174e0af411b8e7100c617c475d834b0d5e2424483886f116243d474c8ff521f210f475892e9126212fa023d4b7082607cc0d293dd1ace08dc6db814704fa2bac32f82c8804743ec004841300461d9c0e8800b230e011a011c4fd0496074400587e9230e39dc3cf8799099a3e140118725174d13f6004841303a2002c24091870fd228a43b38046899b104c023c047174d0ab6156822e808f0bf4181804701790ee611183b884af0c2c12b402d805a1334219439b9fea0e6c308400b89fa40ec00544239242108a280cad926f62b2a27fcaa526f62ab227ec7f30015108e983842288e70dfc239439b9fea0e6a27bc7710ede162437184c7099e1ca2277c497292913863408dd9207e305a12bc2af04ae141c22044cd8e6633c212bc37b0562095a265c05b04390cd66cb833489634f7435c44ab8cea407a221c6e3285505ce21d8173161110d68538342839b1e1487941cb8b7a23dc05e807100ea4c02041c4cd010500e60e68038812315640e58090874f50cc19d41b5836a0b7c1d342cf9dce3acc1678e9e817f0c2c6d580bf008e4c421d3c2c71bb90ace4c882b284c311242238b68846f07cc0f7c4131c6907067ea9470833f077c609405f82b240ca02cc1992809002e00584590012126c71c92b709621f8421a879902360a0c3c883ad209e0e9a024c6610cc62da2005c00b0c6207ba005c0590092002c15a8aa715b62a745d98681198a1a3c54688df0c6624840cf88d509ee2bc2005c0250092098402f805900921ffc24f86930382237c26588431242130c255830b00b24adc11b8765252e002c819847f26264064221879f02b23f4c15c811504f627cc19c846b01ae08bc5ae44ab98462354603405f804a0164024826129c21a0430c87ff093e1a4425588dd06163e6c23f805f203223a408a9411260112ae3138b9318361a04265869084c314f43a785a11bc2017c55e4237846e12aa0e0cee50c664adc27040f98a7a16842c1405fa56e0c2c819847f0f321e7c860811b00f213ea024cd950f3e1e6408d8059208204cc09b822513164adc8b0918704c2044c02f80f90c66016c02484fb082213f207cc4ef0c1243ea02fcd950f3e1e6408d8059208204cc09b822513164adc8b0918704c2044c30c804909f603e420884ff04f9012609991610ece15fc98081c100be104c0f9804928d22f1a07cc61909f6104407c84ff80b613f610e8dd128860ce207cc0f903e63aca27dc7250ed913de23087eb13224a043f087e7056e0e2477d860502b210dc9cf86f3222e0cd227ac41303e63b020f7c5a51c8619542638f8521a21e643cf815900f24682077c22727f10126498804903dd016622f80590b7a19dc65d946f0c66064c253823d01de125c82a44f38816357226dc30b0d290b266f681cf88da2b3a0dacde905923cca04bc7671af5016611185bd0cee196c65d845f0be24adc2a1800b1ae6429c7c481b5095607cc20981cf1d7601642688eb10e0a131445791570eb21cac75c87490ec20cc40ac809709b6449a277c41303e63ad2274c5a52141139e3408b6a89c307cc2098eb289b718c42ec81ef178d12ae82181f30955132e46e88df1f3624846ec84c3970e23545cd44b18fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x7c4335865f004607441cb81e795c2187c54a805d154d074602e80232652076c32f82590cfe187c0f3827b0d1e06bc46f8e7d0fd609dc0e842598cbe311c1b58b9683e300b432f80230cd607c422f82590c3e341c5708a9507322a9a13dcc1301822e3a12cc51303e3197c137851b03e219fc30f868f11be210c12c8a951352105a137c397153a26bc56d41f18a36197c33f861f0d1e237c421825911c220340f887eb062e0e2212ccc2910162d720f8c65f0cfe187c34788e1101a20ec46f892110862374441851503e608dc28f8c29180e30dc0d787c502121e5c65f8ac30f0207f401881770f060efc39a80d904b100b6096802c831b1164137830d08f60dcc1129239031a0eb43c881f0831b06840c680c9073d07d622c847b06e6089491c828303e3023c6ca41e796aa030459c41d1984603045cd412d88f6126a016c65f00460744016845f025a079c33f861f0d1e23744708f9b107607d456d83d508be2a9c69c811506962acc1f8909d08a9079e01181f504c904b61788e3704ca045433f861f0d1e237446f8f9b124234e48b0943d09fd00b60e8865f004600b40f3867f0c3e1a3c46f8843055e197c30f867f0d1e237c42188dd1f36406408a812d1a72105a016c1d108a64ca401684db23260f1481941e7a65209920e8c1d103ce07c468383f515b507e61fa851883e311ec0fc41e783a20b9c1d0865f0a2a11c450283f515b60f8c0f8827b061e03dc07581e6861f19d4230847b0fba0f6c19d878b061e023a0f8c65f0cfe187c34788e3116e237c4908843046e34dc61b8653148a4f945618cbf0f6607c42a787330a0a30bc2db8d828a2b19fc30f868f11be210c20b85190182202c5aa43a187c611ec7e442e78046147428a41d18cbe008c0e882e70742341c56780c1064e2a9a28ccb870182301a283c67f0c3e1a3c46f892109860304280c507180d0e861328c33074252a45cb43a18c56197c340868f11be24849bd823318c10b9e173865f0646008c1d0861f0cfe1a3c46f8921261613fc060850087430994173c0fb1599074632f80230a32147433f861f0d1e237c42181d1193e0abe54e8d3715b5074628c94a303a109ee3a987430139074632f867f0c3e1a3c470880d11be2484421851f16b20744230874d0fd61f5c49e8c7483a324844218685186e194c7d58cbf23324f94561877f0e6605d406b854f055e09ec13c81d1086236543ca808f297a1c643b687310b6e0e820e8c47b06760c3418780c9011e0b9c0e842af8832481c1578f448a3f202c2cb82368a3b0994a51851b96ca30cca0b81e518c1146632f8515193e19fc30f868f11c220ec46f8843082e030422a8c0702fa2d5228ac515023a1a0464f8b968a2b197c46f8843193e2d9469b8c328a27341c13241cf8b26073c611851186f62f7a287cbe70c8630da285cac119922a72193c45f064d141e1a78c2289fb3bec777863d0a1e146c294852709ae3b8c7698dc91e0a1bfc0439195175112a60d7851087b70cec19c843b061a09e406483da88ab187c8394369825a40ba18bc77f0211027e095809e855f17ac2db863c818311b46ff40238182142c0118b24847b0c442188677047a0abc09480508047008c7fb850b01822e5428580c10c560c5c22a8c45152a0b348584341a1622a5462243178a160c5c00580c100462bac5f98b630cc63da442188df1fee0da45ca431780464b6c01192810a16008c060813f062e0d042c6850686d31a04440434180460304285813f062e502c28580c1172a142c27e4317a0661e7c3cc940b08fe0d0418b830b00f2430415e84a9082607cc75d8eb906d221d443988f912024484353915a8a23021c1f581fc8a132aa481f8ae489f72cf469b8b8a89ef19d49e9943e88b710c43ed40c180463fdc0604273952e34dc55f40c1818209cc2858b00813f027c0b2427380461a04060943b03be1fac27b800b04e6116a27bc02303be1faca1d8681018213ec22d858f0b1a008ca1d8007164513262c98428818303040058023099213dc285859303be1fac5bd80df06f62e6a27bc4c90182008ca1d8aa68993030400584c90b26142c011940b03be1fac27e44c98182008ca1d865f28160dac570441589922bc2164c13109ed03060118415018211545c783ef0c5611fc819928109361e545cd8561170d07d623b822308be0c2c07d8fc11e9a490c03c40c18d02030420a802303be40cca0587eb0f321e7c16488dd11be3e6c490903f0a0601e40fa42af88ee0d649e282af00a10bbe46f88430cbe10f2164c681023b197c44040c185de030420a813f00460d04164847f0262126c0f98ebb0d5e242471a882d0239141e098933b02c605942a2850685931a0427d80c10046105423f850911ba237c7cd8843207e0b22284c6810cbe1a442c681310a1113ee17780c1082a04fc011830b062e0d0423f9033264e0d5c3cf901b057a12a40f98ebb06d2364443940d38cea034a177c0c1082a008c177841289530c2c6ac84a90e7e017a177c00905dd03060608022897f2e6c3218b7a818304c42d6816502c612fc9d393a500860302266c4191d822814238c3f11ca5105627d80231ae6105222ad40b0045105623886c108aa1054094835885e34b24178830b0999115622a8acd214e050a27bc5ad26d50bbe09885ad09ee0d64177877089ef04c42d684f6897f) (ReplayFast.packedGroup 6 0x1fac100403f8fd616b43f0811f23161624388803e84df1fac2d682b31b961d143eb420184020aca02ac9910fd640b43d0805484d704ac00e42658386084a12cc1310497169c365415f990237ec21b81b7037a02dc0209322825f37ec09781b7037a01040af423780d2059211ac3710d0606cc3cb931b1c0e0454442888902ca22ec467858d0b4e155462a86490c4217fa0f0c63b0439065604d801c813f169c04f40d188f611843f480d10cea1f7499981e0830b06140ca801c840318cc2de84f683ff0c3499141f982564e820fac44f1b9d079e2da8c9f1651073e2d5812f02c505860208160839311843ee9267281100360b4800c834f088c22f84da82ff0f4465e410987ce03960e78d36806304b46b9812d00ba00c201bc641102500c60188037005a008c62c861f03ce311407281f91679039630f8663152a2e52018c12d12c204b402e8685004600c41b3802d006e069c096805d025a35cc01680370d0a008c018836703ce076c30f867f025a1ffc08e88dd11be3e6c421850901ca05fc2038da081cb313c5af8b91276e2b0c270820117dd00c60188d73025900c609f802d0046039462c81c907de06bc3ff811d11c2203441d88dd118e220c30f867f03f607f401881090f2e317430094bd077e1e0c0fa41c9805a00dc0728c44834f187c0e440e5a9461ffc011802d006e039408e88e1101a20ec46f89211086237446388830c3e19fc09f81e7034e2a545d18b3d089e4f943e4879707de05ec3c183bf0c0252f40fe81f58e1201b427582d111e9069e3ff811d11be24844218c4f17222d7c65f80c115861ccc60b80d71fba0c845f740e5989a18ac54a80e482ff187c54a811d15522de40d388e0825b04b40fa817f005a008ca1e8c59186219fc6628b6283eb04b4a1e802d006e008c62c861f03ce07d46158b8b03f307443208a9483eb2e5447d8c4483e31e5c2b041e7835e06ac5c841c986822e520cdd0fb06a641040e4814303360db20b8c6b502e100de01b8d73036204b20f0c78b013904b60168023193e316462e834f186101563cd808f00aa08d201bc0370b2e00dc93b8037005a04b4a1e8b62825b00b4011866303c2198c01b802d00461fbc096811d11be210c27d80c103be0e52096cb9f0d02331461f4037805a00dc0968b6283c3316408e88df108634dc618412d8ffe008c016803718b2047446f88431a6e04b46184037806e1fcc1e640378ffe008c016803703c2079c59e80c10a1a2d5a0f3c37307f6114408e88df005a32e45d180c1211e30920f0c7ff004600b401b811d11be210c46e8f9b09f6030469c839500fb04543f9807c806f03746338b6f01ca1a046628c3f08a20fec1b9803683a311ac3cb8c9681cb528c5cf40cd88c619f41198991019a03943f041cf82fa4fc2064c1f3082639c203ed32712461912028c353205e048403e832b00a210bc07a8143019248420d6c2691c1d069e41d84a8823b19fc6fb40cd88c619f43f582d90b5a1f6c3f0877700aa1c2c3b840c780fe02043f4876d0f42110c08d402d819a031c016813f0046327c1cb862b0b2e12043f487950b261a4c46f892111ba220c33f805d0a1e0fd49bd8bf906ca2f3c08e81cf02764e9c6578502823b0d845fc40cd819a00b42c98685004604fc0f88422819b327c01680c70046197c09f84230c3e164c33f868d11c2203441d88df124223744418481019a117c1ea805d0fd21e541939187082607cc280813f0846187ca5e8719034e4dec08e8c4a834f30a40d784a903fa2ef40428302823b06bc1c940cd80ba197c09f84230c3e164c33f868d11be248442182370a3e369c61b40c7805a164c09f865f023a19fc30f868d11be2384421887d117620ec64f81d103ce07d40f08b7b136a088c9c18fd92796118c06f8175021a031c06687c5171e11ec6e68441170e0dbc1fa8445071a0e440fd81ff04d61dfc0d681a7051a0b7445487332542154a0fac1e7005a04fc32f811d1bfe119c4d141e783a200b464f865f027e047430f85930cfe1a34470883b11be248446e8f9b097e079c6c081ab1a7211ec0e78115274e126c28782a5069e2f3a0e8c02d0046164c09f811d03a21a140f8c61f0fd613f20e8c02d193e008c09f811d0d0a197c30f85930cfe1a3446f892111ba3e6c0e884fd0012130a0e8cdff1a72119c08a849b2032141a08ec023083d021e04383f6805b074402e802d24ee0742016cc9f03a200b4011811d0c3e197c33f868f11be248409681e78cbe07c208ecb9717ea047463041d1805a008c0e88c9f03ce07d40bf865f0cfe187c34788df124252a420a41f5a95209920f8c27d0a064d0454a8b7a83cf079c64f865f004607c43f59281265607e40ed841322ea09ea0f8c65f03ce19fc30f868f11be24840168c9f082a16b433f861f0d1e237c49088dd118e141c2618131206606ac2c48795097a18020f3c02d193e008c5cb8bf5023a31845cb865f0fd64cac3158a95188d047634093411252226c08e41d1805a197c01181d104ca09bc33f861f0d1e237c421892104e64d04664943d15410746a54802d0046327c0e886850fd6079c30f8efb0c7a13342db83c283cf2d945cb868105de04720e8c65f03a219fc30f868f11be210c490843d049507465b28bf504ba31820c6c1f5031900b6011802d03e219ac0e88973072e197c0f341d1805a)) (q (ReplayFast.packedGroup 6 0x42c07088cb20a6160c47082c1060216340de413b89021fa42cb812308ca410409d8481277a120411290fb1f4e06dc17140578c7612cc05781bf00ae14e417a8218837f12cc2f592d100ad04de64f8136837b0a54345413785d608944c5867309020894091924904ea45644e385c1026e11943f493a90b420b8c99f87a100a504de112867322b2048c0de90410c760cbc09b858d1b2a32ac8bd41bda1f6365408982250ce645642e09249090206fc0de8dd305c604cc3e8805b09090cbea5482250ce645642dd841f0c32365487d87950cfe069419785fe862b193c7fe42e3a80e0dfc18a423b84761a4216ed24900b90ad623483710cfe0fa430e8797061e0ef43258fe285570c2410f838283e318741f481f0854f06640f0414192261b1206ac0d502c204a40a0932f00390a460b18227844e17048ac428b91be210c2e6428587c2360213dcc610302312a139cb5d03022d92138c95718c1096e5f6818117e9094e4ab841e848b2fe45a48ac11b4e2fca006c6810d1e237c11087c1089e096c006422d8556377c5be41e9809e4c5a0eac50b15d5048e1c0846f001103b62358b1e81ab0c44091854101da03520d0c1a1050a544a0e8d41b11bd071e16f82e31d6d065603980ba832319843318afe830335bc0d98f9b11ba4bac4ab86410d1207420b1c6730a7a09ca0b0c16502c6026c0a0412d8a7a168407c8abd099e014c58640ef814e0652032c5a30a7a19cc1488181131603bc250812b02824182004c02900120a2a02cc6330d022fe4664884311be1a3c02c8064801b113c34089f31bda1a3c7f3800c810f164c1d540839086248412940658c4e315a031c031164d01662de84c70b4e02d429884b309de151409285848073043406783b8805300e43358028807300e46034029807201745bf802917ba018c5a98663180e0164608825d18160194606895711ba3e6c6b78c050fe6517a032c6730cc6017401c8b7f0d0200a403286330b7a30240fa862720d5018e01c80870051016601c943d180d00e601490e300ba00a401c8b810d02018c30c861d0c4e00b460d819906ea016460e812d16aa09740f48bdf1f36108c27985b7016a020c1ff81c704e1020e60992c708d6091412381a5022a020c0b0412d83220a9c567842301ae164c288406394220174014803917021a0433081e30d1e237c4218921191a2d54227822f1f561dfc031845913c6304c2358ded001a27ca031ccbf0e66035c5ef825d1bc23072006c063001a08b201cc02921c649dc611402d8c3a307a014cc9f180e327c02e812d0d0a2e0458c802d0b6618ac15a8c230cc2122454a88df1826210c490802916aa2b0c65f8fab27ca035c399877f02ea19cc1a98f4b1fda00e429f84b504f612940ea91df21f2134c16e42b5a4de00b2096c02d025a19cc3a7800b001235d418f412d805a04b42c6853d093600249d480f908721dc45ea8355174d04b601680090681021e9b88c06805b2c640168c1c80bb327c043805d180d047635f941c810f52a402e811d010e19ac56d4087823a19ac02e811d010e122c2118b590cc6255c46f88431242165c61b8da727ca2b0c65f8fab06ce30c208ec11d00ba0de208ec05d193e0d845f3408780ba0cf4096808715160ad456d8a9b0062270456f8423023a237c421892106d9021e02e808706dd0db69f28ac3197e3eac1b3c17501ae1ccc3bf8366810f327c19e805d025a108c30f803116b237bc87d88e1034a20ec0438bbd21f61d3c2d08d8325c104b61b68f9102590cf602e833d06f3327c56d433d80ba0cf41b7cc9f16350cf619e805d193e00c41128be716b218ac9db867f0a7a2f54619433d80ba0cf41b6c32316350cf602e833d02590d4e339884312424f945618fab197e05d406b877f0e6615d432a835286670894199436784ea3fb21a9c673075217b2055c61d01550d362818c4486831684777432592ce0e5a190c8df12e90c7e3428b2f0c7a3bea18ec98b00450c5e31984ca861f0dc4234947523e10c363c287bb121e24444638921281d0c1e3d0879b00a60b72132d39503260992181c29706ad0bc639b80e3064a4d02177c63313f503163f98a1b08fe031489f8431262624141ab402f814e082c01742e7871642e4375876a85bb15e47a584b506390b46668830085672a441eb42af9306046a11bc0a70439072633a81c8846b02d48574111892e4ec2034c02500d1033610980b3176901a693b943d17ee033403481110ff2115c96f92d7181e0d7c5e04111986a01a6a1e8597054a06c46248371173203347c68b3f28b2111411a8111179a09a411b86750fd6116c0344237882203347c68b6718b6038c624846b28b21ccc9ac8d1f11220c1c034c11f264e01a462f4111989216b40598f8d0cea08dc62f86330b7a4e640b28123022108de1b88236846b03340d88b9928b2308411a835f179908d662482350e660d3211ac0b31f1a2d9c62d80e30cce08d408f8c5e854b16cc146c74b0fd626444b7831f085a1f8c385876882231964088805b24c50a0e09193c484fb0de40c39210819b50f461a8597019a06c4598841324f5033623187eb12de03320fdc57919a21f4a01bc17d03f600dc07241e1816a078201bc037106d09ee2bc8575096e150400e4273824a04ac00e8141096e15ca0afc1310b0d04be0af80a7025d08060c28212823f) (q (ReplayFast.packedGroup 6 0x26a482090fb09023e9c0938121036e02dc714804104f24e6466982fe82e31d340e4416f8b5a0c2c0989393295a11dc9b5416381be09aa09dc5c509dd027e11a809f0081018e0118062826f113417840078b4a001a096c5ab0ded04463398226821f1e440d0410b8d7a05c207cc3810011037e07581fe8063078c01840db88d20b5a055c67704c5021e2309456810710ec1e7405793520172026c5932766369a00ccc9f003100e631d84ad128212440ba80d7007236643758314807318ec6cc94030b7e1e4a017c0e302c60582016c633043900ae34081d10d1d00660268123005600640168bf316f62f9c32f8681005e2b042c9869111be22ec490937b17f200e40c983d301ae197c1118d3b094212ac2a84039805a048c5f3804d16f61a0400c8bf3005e2b042c9865f0d22237c490937b17f206c412d402f805a00ac01c861d0c4e2fd40178bf08073048c0168be700563e345fc937b1252226c0268b7b0d0200645f9865f0d1d00b6015802d00ae00e434080870cbe020c06f85930d22237c45d861d01560e5a041c123005600b402b8619032619dc5d9861d01060e5a043c0570c3200ac0c98677005a0064091861d0c4e0e5c62880838b7a0b3413190d08073015c0158193005a00640268b95154e037c2c9861d0c4e0dec1cb8b9300722e6a02bc02b0106197c02b80df0b261a4c46f88bb010e02ae69d84a109d21542043c0830cbe015c05580870d02164c34988dd1f36037c1bd802d072e060406d8c2304f603e41b28bce81f311fc202838681b706c43f5819e8157013404180570056037c2c9837b1f1a2e6a02bc0830cbe00ac016804d154e1a0434788df1242105402b82cd072d015e0c08056810700640158123009a3e3402c405783622b82016c0190056048c0168193217e03d40418057015500b60158019032642fc07a802d010700bc253402d8246013400c802b1f1a01648588193217e00fc34788df12424d045cd8c3704f6038c0e1814301360854132863b080a315c5e790cb0b1e1c6c1348e97005a3a2a02cd0b1172a30c462e86810499015e2db80b5032608e485f863b03c210b421882150386104439382db0a7233449f793931fe900fe33f8681172d00e61e9829d007100be0c98d3b005e42fc25980e9092d00be0c986330b7a08e485f8217042a10bc074809b005d006601f802b0cf6088c02680830056353c02c803f072e006406d8e0100ad036e33f8af115d2198430d868e80b300fc015867b0446013402c8083a2b24adc2e191b9025901ee6a782230c66433c69d8bd5096e42dc2a0811080b323747cd803f005619ec11183970cfe01648ac93a901f2045403d824708ce1fa400c8caa80b300ac6a7804d02462e1c1a78b9a80af315c3308252807f4e6c015402d8ece3a3a015c10b0cc6020c0158137005a036c122402d826e00fc08a810b010600ac02680590d02043c33181231082210c4258f9b11be24ac12382430d1e1a44235846d034a16341a692b701c602ac0168095032e015a09bc03f022a042c041802b009a0164340811f03620e5c12d861d0431036e7b481d480b304dc5bd402b8106042c01f8115024604c406d86810056016409d8bdf109e4622015c03f022a042c04180db0d0216b433a811f036226443f582d904b61f8401582190e221c2c30c80ab016a14da06dc0830216198c0268b7b172a09741458b9b12ae047c5cb40838216198c01f8115009a14f42d080db0316020c339829b01f201ec0fb90ab027a2dc46f08ca904521cf407087e908ce05ba0fbc0f900f619cc11385a103be40cc04a8711096e1354828933f0c761d8466f40838b422e6c0fb80828433198c4f9868f08d6237ca9e8c44837f30cc0c08c28835b168c0b1416f815627ca085c03f009a048c5ac8b4916721a040b78a9d035a2da42648b63021616545b08149037b0d3c1cb410b807e01340b78b390d022a745a481ad16d213245b180f900f6168402481150246139c08583ab08d62d545ae89152a2906b654e818b25022d8c2478b54831716842b8416f809a2ce43408b4903162d8c0d68b69085216340b741ad8fd61f9c216847b04de09ca0c5c04d167200fc2d181630536038c1394133844206cc15a40e3837209f206dc03f0b4619cc14840b98fd61dba01fc04d024600fc0998663275202e45bd8ac117e62f9c3408593047502e6026803f02664ea40878123026e1a0407180db276a382424f85931e5630c405c80af17920a1c0d640e3821e2bac12e80e315e21fac7134137821e2a9c5ca822d04ba389c3f58b9a8267013401f8a9d16922ce49d4810f16c6197c2c9808701be38645aa8e270eca16941ac83af166e1f4a01fc04d024604cc34085ad275200fc024805917e62f9c5fc834f26f62fd449480071136062c5f84059809a1a042d6816f0092048c09b88df0d1e016412e8c31069e189c62c800718a1016662e805904e105be0918b5916922d8c5b48429069e163c5b2800716c104ee490813717ce4dec5fc4137908624846648c3126f63172099c04d16722dec9d4803f172a09745cd408397260a6c0418321172d042e5a48b5913662d0a026cc9f026e1204a5482250246165c3f487950276520c33b8193083e3e9c7fb904121f64f6c9ca816f05763e2c33f86b702660694873804d009e42e412a85eb0b76195430c92590bfe) (ReplayFast.packedGroup 6 0x9403e4059993e018c011839700b2015a011c02300160062031c0572502018a03ec019161e4edc57d4063993e018c0058019161e2c045468afb16321a0420e4063993e0e5c02b805900c600645878b0115f60a1458c4063851e015a02ccc9f151a2a9c00c818101a22b8202bc05700c60e743ca8d9500c6015c1a8834f00b2088c0188c9f13162e5a032c1ad2751018e02b806300b2120c018406380ae0fd402c8063193e00c401d8af109023184111853d164204443f482750b761e5403292eb1c02163403e8c5680cb19fc315803103c61a1446e88e1118e20ec40685ff06521eec0d2877f013217ac0818b710c79018e64f805718c201640188b9b04f611ec0318111275204d404a81390765018e02b8c9f173606ac3158c23018211b4320835d192d016602b80590062327c1a7941706a22d944e78b3880b3016402b8031193e2da44d7806518c1016602b8031193e2bc45b4875b0b2a26bc62b8149072d015e02b805900c6025c64f834f00d70194593405780b2015c1a7842280c7016464f800900ae002c0de405980ae065c64f80631846458464f8063184611fc004800b00b2088c0d3845f2066020c7e94059993e002400583970092255c46f88430c3a2bc41c0826116d208bc4c380d728460162031cc9f0092002400583970c3a2bc41c0860b173612040318fa7021201ac6254063993e18740048af10c162e6c4ab88df10860e045b4898718ba00e43398938809342c4a37804880af018c9bd891f069e015c076809708921f0400c8c9f161e2c9c0af8097193e048401d8b008243088495b812081db006402b806304460d3c18e841e811f262c20f407d895e0ccc9d440638032065a02bc019193e2bec02b8c9f00fa00645958187283e2a3202bc019193e015c0318023011d015e02b94a900ae089464f853d17aa023e00c81bd1655015e00c8c9f00ae327c00c8afb043e06441308381011e104c0f98cfb032e061c58080ed03161f2c48f81219632048458f418b99f6087c58f844b06362122047c019032e327c0c3818b08f60e042d9819f03f61d1c39e808f0fd1067e00c8191193e035c156884b12564dea0cbcc9f1655062e00c8c9f1656327c95b81bc830f0064587413b8c3a182a099cfbd25ba247a093d44125ae10dc043412186124b72084c22508be4f6c243849308e503f603881d881f3125c9bb801c818b4b5c062405380a61dba063c1af0211027e2d68947026216241258cd480fb057c04b401f812e007c30f80c701f2048c03e8661013e03f41078b8703562a546ff80c1058a30a42338029022a08f41ad409f803e031c07c861f0cfe01f4330868f11be24842f88123012e16cc0048685013e37fc20d87cb0e661dbc3f9835316b1027e64f8b8680fb027c00f80c701f2048c5c6807d16b6083c61b407d8356048c30f8663152a03041628c37185a01f401440f9812e0b74063c34f0be2027c07c820f012e00ec07e85b31736031c13d40f9813e007c4d78c9f16d1007e64f800902462c6c004809f003d031e23d83070fd1027e1528097993e018e004803102462c6c031801f001200c404b92811631025e004803102462c6c031801f001200c404b81231636018c04f81b1161e04cc58f40b980fe020423c82ae813f002401187eb01720c7a04bcc9f001252a40188b0080af2c945878afb04ba2caa00fc34f1655003610b821b0136016a004c00904b20032009c021033d003600480b5003e00640f180970052031c23680df00ae274c23a943d013e092c7e38013022a003409d81211881015e07c80c7012e00242d3801900ae027400381be82431a04331824709ce213c2c6884322f2059a006c6630c3a06040068c2c818f00643358019012e015c07c8b86817316dc05c409d80fe4ccc3b687230139025e00c866b003200242db8381016a059c04f863b030e038c0f084110e4e0b6c3b685391fea0cc49f7400980324ca400c866b018e025c0048c2e812f007c0638097003219ac0cb81210d02087c2238c1b08da049c3e08fbd1886247c49583711f3622641a28246824f031c00c866b18ad04860f1847b024250d4014846d0cc6049c006861d01f230ea093c49b1879048662b834f286a314a04bc0190cd60064063809700ae03e45c44097818e00641c08b93208243ec7d3818b012e049c09080b70822186402d8236832f009400c40c780324ca400c866b01f2031c313801f0cc6078c0cb81a1036e00a46148c3708d200320dbc6630d021a3c46f89211f7a312c13d8c2308d616f431989f307363cfa0d0c627012e065c00f801917362e1c7de8929160a226c3898058832f079400c40c788f6126c31380970362065c31381b1003e198c0f186810d1e237c42180c7005230dc236800c818f11ec00c801f0cc6124406b85ad018d065e5cd8b87069e50d45cb40978032007c2cb8057208243ec4b38fa703160e04093812126da06dc05b84110082029c0b3858d0d26237c4908fbd18960fa40cb80971d81065e5e581f1179d007e00c801f01d72ceca6340b98e9a02e200fc019032e16dc05a816701fe07943ff866b01ee03ac04f813b02de04bc125811516722d545b2846d003d065e00c866b160a2d8c5b08019160a07943ff9329295219ac2c78196833f102c0c28432832f189c59c8b690d021a2c46f892126f603e45ac418b8166)))) (q (q (ReplayFast.packedGroup 6 0x16ea0f811a80670154a1a8055006600b40ac80d1009a018c02e816d0d0601940d880a1027612e47d7884e80ab06f4019c05700b9004e1fa804d00ae01740f181b707ea01341b983e300260da40cd81a7044a015409d847b1b2a02043d080331aee016c18c813880b7046c12e80d08027078c0d381b708f60fd4026837307c6016c00980a080b7078c0db92b703c606dc0d383f5009a015409d816d0b5a01a448f805b0172046a034c1591f36529a02dd341008300fc09c4013996a502c9a689ff086210fc009403386e64b94392827f05760bf2009c373054632d419a940b02fe0d6401993ec801b01e400680eb00264ca4017401380d201042d6807b02ca07e40098162808316b4053845900d2003403c805b01fe037c0b28167026204ac07b8041030a359410983a50372405c9078135020606d46bd861309b23fc46f384f102ad029e02d82a6812f0fb40c0406981fe02d4059809b01be01e459d800d013e00bc073845900b6029c6b283a5202e16b407780e3050217046ce8103040e2bd4850919f026a0b3c65384ed09f201a47a3400d80b6037c006805b01be071424b80a7062d01e6212805b993e05bc075805b005e0ffc1f1812f0816040c03c80a102b206040b6846903661a0c3cb8293111221541248115049501e604b80792679025e04b80f700f205bc2d680eb00b600bc20583ff241e03fc06f812b02c606144f281ed2142160c32a950704120e8a04bd2ff00f305bc075805b005e037c07782050501016e02d81c5040a06ec02092fe80b701e406f8633042a025c268805a812f18cc980407981be02d404d80a7016603bc8a7821106ea17149ba81730c2210bc1be84cf012e01e41d3876c812f05742e280a701364dd40b9842f012e0cea006c633001903fe07f85a302ce037c08880ee80d333f417082c705a60b7c7648e9b1d0e488c6dc4009801201a20e4c00903cd06fe0048b3e837b0024a2c41b780122cc20d6c00920ad069e00483c08343002446c419f80122b9a0cbc00915ad06460048be4831700245c241898012309a0c3c009183106060048c4882db002462f415f80122e820acc009173105260048aaa827b0024594413b8012318a09cc00918b504d60048c548267002456e412780122cd2091c009159104860048c02823700245fb410980122c2a083c009175d040e0048bcc81db00245ed40d180122d9a067c00916d903060048b44815f00245eb40ab80122aea054c0091525028e0048af681430024610409980121a7463140179f3a354400b407fa962369a023c0471c2501ee22c840b289202a4359872106ee01e2017c00916ce026403f8bf718422e640348c630f82087c62f8c35005e3124a2c807a805f00246108b67013201fc5fb8309173211b40348c63043e30d41c18c5b0b4600ba03fc009173201a46318c3518be01fc6248e071f96221203fc009186a01a463187851f7a2494406847b0fd21e6c3d0879500fe16b408d876d08f21c6403187b881333fdc0048c21025e0024a558c4900d2318c3e08c3516ce111c10f8bf7061204ca04bc0b302ba50ba03dc79703660c3a024c04102cd00c6018841f277e01249de402d8062107c7c6802d00f6025c1028211041619dc86785bd04724e5469d88f7085e1bc485b84bb26ea0a2430a409780f600c420f8193219e4e543198d3b03d251f410a91a901e2125a03dcf8d0062107c31a81930b7a02ac868402d8062107c01680970cee16f4319807a812f00c420f82230c6a02bc24a80a3219e4e5469d80cf204d00b6018841f032600b204ac47f20660d5c189815880f723dc03d84a6811f00245fb94871869020e02e807d8012446a035c00917ee44345774063801230d41f98bcc80bb002457740319ae60ba40189371009900c69b8800900ba00c40318c49200e2fdc03591b918b501ae00487851a16247c4418e071c65018e0048aef0062018c5fb910d00cb11fc1518405040651541ab87a10622028414b4063806217c423e405d80123e3463140598012312447d8b9880af00241da404d801230d2024c42d123100c61749371001230845779007263d00ae0938409269100a621685588047117c1118dd7061611dc7a68fd30562095c03c8336803308a409e400b8772107a004c1230012327c005805d0032008c58d40198012002c02c805c8017015c01480190016002464f8b87163630dc330802b1866502c1b58c28805700c40d5861f24ca0b12014cc9f00161fac0d884f480330024014800b0012327c56d8b871636018c0188f9b11ba2a8c61785af051a122461b400b80ca006480c811506164c4c01284230cfe002c0048c9f15b601245c38c37037e18744ab92c313e6237c20d89210f961f24399877f01c601ac5ac804d23323f340158c31065a26aa035c45f06863f02032c0090052006421180250032002464f8adb009204ec5c340638012327c56d8dd9170d01668b0801880af00fc04b4023a49200c200fc10302d9002602b859700120fd40f180570702327c3f581b12931002601180970012327c035801f004500fe08880648047015c64f805900460e5c01f8019160206040d88b1e807f015c119803e80b300fc02b8c9f00b23e4423186790446327c00c8b0f16020d8458c808f193e06040c48b1e80b32a340838018807f327c0318023072e187401f805700b2) (q (ReplayFast.packedGroup 6 0x5d40ac80a108da045c01e802503021f043e183710172011c1f18059072e16f42f485e7216e43bc0d280db0481011e09f807f006a01340308003010606b401c8175005a00f40c08371004a1f040508159022e11b40df8027042e0694120803301b500f6050813f00fe00b406881591f42101407182ef043a0e5c0568d81003a213c42180c102721d3c0798de0807300d40d6813f00fe0134041800300c204fc03f802d02b203440508117039a04ec01284610e9a3e842028033202238d201ac13f00fe00b40018061006a01e409f802508fe1f0c019807f0b7a40cc3ca815901a2013405c805b030203b47e9837108d622141dd403580ca01ac09f830b02e201fc01680390205000e31d8c9f0c7200f4030813f006a01fc0018033008e10143198079872e0164026404784be36dc0238153028e3acc71a890b1d5e0484a31403d806a04fc01e8633072d00f609f806100fe0134041806500b100d631c803d000604fc035807f006a01343c280d3027500d66e280350205013e0d8813a807b18e401e813f01224064035403d827e174c0018639012201ac03f803d009e0adc09f807f01220b9c50d404f827e00cc03f830b010e04742bf931308fe43047e980e312b640cc482804e807b04fc18580a9007a021c08e90e500f1021e23087cf281101e631985d30bae172403c8cd5023100f6043811d21ca1dc2001c63900060844030813f012201ac3198397007a118423f80be807b04fc0358091006601fc026810300b204ec3c2811308ee3af475b80bf014e4392001c13f0c7218cc0198211041a39641038e7102d218e409f807f03c60e5c01e80030bf2022c66a83dd1d323aec1db83492066061a01ec2bd07be3ac405a8eb705ee1c2c742803d1d7a1ddc1c581b10f4d02d608f81231d5e3acc2eb8ebd007a3a142d09016811718e409f821100663ac2030c48d1fee0184335813f00ae013480380270066028c0688325043e19ac2f88fa721f6461c0128181034a1f043e1878506e211a43cb83bd0006221435b90b928d901867fb813f00c1013e0278db680b7016c0684039827e01fc02680d1006604ec3348fbd0f0a02d4492892921e604e4406880f02ea00e43a78ac30226035c3df83390c32481c18a404f810a011c758804f02423aba000d2a70002022a0a2c6ff0daa22c44798130821300d404481088137044c3de4097812e040a02ac055256e01541ff809b0806082c07180ef028600bc23b82828287050c85f4055993e015402e800d00aa017416481338266046c09ac35f0141015609a81330cd60d9402a943b032104d602b84108267327c081413189ae1c72045c4d7098100d60458034825f164401a412b8c5a00d2093c6210069048e27180348243137c01a411f89ba00d2089c71b0069005e0ce8016813b169404e406d8e1201b2035c13f00d501a60c18068805b04fc016409981322bc201cc381007103b633481f481d711240e0401980320942036c06d169e0a8203dc07b16050366006811a8113022401a40c7813622aa062c00900fd02ae312842a8127327c02b804c811b023401a40798a6601e401a407f80ae0172030cc9f010500d664f8035026a01840768ae8806b327c09a84010069018664f813f022500d60558c9f026a1e5c0918b23173a189401a8b9300c204fc08f4061993e03aa01acc9f006a03140638c570cd206bc710817702f604842a3844f149e08fc3418d6f00fe213c4288ae9108620ec44388cb199208bc0fe860117e203640309329028a306c40b845d0125048e0908547006a031464f80c718ae04d4091807f21a62ba2091cc9f118a04d2090cc9f18a2327c9aa8134818f00d40628c9f0242314433381350fda411c61781230c3218e43178b2318a6031c0d880aa8247327c67781348243327c2cf81348227047c09a4035822600d408fca2107f100d601a8113993e04d2083c2f9081e36da07fc3fd058503de31e88ed1d6903b69b38c5281d752a4574407f98a201fc5c940e787d630a2067c683035618941fa830c818b16d406740ab993e310a054c165067e0172051cc9f0141017664f805c80fb04ec068813904ba046a03bc44d023500ae87d80772081009e026844701a100960738c9f004e4a04012807c804f00ac09d802b004e049c0519439081a1fcc076800d02420d7c06281888057009c00480a901d61fe4015800901520024091947701560d7c644819681d7002401380a90fd60024019819f208e04cc1b88009023e0e5c3cb93190b2e0522013c0e7193e009c2cb815881cf327c09d4027993e009c0048098804f039c0c08027027503260f1822b02fa0542013c1a903c64a0402e8991047e015c06481db27ba1f843f38e390c1a10b49cf802681cf1fcc3f5813a81cb090408a93151d4d037e23f83028183015c4c3804c817319dc02e80d1027619cc09c80b5889e015c57c9427009902be07681070182097405740a788b2118408e405586c20152040cc9f010102460d6805c81030204a54805c81030204a54805d208212040488ff7197601f2040c0d100ae01344b3813d0226505c0d0407b87ca2c6a03cc0790946267c4034079894601e427884d91bf901e66fa84e51ea900de01b863f01c901a60bc867103d6063c1c24019844a006202ac363020d014e2d980528027004c0e44033802604f402a8fa70065) (ReplayFast.packedGroup 6 0x1c05e809d0105002e4ad934f214d001e0038019000a0004176800300ae104c0e4801b001e0294037895b11da18f475084b10145001e000800300ae4adc2094001802a002c0038019000a002c05280b1000204fc01386770446000c00a81c900660e5c0d58e7101fa42b401085c1214e42fc22f91590219002e09f8003039200cc07b8005027e009c33b8003039604fc01980270446002c759812f131604e2005c13f0066006415e8005004e000c0054001827e00cc00c82bd000a009c00181c9000204ac75a863d003e3acc005c5f10cee088c005927f0a8a15f47588ebb1c6a1c1403384c5116621bc6c48e9900e628c4195401f804e088c00a812f1316057a000c019057a001409f8003039200cc3938eb7003e0e5c3128eb50a2e148c7588eaf0dfe051436a81311fb6000200fc0190e4e1694013813f00ae00cc318890d0f561ae4306852f07b242da00cc015027e00cc00181c9004e19dc00280570832007c0ac813f282a00640118396803304fc2f885bd0c6223dc05d9345032a01d40388e351d323ac47388117035201b2002c13f0006015c01980050832007c2d28038800b04fc0018057039200cc00280891b6e104c95b863d006d0016002813f0006015c2d287272a320064210876c80330c1417f8413078e0a8c15483c9003100160148005075d00a600181c90112169419f40058006015c09f80331b6e104c00293a70105001609f8003067e015c0198db708260ec46d18027086a0d2c15480051b6a0d1c01d40278006015c01380090825009e00181c9009204fc0198e59004e012c0228e131b6e02240a785a51d65009e09f80330006015c0e480491cb2068c0888061027e00cca269453027100560018057039204fc01980290826020487d89bf002a01840648092802b009c0148003010243ec6ca802b03ba05ac82084810296117c00a4027800600a4040813f0066015c20990fb137e0724476863d011231bc6f540158006015c01480250f86020435b90b9280e104c33b82251fee009c00a87270b4a19dc8c385830caa0b942f6852305a1009e2c080e0804703f40d58e70800b08fc2d680272722077c64f92810eca00140048023005900162d69391193e00cc2d2805d007a072403f84130112007c6db8005226a4e3472c90bf009100f69c885ad00bd009e2d485ad00ba009c0238c9f007a020a023c5ad193e018402e8027008e0024012404780ae01340e68049027900f611985a50cee117c2d6805d0b1a327c0e480892132028c06b811702aa20bc03f8d3901ba002c95b857d008e07ba01dc18b0052061a01ac213242203ba018c1a902b100a664f8ff70012028c028805d06c20c9c08d40178166015200ac0150076005a00fc05d018604246db4017864601ec00a867b002e3e2446b885301e20a7a00bc015216a007c21680152352005c8024015802a00d48038671006201a486f8f8901ea03a405b8028806b005402c81d700b900566b98014805f112409d4015864600f40328323002a00d455980d706460b5416f804f020200ba027c2df05aa0bcc20781c728623a1201ac015010a019407d812d009d0056032805301f6013c07a83230ce20bcc00a840f006a36da029c32300ba014c031845f020a00d408340638646018a032c32300ca01ac7c7806280d70c8c03d8065839e341c0274015802a057485a824f029a3e22031cff7174d005e2e7801680a7014c03887ad279e437a029c24f0ab201bc21693d8809f0c8c7fb8132809302440304037811204ac6df402f883251fa004c00900d600da004c04f006e018400492b7005d0026004813b009a3ef4492887f0f0a113c23d85ad00ca018c14180e301de012408d808f071e109c09b80d50271012618593130091013e02780370532027a027c037009e003403c404f80c200dc050813907fe002409d847b001a1fa42d6811b061204d409b810304ce031c0599399295a0bec06590a3040100de0278ff700a6013c0308013027a05640268037281605b201bc62503564a1c01b40538026013c03f8ff728164ca4029813d018a004c0308159034205b408d807d0356189411885b31f360d4c69c8839022a218c0fe4053a65203140858a1b1d821e6c1e583fd00a6037c75680af057e0b2ca488e96809f004c043804e811b002402e4087810e0184053866902b24adc04640a7a9560724030805d014e024c87d81d3108a06941cb883b0155029e9f281c9012305f4049408d827a0284026849902d9021e043807f018a022e020811b02760974030408780fe021c0c68158810f04f4050846d00c2031409d807f01fe040c95b816d0356322c312884f10a2210c41d8ac303fa035c04290af011901ee01e805c80f3168c0638079004204940b04079830a01e40dc815b01de059a03cc3ff06e6084c06680b3085a0aca035c00300b9018664f80d080bf009c02e402d82b2046c09d805d00fe00b409e804d00661e1402f876d0b4a04ac81985a10f2a04e4332814080bf017403f804d0f0a01ac01987190e4e1c94044812b0f7e244448b8921107a51cc0fe81390356213402f8396808f011c09e405ba952017202cc0570059011e0c083e7009900f67fb88c5035900e675981531b6d00d603d803517860f9c5de403587ca039a013cc9f0007000c030813f00fe00d40168027010601340d681bf0072))) (q (ReplayFast.packedGroup 4 0x83c0038025009a002c33280408017001c000805d041e06041b8808d005e002409e8005000605642358221002619dc01287c111aa4c7448f81751106223c13683bd02361e54184903301410026000805d0b5a001c01287c100060024030820f27364e546b98d0702b2060403b8139047203a407a81bd009a046c110846b0cca1cdc9a0842f0f0a0dc4075891f125622640478883061252b470380a1025203e40b640098002017401f8c9f0012001c0128669000201740018159030204e40de804d08d60dc498e8fbd02ea247c4418e0702da18cc00581a5077a1e5481980a105560362005c00100ba085c00b82148013000402e800d000201748718139000e06040018159004a16b408d9341123e24947cd880d001205b43cb8897022a52b41258103012e049c04d400980020174871811b000e06641ba85bd0c66127499c8103026a11fc569828321820ae400e810f0129001e005800100ba327c004800f000e064c11c90bf026610bc07481c3080a00d2007cc9f001235cc026813d08f6003c95b816c801f000c0ac8001011a02641ae80ce801719ac000805d1a0e0022003c00100ba002407182390326050c2189312800b000c01881808007016c000cc9f000a009c00380010022010c19540018006015c09f80270032000420980050016) (q (ReplayFast.packedGroup 1 0x664f800b00020174046808b001204f40058061000e00940018159282e0134002818108d6000402e85ad2652028413b884f01c9002e6b9800100ba) (ReplayFast.packedGroup 0 0xa000c3528000800b1fc400040038b52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37060 : (runProg 6 (evenMask 217) (s37060,get4 s37060 0) p37060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h32 h60 h64 h80 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s37060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z593,Z4336,Z593,Z593⟩,⟨Z1444,Z5476,Z1444,Z1444⟩,⟨Z2214,Z6856,Z2214,Z2214⟩⟩,⟨⟨(R u65 Z130 65),Z3569,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,Z4675,Z926,Z926⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6014 u119 119),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2386 45),(R Z7376 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨Z1039,(R Z4926 u32 32),Z1039,Z1039⟩,⟨Z1839,(R (R Z6314 u16 16) u80 80),Z1839,Z1839⟩,⟨(R u49 Z2579 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z483 u42 42),Z4115,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1307,(R Z5224 u32 32),Z1307,Z1307⟩,⟨(R u103 Z2016 103),(R Z6614 u119 119),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z2947 60),(R Z7826 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4388,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),(R Z5537 u32 32),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2250 60),(R (R (R Z6942 u16 16) u80 80) u119 119),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z175,Z3633,Z175,Z175⟩,⟨Z962,Z4766,Z962,Z962⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7416 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z328,Z3874,Z328,Z328⟩,⟨(R u24 Z1111 24),Z4992,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1858,Z6362,Z1858,Z1858⟩,⟨(R u120 Z2661 120),(R Z7500 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u106 Z505 106),Z4155,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1352,Z5280,Z1352,Z1352⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6732,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z745 u16 16),(R Z4470 u32 32),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5641,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2298 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z191,Z3690,Z191,Z191⟩,⟨Z991,(R Z4802 u32 32),Z991,Z991⟩,⟨(R Z1788 u39 39),Z6146,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2513 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z354,Z4002,Z354,Z354⟩,⟨Z1148,Z5073,Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z6426,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R Z7617 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z545,Z4218,Z545,Z545⟩,⟨Z1385,Z5347,Z1385,Z1385⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4534 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5741 u32 32),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z265,Z3760,Z265,Z265⟩,⟨(R u24 Z1007 24),(R Z4838 u32 32),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1823,(R Z6230 u64 64),Z1823,Z1823⟩,⟨(R u49 Z2532 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4064,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u24 Z1204 24),(R Z5138 u32 32),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1961,(R Z6554 u119 119),Z1961,Z1961⟩,⟨(R u120 Z2877 120),Z7749,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z564,Z4280,Z564,Z564⟩,⟨Z1412,Z5422,Z1412,Z1412⟩,⟨(R u106 Z2181 106),Z6812,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3327,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z601,Z4352,Z601,Z601⟩,⟨Z1451,Z5511,Z1451,Z1451⟩,⟨Z2225,(R (R Z6886 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨Z159,Z3578,Z159,Z159⟩,⟨Z931,Z4735,Z931,Z931⟩,⟨(R (R Z1656 u80 80) u88 88),Z6030,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2446,(R (R Z7402 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z294,Z3825,Z294,Z294⟩,⟨(R u29 Z1044 29),Z4946,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,(R (R Z6323 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u49 Z2591 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z491,Z4130,Z491,Z491⟩,⟨Z1323,Z5237,Z1323,Z1323⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),Z6630,(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,(R u106 Z2982 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4404,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1478 29),(R Z5587 u32 32),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2260,Z6951,Z2260,Z2260⟩⟩,⟨⟨Z179,Z3641,Z179,Z179⟩,⟨Z970,Z4775,Z970,Z970⟩,⟨(R Z1736 u42 42),Z6094,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2491 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z332,Z3878,Z332,Z332⟩,⟨Z1128,(R Z5007 u32 32),Z1128,Z1128⟩,⟨Z1862,Z6379,Z1862,Z1862⟩,⟨(R Z2678 u124 124),Z7532,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z518,Z4172,Z518,Z518⟩,⟨Z1356,Z5317,Z1356,Z1356⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6742,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z750,Z4495,Z750,Z750⟩,⟨(R u29 Z1507 29),(R Z5658 u32 32),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3718,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z995 24),Z4808,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1797 103),(R Z6166 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2517 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z360,Z4015,Z360,Z360⟩,⟨(R u24 Z1155 24),(R Z5091 u32 32),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1936,Z6494,Z1936,Z1936⟩,⟨(R u120 Z2773 120),Z7705,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z550,Z4231,Z550,Z550⟩,⟨Z1394,(R Z5364 u32 32),Z1394,Z1394⟩,⟨(R u106 Z2165 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z894,(R Z4547 u32 32),Z894,Z894⟩,⟨(R u29 Z1564 29),Z5954,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z275,Z3764,Z275,Z275⟩,⟨Z1018,(R Z4849 u32 32),Z1018,Z1018⟩,⟨Z1827,Z6254,Z1827,Z1827⟩,⟨(R u113 Z2552 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4075,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z5146 u32 32),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z1966,Z6570,Z1966,Z1966⟩,⟨(R u120 (R Z2887 u119 119) 120),Z7770,(R u120 (R Z2887 u119 119) 120),(R u120 (R Z2887 u119 119) 120)⟩⟩,⟨⟨Z569,Z4313,Z569,Z569⟩,⟨(R u60 Z1417 60),Z5433,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2185 106),Z6831,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z611,(R Z4377 u32 32),Z611,Z611⟩,⟨(R Z1461 u124 124),Z5519,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2237 u111 111),(R (R Z6933 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z163,Z3591,Z163,Z163⟩,⟨Z936,Z4745,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6043 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7406 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z298,Z3859,Z298,Z298⟩,⟨(R u93 Z1082 93),Z4956,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,(R (R (R Z6334 u16 16) u80 80) u119 119),Z1850,Z1850⟩,⟨(R u113 Z2615 113),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z497,Z4138,Z497,Z497⟩,⟨Z1330,Z5249,Z1330,Z1330⟩,⟨Z2043,Z6654,Z2043,Z2043⟩,(R u106 Z2992 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z696,(R Z4428 u32 32),Z696,Z696⟩,⟨(R u93 Z1486 93),(R Z5599 u32 32),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2270 106),(R (R Z7068 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z183,Z3649,Z183,Z183⟩,⟨Z980,Z4785,Z980,Z980⟩,⟨(R u106 Z1752 106),(R (R Z6110 u16 16) u80 80),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2497 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3954,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1140,Z5016,Z1140,Z1140⟩,⟨Z1866,Z6394,Z1866,Z1866⟩,⟨(R (R Z2731 u119 119) u125 125),Z7578,(R (R Z2731 u119 119) u125 125),(R (R Z2731 u119 119) u125 125)⟩⟩,⟨⟨Z524,Z4195,Z524,Z524⟩,⟨Z1360,Z5328,Z1360,Z1360⟩,⟨(R u120 Z2070 120),Z6751,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4514 u32 32),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1527 93),(R Z5708 u32 32),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),(R Z7167 u119 119),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z999,Z4816,Z999,Z999⟩,⟨(R u103 Z1809 103),Z6182,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2523 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u24 Z369 24),Z4043,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1186,Z5097,Z1186,Z1186⟩,⟨Z1946,(R Z6518 u119 119),Z1946,Z1946⟩,⟨Z2777,Z7733,Z2777,Z2777⟩⟩,⟨⟨Z556,Z4247,Z556,Z556⟩,⟨Z1402,Z5373,Z1402,Z1402⟩,⟨(R u106 Z2173 106),Z6800,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z906,Z4571,Z906,Z906⟩,⟨(R u93 Z1581 93),Z5978,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z282,Z3794,Z282,Z282⟩,⟨Z1025,(R Z4857 u32 32),Z1025,Z1025⟩,⟨Z1831,(R Z6278 u119 119),Z1831,Z1831⟩,⟨(R u113 Z2556 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4083,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),Z5160,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z6582,Z1971,Z1971⟩,⟨(R u120 (R (R Z2891 u88 88) u119 119) 120),Z7797,(R u120 (R (R Z2891 u88 88) u119 119) 120),(R u120 (R (R Z2891 u88 88) u119 119) 120)⟩⟩,⟨⟨Z579,Z4318,Z579,Z579⟩,⟨Z1427,(R Z5454 u32 32),Z1427,Z1427⟩,⟨Z2189,Z6840,Z2189,Z2189⟩,(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z615,Z4384,Z615,Z615⟩,⟨(R Z1465 u124 124),Z5527,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2242,(R (R Z6938 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z167,Z3596,Z167,Z167⟩,⟨Z957,Z4754,Z957,Z957⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6062,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2473,(R (R Z7412 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z321,Z3864,Z321,Z321⟩,⟨(R u24 Z1096 24),(R Z4968 u32 32),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1854,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1854,Z1854⟩,⟨Z2628,Z7490,Z2628,Z2628⟩⟩,⟨⟨(R u106 Z501 106),(R Z4147 u32 32),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1344,(R Z5263 u32 32),Z1344,Z1344⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6690 u119 119),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z720 u80 80),Z4451,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),Z5608,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u106 Z2281 106),(R (R Z7073 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z187,Z3671,Z187,Z187⟩,⟨Z986,Z4793,Z986,Z986⟩,⟨(R u106 Z1758 106),Z6130,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2509 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3986,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1144 u88 88),(R Z5062 u32 32),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1870,Z6414,Z1870,Z1870⟩,⟨(R Z2757 u56 56),Z7605,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z541,(R Z4211 u32 32),Z541,Z541⟩,⟨Z1381,Z5334,Z1381,Z1381⟩,⟨(R u120 Z2076 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4519 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5719 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z256,Z3741,Z256,Z256⟩,⟨Z1003,Z4824,Z1003,Z1003⟩,⟨Z1819,Z6202,Z1819,Z1819⟩,⟨(R u49 Z2528 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z383,Z4055,Z383,Z383⟩,⟨(R (R Z1197 u88 88) u119 119),(R Z5116 u32 32),(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨Z1950,Z6542,Z1950,Z1950⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),Z7741,(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z560,Z4262,Z560,Z560⟩,⟨Z1408,Z5388,Z1408,Z1408⟩,⟨(R u106 Z2177 106),Z6808,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3207 u125 125)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z921,Z4602,Z921,Z921⟩,⟨(R u93 Z1591 93),Z5998,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2363 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z286,Z3811,Z286,Z286⟩,⟨Z1035,Z4905,Z1035,Z1035⟩,⟨Z1835,(R (R Z6306 u16 16) u80 80),Z1835,Z1835⟩,⟨Z2575,(R (R Z7472 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z465,Z4099,Z465,Z465⟩,⟨(R u93 Z1292 93),Z5199,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R Z6599 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2933 113),(R Z7802 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4327 u32 32),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1434 u32 32),(R Z5462 u32 32),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨Z2209,Z6848,Z2209,Z2209⟩,(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z594,Z4346,Z594,Z594⟩,⟨Z1445,Z5501,Z1445,Z1445⟩,⟨Z2217,Z6857,Z2217,Z2217⟩⟩,⟨⟨Z139,Z3572,Z139,Z139⟩,⟨Z927,Z4687,Z927,Z927⟩,⟨Z1645,Z6018,Z1645,Z1645⟩,⟨(R u45 Z2395 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z291,Z3821,Z291,Z291⟩,⟨(R Z1040 u88 88),(R Z4941 u32 32),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1840,(R (R Z6315 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u49 Z2586 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,⟨Z1316,Z5225,Z1316,Z1316⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),Z6618,(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,⟨(R u60 Z2957 60),(R (R Z7829 u64 64) u119 119),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4398,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1475 29),(R Z5540 u32 32),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2251,(R (R Z6943 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z176,Z3635,Z176,Z176⟩,⟨Z967,Z4769,Z967,Z967⟩,⟨(R Z1733 u42 42),Z6082,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7417 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z329,Z3875,Z329,Z329⟩,⟨Z1114,(R Z5002 u32 32),Z1114,Z1114⟩,⟨Z1859,Z6366,Z1859,Z1859⟩,⟨(R u120 Z2666 120),Z7516,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z506,Z4166,Z506,Z506⟩,⟨Z1353,Z5283,Z1353,Z1353⟩,⟨(R u103 Z2060 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),(R Z4471 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,(R Z5653 u32 32),Z1500,Z1500⟩,⟨(R u45 Z2299 45),(R (R (R Z7078 u16 16) u80 80) u119 119),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z192,Z3691,Z192,Z192⟩,⟨Z992,Z4803,Z992,Z992⟩,⟨Z1789,Z6150,Z1789,Z1789⟩,⟨(R u113 Z2514 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4006 u32 32),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1149 24),(R Z5077 u32 32),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6430,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2769,(R Z7631 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z546,Z4219,Z546,Z546⟩,⟨Z1388,(R Z5352 u32 32),Z1388,Z1388⟩,⟨(R u109 Z2121 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4535 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),(R Z5745 u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z7198 u16 16) u80 80) u119 119),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z267,Z3761,Z267,Z267⟩,⟨(R u24 Z1008 24),Z4839,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1824,(R (R Z6234 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2549 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4070,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u24 Z1207 24),(R Z5139 u32 32),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1962,Z6558,Z1962,Z1962⟩,⟨(R u120 Z2878 120),(R Z7750 u119 119),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z565,Z4290,Z565,Z565⟩,⟨Z1413,Z5425,Z1413,Z1413⟩,⟨(R u106 Z2182 106),Z6815,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3328,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z605,Z4362,Z605,Z605⟩,⟨Z1453,Z5512,Z1453,Z1453⟩,⟨Z2229,(R (R Z6902 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨Z160,Z3579,Z160,Z160⟩,⟨Z932,Z4738,Z932,Z932⟩,⟨(R (R Z1657 u80 80) u88 88),Z6034,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2456 u64 64),(R (R Z7403 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z295,Z3830,Z295,Z295⟩,⟨(R u93 Z1070 93),Z4947,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R (R Z6326 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4132,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1327,Z5238,Z1327,Z1327⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),(R Z6638 u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,(R u106 Z2989 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z671,Z4414,Z671,Z671⟩,⟨(R u29 Z1483 29),Z5589,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2261 60),Z6956,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z180,Z3642,Z180,Z180⟩,⟨Z971,Z4779,Z971,Z971⟩,⟨(R Z1737 u42 42),(R Z6098 u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2493 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3879,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1131,(R Z5010 u32 32),Z1131,Z1131⟩,⟨Z1863,Z6382,Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z7546,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z519,Z4182,Z519,Z519⟩,⟨Z1357,Z5318,Z1357,Z1357⟩,⟨(R u103 Z2065 103),Z6746,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z767,Z4496,Z767,Z767⟩,⟨(R u29 Z1508 29),(R Z5661 u32 32),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2307 45),Z7101,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z996 24),Z4813,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 Z1798 103),Z6170,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2518 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4016,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1158 24),Z5092,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,Z6498,Z1937,Z1937⟩,⟨(R u120 Z2774 120),Z7706,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z551,Z4234,Z551,Z551⟩,⟨Z1395,(R Z5367 u32 32),Z1395,Z1395⟩,⟨(R u106 Z2166 106),Z6793,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z900,(R Z4548 u32 32),Z900,Z900⟩,⟨(R u29 Z1565 29),Z5958,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7212,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z276,Z3765,Z276,Z276⟩,⟨Z1019,(R Z4850 u32 32),Z1019,Z1019⟩,⟨Z1828,Z6258,Z1828,Z1828⟩,⟨(R u113 Z2553 113),(R (R (R Z7464 u16 16) u80 80) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4078 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u24 Z1226 24) u32 32) u56 56),Z5148,(R (R (R u24 Z1226 24) u32 32) u56 56),(R (R (R u24 Z1226 24) u32 32) u56 56)⟩,⟨Z1968,Z6574,Z1968,Z1968⟩,⟨(R u120 (R (R Z2888 u88 88) u119 119) 120),(R Z7775 u64 64),(R u120 (R (R Z2888 u88 88) u119 119) 120),(R u120 (R (R Z2888 u88 88) u119 119) 120)⟩⟩,⟨⟨Z573,Z4314,Z573,Z573⟩,⟨Z1421,Z5434,Z1421,Z1421⟩,⟨(R u106 Z2186 106),Z6832,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z612 u80 80),(R Z4378 u32 32),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1462 u124 124),(R Z5521 u32 32),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2238 u111 111),(R (R Z6935 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z164,Z3593,Z164,Z164⟩,⟨Z941,Z4746,Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6046,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7408 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z299,Z3860,Z299,Z299⟩,⟨(R u93 Z1083 93),Z4957,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,(R (R Z6338 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4139,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1335,(R Z5258 u32 32),Z1335,Z1335⟩,⟨Z2045,(R Z6658 u119 119),Z2045,Z2045⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z714,Z4430,Z714,Z714⟩,⟨(R u93 Z1487 93),(R Z5602 u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2272 106),(R (R Z7069 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z184,Z3651,Z184,Z184⟩,⟨Z983,(R Z4788 u32 32),Z983,Z983⟩,⟨(R u106 Z1753 106),Z6114,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2505 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3974,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1141,Z5019,Z1141,Z1141⟩,⟨Z1867,(R Z6398 u64 64),Z1867,Z1867⟩,⟨Z2734,Z7580,Z2734,Z2734⟩⟩,⟨⟨Z531,Z4196,Z531,Z531⟩,⟨Z1368,(R Z5329 u32 32),Z1368,Z1368⟩,⟨(R u120 Z2072 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4515 u32 32),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1528 93),(R Z5711 u32 32),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2317 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1000 24),Z4817,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1811,Z6190,Z1811,Z1811⟩,⟨(R u49 Z2524 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u24 Z372 24),Z4050,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1191,Z5102,Z1191,Z1191⟩,⟨Z1947,(R Z6530 u64 64),Z1947,Z1947⟩,⟨Z2778,Z7734,Z2778,Z2778⟩⟩,⟨⟨Z557,Z4248,Z557,Z557⟩,⟨Z1404,Z5376,Z1404,Z1404⟩,⟨(R u106 Z2174 106),Z6803,(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z907,Z4572,Z907,Z907⟩,⟨(R u93 Z1582 93),Z5986,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7298 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z283,Z3799,Z283,Z283⟩,⟨Z1029,Z4859,Z1029,Z1029⟩,⟨Z1832,(R Z6291 u64 64),Z1832,Z1832⟩,⟨(R u113 Z2557 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,⟨(R u93 Z1281 93),Z5163,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,(R Z6586 u119 119),Z1972,Z1972⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7798,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z580,Z4319,Z580,Z580⟩,⟨(R u60 Z1428 60),(R Z5455 u32 32),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2197,Z6841,Z2197,Z2197⟩,(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z616 u80 80),Z4385,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5532 u32 32),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,(R (R Z6939 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z958,Z4755,Z958,Z958⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6066,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2475,(R (R Z7413 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R Z323 u39 39),Z3866,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1099 24),(R Z4980 u32 32),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1855,Z6350,Z1855,Z1855⟩,⟨(R u60 Z2648 60),Z7494,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z502,Z4150,Z502,Z502⟩,⟨Z1347,(R Z5266 u32 32),Z1347,Z1347⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6694 u119 119),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z721 u80 80),Z4452,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),Z5611,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2283 106),(R (R Z7074 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z188,Z3672,Z188,Z188⟩,⟨Z988,Z4794,Z988,Z988⟩,⟨Z1761,Z6134,Z1761,Z1761⟩,⟨(R u113 Z2510 113),(R (R (R Z7440 u16 16) u80 80) u119 119),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3991,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1145 u88 88),Z5063,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1871,Z6418,Z1871,Z1871⟩,⟨(R u120 Z2762 120),(R Z7608 u119 119),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z542,(R Z4212 u32 32),Z542,Z542⟩,⟨Z1382,Z5335,Z1382,Z1382⟩,⟨Z2083,(R (R Z6784 u16 16) u80 80),Z2083,Z2083⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4520 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5720 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7192 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨Z1004,(R Z4827 u32 32),Z1004,Z1004⟩,⟨Z1820,Z6206,Z1820,Z1820⟩,⟨(R u49 Z2529 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z386,Z4058,Z386,Z386⟩,⟨(R (R Z1198 u88 88) u119 119),Z5125,(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨Z1951,Z6543,Z1951,Z1951⟩,⟨(R (R Z2810 u39 39) u56 56),Z7742,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z561,(R Z4270 u32 32),Z561,Z561⟩,⟨Z1409,Z5410,Z1409,Z1409⟩,⟨(R u106 Z2178 106),Z6809,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z922,Z4603,Z922,Z922⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6003,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2364 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z287,Z3813,Z287,Z287⟩,⟨(R Z1036 u88 88),(R Z4910 u32 32),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1836,(R (R Z6307 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u49 Z2576 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z470,Z4103,Z470,Z470⟩,⟨(R u93 Z1293 93),(R Z5211 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2004 103),Z6602,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2934 113),Z7806,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4332,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1440,Z5467,Z1440,Z1440⟩,⟨Z2210,Z6849,Z2210,Z2210⟩,(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3323,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z599,Z4350,Z599,Z599⟩,⟨Z1447,Z5509,Z1447,Z1447⟩,⟨Z2223,Z6863,Z2223,Z2223⟩⟩,⟨⟨Z141,Z3574,Z141,Z141⟩,⟨Z929,Z4703,Z929,Z929⟩,⟨(R (R Z1653 u80 80) u88 88),Z6022,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2435,(R (R Z7400 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨(R Z1041 u88 88),Z4942,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1844,(R (R Z6318 u16 16) u80 80),Z1844,Z1844⟩,⟨(R u49 Z2587 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z488,Z4123,Z488,Z488⟩,⟨Z1321,Z5230,Z1321,Z1321⟩,⟨(R (R u103 Z2025 103) u111 111),Z6622,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u60 Z2959 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4402,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),Z5557,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2252 60),(R (R Z6944 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z177,Z3637,Z177,Z177⟩,⟨Z968,Z4771,Z968,Z968⟩,⟨(R Z1734 u42 42),(R Z6086 u119 119),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7418 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u103 Z330 103),Z3876,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1120,(R Z5003 u32 32),Z1120,Z1120⟩,⟨Z1860,Z6374,Z1860,Z1860⟩,⟨(R u120 Z2667 120),Z7522,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,⟨Z1354,Z5313,Z1354,Z1354⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6735,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z747 u16 16),(R Z4472 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5654 u32 32),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2300 45),(R (R Z7079 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z193,Z3694,Z193,Z193⟩,⟨Z993,Z4804,Z993,Z993⟩,⟨(R Z1791 u39 39),(R Z6154 u119 119),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2515 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z357,(R Z4007 u32 32),Z357,Z357⟩,⟨(R u24 Z1151 24),Z5083,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6434 u119 119),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2771 120),Z7689,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z547,Z4220,Z547,Z547⟩,⟨Z1390,Z5357,Z1390,Z1390⟩,⟨(R u109 Z2122 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4536 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1552,Z5774,Z1552,Z1552⟩,⟨(R u45 Z2337 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z268,Z3762,Z268,Z268⟩,⟨Z1009,Z4840,Z1009,Z1009⟩,⟨Z1825,Z6238,Z1825,Z1825⟩,⟨(R u113 Z2550 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4071,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u24 Z1213 24),(R Z5142 u32 32),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1963,Z6562,Z1963,Z1963⟩,⟨(R u120 Z2880 120),(R Z7753 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z567,Z4296,Z567,Z567⟩,⟨Z1415,Z5426,Z1415,Z1415⟩,⟨(R u106 Z2183 106),Z6829,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z606,Z4363,Z606,Z606⟩,⟨Z1456,Z5515,Z1456,Z1456⟩,⟨Z2235,Z6907,Z2235,Z2235⟩⟩,⟨⟨Z161,Z3585,Z161,Z161⟩,⟨Z933,(R Z4740 u32 32),Z933,Z933⟩,⟨(R (R Z1658 u80 80) u88 88),Z6038,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2457 u16 16),(R (R Z7404 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z296,Z3854,Z296,Z296⟩,⟨(R u93 Z1076 93),Z4953,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R (R Z6330 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4134,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1328,Z5245,Z1328,Z1328⟩,⟨Z2030,(R Z6650 u64 64),Z2030,Z2030⟩,Z2990⟩⟩,⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨(R Z694 u16 16),(R Z4426 u32 32),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),Z5596,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2262 60),(R (R Z7038 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z181,Z3644,Z181,Z181⟩,⟨Z972,Z4782,Z972,Z972⟩,⟨(R u106 Z1749 106),Z6102,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2494 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨Z1138,Z5012,Z1138,Z1138⟩,⟨Z1864,(R Z6386 u119 119),Z1864,Z1864⟩,⟨(R u113 Z2713 113),(R Z7551 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z521,Z4183,Z521,Z521⟩,⟨Z1358,Z5321,Z1358,Z1358⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z6749 u16 16) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z771 u80 80),Z4507,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1509 29),Z5674,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),Z7104,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3721,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z997,Z4814,Z997,Z997⟩,⟨Z1800,Z6178,Z1800,Z1800⟩,⟨(R u113 Z2519 113),(R (R (R Z7449 u16 16) u80 80) u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4031,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1161,Z5093,Z1161,Z1161⟩,⟨Z1940,Z6502,Z1940,Z1940⟩,⟨(R u120 Z2775 120),Z7710,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z554,Z4235,Z554,Z554⟩,⟨Z1396,(R Z5368 u32 32),Z1396,Z1396⟩,⟨(R u106 Z2170 106),Z6795,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z904,Z4556,Z904,Z904⟩,⟨(R u29 Z1567 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z7224,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z277,Z3773,Z277,Z277⟩,⟨Z1023,(R Z4853 u32 32),Z1023,Z1023⟩,⟨Z1829,Z6262,Z1829,Z1829⟩,⟨(R u113 Z2554 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4079 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R u24 Z1227 24) u32 32) u56 56),Z5152,(R (R (R u24 Z1227 24) u32 32) u56 56),(R (R (R u24 Z1227 24) u32 32) u56 56)⟩,⟨Z1969,Z6575,Z1969,Z1969⟩,⟨(R u120 (R (R Z2889 u88 88) u119 119) 120),Z7776,(R u120 (R (R Z2889 u88 88) u119 119) 120),(R u120 (R (R Z2889 u88 88) u119 119) 120)⟩⟩,⟨⟨Z574,Z4315,Z574,Z574⟩,⟨(R u60 Z1422 60),(R Z5443 u32 32),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2187 106),Z6833,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z613 u80 80),(R Z4379 u32 32),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1463 u124 124),Z5522,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2240 u111 111),(R (R Z6936 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z165,Z3594,Z165,Z165⟩,⟨Z953,Z4751,Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6050,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7409 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1091,Z4960,Z1091,Z1091⟩,⟨Z1852,(R (R Z6342 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z499,Z4143,Z499,Z499⟩,⟨Z1341,(R Z5259 u32 32),Z1341,Z1341⟩,⟨Z2048,(R Z6670 u64 64),Z2048,Z2048⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z718 u80 80),Z4434,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5603 u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2277,(R (R Z7071 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z185,Z3654,Z185,Z185⟩,⟨Z984,Z4789,Z984,Z984⟩,⟨(R u106 Z1755 106),Z6118,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2506 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3982,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1142 u88 88),Z5049,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1868,Z6406,Z1868,Z1868⟩,⟨Z2742,Z7582,Z2742,Z2742⟩⟩,⟨⟨Z536,(R Z4209 u32 32),Z536,Z536⟩,⟨Z1370,Z5330,Z1370,Z1370⟩,⟨(R u120 Z2073 120),(R (R Z6780 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z830,(R Z4516 u32 32),Z830,Z830⟩,⟨(R u93 Z1529 93),(R Z5712 u32 32),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,Z3735,Z244,Z244⟩,⟨(R u24 Z1001 24),Z4820,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1815,Z6194,Z1815,Z1815⟩,⟨(R u49 Z2525 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4051,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1195 u88 88),(R Z5104 u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1948,Z6534,Z1948,Z1948⟩,⟨Z2780,Z7735,Z2780,Z2780⟩⟩,⟨⟨Z558,Z4254,Z558,Z558⟩,⟨Z1406,Z5377,Z1406,Z1406⟩,⟨(R u106 Z2175 106),(R Z6805 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R Z3205 u125 125)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z908,Z4582,Z908,Z908⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5990,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z7299 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z284,Z3800,Z284,Z284⟩,⟨Z1030,Z4874,Z1030,Z1030⟩,⟨Z1833,(R (R Z6294 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R (R Z7470 u16 16) u80 80) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,⟨(R u93 Z1286 93),Z5194,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,Z6590,Z1974,Z1974⟩,⟨Z2893,(R Z7799 u119 119),Z2893,Z2893⟩⟩,⟨⟨Z581,Z4322,Z581,Z581⟩,⟨(R u60 Z1429 60),(R Z5458 u32 32),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2198,Z6842,Z2198,Z2198⟩,(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z617 u80 80),Z4386,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5533 u32 32),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2248 60),(R (R Z6940 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z173,Z3620,Z173,Z173⟩,⟨Z959,(R Z4757 u32 32),Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6070,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,(R (R Z7414 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R Z324 u39 39),Z3868,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u24 Z1107 24),Z4981,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1856,Z6358,Z1856,Z1856⟩,⟨(R Z2651 u56 56),Z7495,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u106 Z503 106),Z4151,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1348,Z5275,Z1348,Z1348⟩,⟨(R u103 Z2057 103),(R (R Z6698 u64 64) u119 119),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z722,Z4462,Z722,Z722⟩,⟨(R u93 Z1494 93),Z5615,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2293 u124 124),(R (R Z7075 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z189,Z3675,Z189,Z189⟩,⟨Z989,Z4799,Z989,Z989⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z347,Z3992,Z347,Z347⟩,⟨Z1146,Z5064,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6422,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2763 120),Z7612,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z543,Z4214,Z543,Z543⟩,⟨Z1383,(R Z5341 u32 32),Z1383,Z1383⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6785 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4530 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1533 93),(R Z5723 u32 32),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,(R (R Z7195 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z262,Z3758,Z262,Z262⟩,⟨Z1005,Z4833,Z1005,Z1005⟩,⟨Z1821,Z6210,Z1821,Z1821⟩,⟨(R u49 Z2530 49),(R (R (R Z7457 u16 16) u80 80) u119 119),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z392,Z4062,Z392,Z392⟩,⟨(R (R Z1199 u88 88) u119 119),(R Z5127 u32 32),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z1957,Z6546,Z1957,Z1957⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R Z7747 u64 64),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z562,(R Z4271 u32 32),Z562,Z562⟩,⟨Z1410,Z5418,Z1410,Z1410⟩,⟨(R u106 Z2179 106),Z6810,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z923,Z4604,Z923,Z923⟩,⟨(R u93 Z1593 93),Z6006,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2365 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z288,Z3816,Z288,Z288⟩,⟨(R Z1037 u88 88),Z4911,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1837,(R (R Z6310 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2577 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z471,Z4104,Z471,Z471⟩,⟨(R u93 Z1299 93),Z5213,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2007 103),Z6606,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2942 u125 125),(R Z7816 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z590 u16 16),Z4333,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1441,Z5471,Z1441,Z1441⟩,⟨Z2211,Z6850,Z2211,Z2211⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z600,Z4351,Z600,Z600⟩,⟨Z1450,(R Z5510 u32 32),Z1450,Z1450⟩,⟨Z2224,(R Z6868 u64 64),Z2224,Z2224⟩⟩,⟨⟨Z158,Z3575,Z158,Z158⟩,⟨Z930,Z4704,Z930,Z930⟩,⟨(R Z1654 u88 88),(R Z6026 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2440,(R (R Z7401 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨Z293,Z3824,Z293,Z293⟩,⟨Z1042,Z4943,Z1042,Z1042⟩,⟨Z1845,(R (R Z6322 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u49 Z2588 49),(R (R (R Z7479 u16 16) u80 80) u119 119),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4126,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1322,(R Z5236 u32 32),Z1322,Z1322⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),(R Z6626 u64 64),(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,(R u106 Z2978 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4403,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z5579,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2259 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z178,Z3639,Z178,Z178⟩,⟨Z969,(R Z4773 u32 32),Z969,Z969⟩,⟨Z1735,Z6090,Z1735,Z1735⟩,⟨(R u49 Z2490 49),(R (R (R Z7419 u16 16) u80 80) u119 119),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z331,Z3877,Z331,Z331⟩,⟨Z1127,(R Z5006 u32 32),Z1127,Z1127⟩,⟨Z1861,Z6378,Z1861,Z1861⟩,⟨(R u120 Z2673 120),Z7524,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z516,Z4171,Z516,Z516⟩,⟨Z1355,(R Z5316 u32 32),Z1355,Z1355⟩,⟨(R u103 Z2063 103),Z6737,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z748 u16 16),Z4479,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5657 u32 32),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2303 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z194,Z3716,Z194,Z194⟩,⟨(R u24 Z994 24),Z4807,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1796 103),Z6158,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2516 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4012,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1154 24),Z5086,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1924,Z6438,Z1924,Z1924⟩,⟨(R u120 Z2772 120),Z7691,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z548,Z4230,Z548,Z548⟩,⟨Z1391,(R Z5363 u32 32),Z1391,Z1391⟩,⟨(R u106 Z2164 106),(R (R Z6791 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z883,(R Z4546 u32 32),Z883,Z883⟩,⟨Z1553,Z5805,Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨Z1017,Z4844,Z1017,Z1017⟩,⟨Z1826,Z6242,Z1826,Z1826⟩,⟨(R u113 Z2551 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4072,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R (R u24 Z1223 24) u32 32) u56 56),(R Z5143 u32 32),(R (R (R u24 Z1223 24) u32 32) u56 56),(R (R (R u24 Z1223 24) u32 32) u56 56)⟩,⟨Z1965,(R Z6566 u64 64),Z1965,Z1965⟩,⟨(R u120 Z2883 120),Z7769,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z568,Z4306,Z568,Z568⟩,⟨Z1416,(R Z5432 u32 32),Z1416,Z1416⟩,⟨(R u106 Z2184 106),Z6830,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z607,Z4370,Z607,Z607⟩,⟨Z1460,Z5516,Z1460,Z1460⟩,⟨(R Z2236 u111 111),(R (R Z6932 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z162,Z3589,Z162,Z162⟩,⟨Z934,Z4741,Z934,Z934⟩,⟨Z1659,(R (R Z6042 u16 16) u80 80),Z1659,Z1659⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7405 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z297,Z3858,Z297,Z297⟩,⟨(R u93 Z1077 93),(R Z4955 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1849,(R (R Z6331 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R (R Z7484 u16 16) u80 80) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z496,Z4136,Z496,Z496⟩,⟨Z1329,(R Z5247 u32 32),Z1329,Z1329⟩,⟨Z2041,(R Z6651 u64 64),Z2041,Z2041⟩,(R u106 Z2991 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z695 u16 16),(R Z4427 u32 32),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5598 u32 32),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2269 106),(R (R Z7053 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z182,Z3645,Z182,Z182⟩,⟨Z979,Z4784,Z979,Z979⟩,⟨Z1751,Z6106,Z1751,Z1751⟩,⟨(R u49 Z2495 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u103 Z335 103),(R Z3931 u32 32),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1139,Z5015,Z1139,Z1139⟩,⟨Z1865,Z6390,Z1865,Z1865⟩,⟨(R u113 Z2714 113),(R Z7565 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z522,Z4194,Z522,Z522⟩,⟨Z1359,Z5322,Z1359,Z1359⟩,⟨(R u120 Z2068 120),Z6750,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4513 u32 32),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1510 29),Z5678,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),(R Z7148 u119 119),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z998,(R Z4815 u32 32),Z998,Z998⟩,⟨(R u103 Z1808 103),Z6179,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2521 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z366,Z4032,Z366,Z366⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨Z1943,Z6506,Z1943,Z1943⟩,⟨(R u120 Z2776 120),(R Z7711 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z555,Z4246,Z555,Z555⟩,⟨Z1401,(R Z5371 u32 32),Z1401,Z1401⟩,⟨(R u106 Z2171 106),Z6799,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z905,Z4568,Z905,Z905⟩,⟨(R u93 Z1580 93),Z5974,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),(R Z7291 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z281,Z3793,Z281,Z281⟩,⟨Z1024,(R Z4854 u32 32),Z1024,Z1024⟩,⟨Z1830,Z6270,Z1830,Z1830⟩,⟨(R u113 Z2555 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4082,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z5159,Z1254,Z1254⟩,⟨Z1970,Z6578,Z1970,Z1970⟩,⟨(R u120 (R (R Z2890 u88 88) u119 119) 120),(R Z7781 u64 64),(R u120 (R (R Z2890 u88 88) u119 119) 120),(R u120 (R (R Z2890 u88 88) u119 119) 120)⟩⟩,⟨⟨Z575,Z4316,Z575,Z575⟩,⟨(R u60 Z1423 60),Z5445,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2188 106),Z6839,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z614 u80 80),Z4382,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1464 u124 124),Z5523,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2241 u111 111),(R (R Z6937 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z166,Z3595,Z166,Z166⟩,⟨Z954,Z4753,Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6058,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z308,Z3863,Z308,Z308⟩,⟨Z1095,Z4964,Z1095,Z1095⟩,⟨Z1853,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1853,Z1853⟩,⟨(R Z2626 u119 119),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4146 u32 32),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1342,(R Z5262 u32 32),Z1342,Z1342⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6674 u119 119),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z719 u80 80),Z4435,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5606 u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u106 Z2279 106),(R (R Z7072 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z186,Z3656,Z186,Z186⟩,⟨Z985,Z4790,Z985,Z985⟩,⟨(R u106 Z1756 106),Z6126,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2508 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3983,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1143 u88 88),Z5058,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1869,Z6410,Z1869,Z1869⟩,⟨Z2754,Z7590,Z2754,Z2754⟩⟩,⟨⟨Z539,(R Z4210 u32 32),Z539,Z539⟩,⟨Z1380,Z5331,Z1380,Z1380⟩,⟨(R u120 Z2075 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨Z87,Z3467,Z87,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4518 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5715 u32 32),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,⟨(R u24 Z1002 24),Z4821,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1818,Z6198,Z1818,Z1818⟩,⟨(R u49 Z2526 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z380,Z4054,Z380,Z380⟩,⟨(R (R Z1196 u88 88) u119 119),Z5106,(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨Z1949,Z6538,Z1949,Z1949⟩,⟨Z2785,(R Z7740 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z559,Z4256,Z559,Z559⟩,⟨Z1407,Z5385,Z1407,Z1407⟩,⟨(R u106 Z2176 106),Z6807,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3206 u125 125)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z920,Z4583,Z920,Z920⟩,⟨(R u93 Z1590 93),Z5994,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z7300 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z285,Z3810,Z285,Z285⟩,⟨Z1031,Z4896,Z1031,Z1031⟩,⟨Z1834,(R (R Z6298 u16 16) u80 80),Z1834,Z1834⟩,⟨Z2574,(R (R Z7471 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z460,Z4087,Z460,Z460⟩,⟨(R u93 Z1287 93),(R Z5197 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z6594,Z1975,Z1975⟩,⟨(R u113 Z2921 113),Z7801,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z585,(R Z4326 u32 32),Z585,Z585⟩,⟨(R u60 Z1433 60),(R Z5459 u32 32),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2199,(R Z6847 u64 64),Z2199,Z2199⟩,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4387,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1472 29),(R Z5536 u32 32),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2249,(R (R Z6941 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z174,Z3632,Z174,Z174⟩,⟨Z960,Z4758,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6074,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2482 u111 111),(R (R Z7415 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R Z325 u39 39),Z3873,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1108 24),(R Z4991 u32 32),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1857,Z6359,Z1857,Z1857⟩,⟨(R u120 Z2660 120),Z7498,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u106 Z504 106),Z4154,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1349,Z5279,Z1349,Z1349⟩,⟨(R u103 Z2058 103),(R (R Z6716 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z724,Z4463,Z724,Z724⟩,⟨(R u93 Z1496 93),Z5619,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z190,Z3689,Z190,Z190⟩,⟨(R u24 Z990 24),Z4800,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1787 u39 39),Z6142,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2512 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z3998,Z353,Z353⟩,⟨(R Z1147 u88 88),Z5068,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),Z6423,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2764 120),(R Z7614 u119 119),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z544,Z4216,Z544,Z544⟩,⟨Z1384,Z5342,Z1384,Z1384⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6786 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4531 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5738 u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z263,Z3759,Z263,Z263⟩,⟨(R u24 Z1006 24),Z4836,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1822,(R Z6218 u119 119),Z1822,Z1822⟩,⟨(R u49 Z2531 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4063,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1202 24),Z5129,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1960,Z6550,Z1960,Z1960⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z7748,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z563,Z4278,Z563,Z563⟩,⟨Z1411,(R Z5420 u32 32),Z1411,Z1411⟩,⟨(R u106 Z2180 106),Z6811,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z924,Z4615,Z924,Z924⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6010,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2383 45),(R Z7352 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z289,Z3817,Z289,Z289⟩,⟨(R Z1038 u88 88),Z4919,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1838,(R (R Z6311 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u49 Z2578 49),(R (R (R Z7475 u16 16) u80 80) u119 119),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z480,Z4114,Z480,Z480⟩,⟨Z1304,Z5222,Z1304,Z1304⟩,⟨(R u103 Z2010 103),Z6610,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2946,(R Z7822 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z591 u16 16),Z4334,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1442,Z5475,Z1442,Z1442⟩,⟨Z2212,(R Z6855 u64 64),Z2212,Z2212⟩,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37060 ok37060)
