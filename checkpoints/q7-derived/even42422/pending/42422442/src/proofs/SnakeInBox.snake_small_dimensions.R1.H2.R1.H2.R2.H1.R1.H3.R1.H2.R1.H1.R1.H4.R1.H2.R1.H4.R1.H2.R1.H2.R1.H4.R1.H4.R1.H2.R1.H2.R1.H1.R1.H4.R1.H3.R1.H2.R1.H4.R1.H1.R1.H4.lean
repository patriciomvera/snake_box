import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s30451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 7084324427007554584600) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 85222083657748) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214430691536) (lf 11140923430) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061861) (lf 8265060165114212745244) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747289221) (lf 1130533259848810532) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960235) (lf 1108004263508508720) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288457225) (lf 810737553727979550) (lf 3288457225) (lf 3288457225)) (node (lf 91277957943850287122169870) (lf 8265096200508301541416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1504262753647902734) (lf 1071965573368102982) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 16577667257)) (node (node (lf 87421443301511) (lf 954862087988478004) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 1130485978969063432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 135249326424076) (lf 48934106603545) (lf 48934106603545)) (lf 3359007))) (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 7822284261949826400280) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 1130504671606538262) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 12348883000) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 878294296514854936) (lf 9597722763) (lf 9597722763)) (node (lf 101716168319113) (lf 7895981169550786134046) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564237449) (lf 101158828245019) (lf 14564237449) (lf 14564237449)) (lf 1957999)) (node (node (lf 12013707411) (lf 878297596123529256) (lf 12013707411) (lf 12013707411)) (node (lf 3288719401) (lf 8265006130714777223212) (lf 3288719401) (lf 3288719401)) (node (lf 14295916691) (lf 1130538760896692312) (lf 14295916691) (lf 14295916691)) (lf 25502253116)) (node (node (lf 31337759301653) (lf 963875884313002048) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 1130481581190922252) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368537) (lf 891790796242944014) (lf 14564368537) (lf 14564368537)) (lf 3375405))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 8264852999531353325596) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047702584) (lf 16845832248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 129756868477016) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093899) (lf 711654507528044572) (lf 112710479093899) (lf 112710479093899)) (node (lf 1417261) (lf 8265006123018195828766) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 138005219033136) (lf 42336231399437) (lf 42336231399437)) (lf 7986913395)) (node (node (lf 117108257235091) (lf 783720896249823267) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308920467) (lf 8265060175009817395246) (lf 16308920467) (lf 16308920467)) (node (lf 12544308434414017740820) (lf 78074452492296) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326211)) (node (node (lf 101715094462601) (lf 1008923970718318627) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973658265) (lf 1130534357749841932) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056403) (lf 17181081620) (lf 2056403) (lf 2056403)) (lf 3211577))) (node (node (node (lf 2617319431) (lf 3228021) (lf 2617319431) (lf 2617319431)) (node (lf 11342766215) (lf 6641611578635998052380) (lf 11342766215) (lf 11342766215)) (node (lf 1614019) (lf 16846258284) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 1153035864956862502) (lf 16577847527) (lf 16577847527))) (node (node (lf 122887) (lf 878307490923020316) (lf 122887) (lf 122887)) (node (lf 130304812884133) (lf 7527055300772736909352) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 936856485035114564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1103514964915290292)) (node (node (lf 7822230218758660702340) (lf 864786790262095907) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593222676) (lf 8265096213702441074752) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003847) (lf 6125057697579801018376) (lf 65426781003847) (lf 65426781003847)) (lf 3391763)) (node (node (lf 1286299) (lf 6641539518842936737816) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 891797947900542990) (lf 1564861) (lf 1564861)) (node (lf 193520556769360) (lf 7305739397988488773654) (lf 193520556769360) (lf 193520556769360)) (lf 3227973)))) (node (node (node (node (lf 286727) (lf 3424597) (lf 286727) (lf 286727)) (node (lf 10551816850382935736334) (lf 8264916047727113371672) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 1130511268542185492) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 13153894448) (lf 843843) (lf 843843))) (node (node (lf 2751668233) (lf 3441023) (lf 2751668233) (lf 2751668233)) (node (lf 57728185999397) (lf 6346436652957855711262) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503909063) (lf 1130511269750145062) (lf 15503909063) (lf 15503909063)) (node (lf 7315742765) (lf 7305793459875714990136) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435924489) (lf 918823944785068062) (lf 5435924489) (lf 5435924489)) (node (lf 131403384971407) (lf 7527055302971760164908) (lf 131403384971407) (lf 131403384971407)) (node (lf 794705) (lf 1130522267685158992) (lf 794705) (lf 794705)) (lf 17248755897)) (node (node (lf 118207768879239) (lf 1008905283517022260) (lf 118207768879239) (lf 118207768879239)) (node (lf 12819308711) (lf 137997836484616) (lf 12819308711) (lf 12819308711)) (node (lf 1549291054346960920) (lf 81373390077966) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3490079))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 7896125281440327368728) (lf 1351717) (lf 1351717)) (node (lf 516143) (lf 1130533258909286422) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 134153572876356) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 810737553325326360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101166412513416) (lf 7527055295275178770462) (lf 101166412513416) (lf 101166412513416)) (node (lf 114362498449544) (lf 108862053597232) (lf 114362498449544) (lf 114362498449544)) (lf 909359)) (node (node (lf 15944596496403) (lf 864783498371137576) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362477613) (lf 8265105209906579554348) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 138004682096744) (lf 1744981) (lf 1744981)) (lf 210014640652350)) (node (node (lf 48932092846103) (lf 1008913531800387648) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526453) (lf 16845471756) (lf 12953526453) (lf 12953526453)) (node (lf 1777817) (lf 82473304375316) (lf 1777817) (lf 1777817)) (lf 3522861))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 7084306414808068325404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728441) (lf 13288128539) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 16509747304) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 878294296783290396) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416805) (lf 7896161313535881281566) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 1130517868027969592) (lf 59928820162573) (lf 59928820162573)) (lf 2007157)) (node (node (lf 99516339658901) (lf 864785690750451747) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864371) (lf 7527136372163099492404) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406084) (lf 666607514862911496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3482023)) (node (node (lf 119309428007049) (lf 6198808653873847435288) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526425) (lf 698140415144149006) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 1098959680723877908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506491))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 7895990175650529263644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 16509747227) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1062950674377408560) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154370575) (lf 954870333855924252) (lf 3154370575) (lf 3154370575)) (node (lf 1062952877763674276) (lf 7084360464600666636328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 1130522266879852612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1684411689229664342)) (node (node (lf 17044108140563) (lf 918829992434565166) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702322573477) (lf 8265105231896812109908) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104419557713788998) (lf 972852292208689160) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3211543)) (node (node (lf 1286173) (lf 7895918115857467949080) (lf 1286173) (lf 1286173)) (node (lf 2056381) (lf 972862741193359374) (lf 2056381) (lf 2056381)) (node (lf 193520556769360) (lf 101166076067876) (lf 193520556769360) (lf 193520556769360)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 7822203197156533583896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499741) (lf 1130533258775068692) (lf 499741) (lf 499741)) (node (lf 106994141370981130044981282) (lf 852016) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11342520455) (lf 98966985793588) (lf 11342520455) (lf 11342520455)) (node (lf 57727649128457) (lf 7527028273677414498334) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027382981) (lf 1130517866820010022) (lf 14027382981) (lf 14027382981)) (node (lf 13429720636300764741676) (lf 9076689904751377694788) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1225023080049508360) (lf 954849988058832926) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1071961176664260774) (lf 7084360466799689891884) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206733) (lf 1130534362313244752) (lf 15101206733) (lf 15101206733)) (lf 140753998905528)) (node (node (lf 14429642899) (lf 918839888039215168) (lf 14429642899) (lf 14429642899)) (node (lf 855785096216887446) (lf 1130517864806744072) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311441764505) (lf 9529851918) (lf 119311441764505) (lf 119311441764505)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 8265105198911463276568) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 11007123492) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 118760544075846) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 878307490654584856) (lf 42333143932939) (lf 42333143932939)) (node (lf 90068884478223274941366282) (lf 7084360459103108497438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 118757658394672) (lf 1663051) (lf 1663051)) (lf 17248936173)) (node (node (lf 46731190542357) (lf 954855485616750627) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187603) (lf 7896017207143898185774) (lf 3557187603) (lf 3557187603)) (node (lf 64327135158293) (lf 1130534364192292972) (lf 64327135158293) (lf 64327135158293)) (lf 2105569)) (node (node (lf 48932092846089) (lf 1008918473160097827) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526441) (lf 1130504670935449612) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 101165002326036) (lf 1810635) (lf 1810635)) (lf 3522863))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 10846892702916925472774) (lf 8264898035527627112476) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 140750441922748) (lf 13959913552) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986815079) (lf 135256305746036) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828891447050372) (lf 783712101566103580) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90671650296583557193433100) (lf 6641602578033813061672) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386380) (lf 1130534360702631992) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7852564533)) (node (node (lf 117110136316053) (lf 918828887084204067) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 7896125296833490157620) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 9127198728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211529)) (node (node (lf 7969822186296669536392) (lf 7084252369413516525592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499755) (lf 747682759824424974) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 108861718052886) (lf 14832804045) (lf 14832804045)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 7822230220953321111580) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953868503918561476612) (lf 2097403) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621353597059760168) (lf 936857579513495600) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 86871016292486) (lf 1008895937198424092) (lf 86871016292486) (lf 86871016292486)) (node (lf 1433647) (lf 8264952085320225423400) (lf 1433647) (lf 1433647)) (node (lf 5436399631) (lf 1130537660042870852) (lf 5436399631) (lf 5436399631)) (lf 2023655)) (node (node (lf 47830836371475) (lf 1008901980485607470) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025317) (lf 2056219) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 639588119879991308) (lf 135804116066455) (lf 135804116066455)) (lf 3408153)) (node (node (lf 1279055281468424204) (lf 6641584554839210524696) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1466539) (lf 1130533258372415502) (lf 1466539) (lf 1466539)) (node (lf 123709890961617) (lf 129753378816036) (lf 123709890961617) (lf 123709890961617)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 7527082313574408159256) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 16845553686) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 16509747248) (lf 1925351) (lf 1925351))) (node (node (lf 11342651529) (lf 711652306357305368) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678565896) (lf 6641602572536254922782) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027382921) (lf 1130533259983028262) (lf 14027382921) (lf 14027382921)) (node (lf 15906676941) (lf 1153040265016705092) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1204243) (lf 1204243)) (node (lf 8781505959233624260750) (lf 8264952087519248678956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7718215763) (lf 138003205652568) (lf 7718215763) (lf 7718215763)) (lf 7852630077)) (node (node (lf 14429642887) (lf 954868685058244672) (lf 14429642887) (lf 14429642887)) (node (lf 1107989974287171734) (lf 1130534357481406472) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14564384921) (lf 135249460641806) (lf 14564384921) (lf 14564384921)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 6641539521041959993372) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 393243) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 129756331606096) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167620109) (lf 954846689523949592) (lf 5167620109) (lf 5167620109)) (node (lf 11745452171) (lf 8264952079822667284510) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 138004547862576) (lf 15772246155) (lf 15772246155)) (lf 17181819116)) (node (node (lf 83418980732527781374738436) (lf 1008898681950502947) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170899) (lf 7896071250339426730030) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 1130538762373087342) (lf 64327135043605) (lf 64327135043605)) (lf 3187075)) (node (node (lf 10330573028832560988168) (lf 963886879429279828) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515689) (lf 972862741059141644) (lf 1515689) (lf 1515689)) (node (lf 1827019) (lf 9932963860) (lf 1827019) (lf 1827019)) (lf 3277107))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 7527046286976412385308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 16846094424) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 140748494602276) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 878300893853155356) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 7895981175048344272936) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 891820483057057819) (lf 130306155323533) (lf 130306155323533)) (lf 16443662517)) (node (node (lf 117110136283269) (lf 1008900880973979692) (lf 117110136283269) (lf 117110136283269)) (node (lf 93089501971846011145191444) (lf 7822338327135587500096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587159) (lf 9127657480) (lf 48934106587159) (lf 48934106587159)) (lf 3408145)) (node (node (lf 237595) (lf 8264843990133075312664) (lf 237595) (lf 237595)) (node (lf 417835) (lf 137998239137806) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 891795194289455126) (lf 15101321431) (lf 15101321431)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 7896071240443822080028) (lf 57727649128487) (lf 57727649128487)) (node (lf 15369609413) (lf 828752501791981604) (lf 15369609413) (lf 15369609413)) (node (lf 197919140249640) (lf 972891874627551280) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 783713206178758790) (lf 774706001822973982) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 8265006128515753967656) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449665551) (lf 1130517868967493702) (lf 7449665551) (lf 7449665551)) (lf 16577896665)) (node (node (lf 10256777031044682629126) (lf 864790088998453300) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134702322458773) (lf 138005084799003) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 101164465455116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440925)) (node (node (lf 990878240020267148) (lf 7895963151853741735960) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056347) (lf 140754333843470) (lf 2056347) (lf 2056347)) (node (lf 9445746397716005191888) (lf 11140464678) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490125))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 155653) (lf 155653)) (node (lf 1288046537603203086) (lf 7527046284777389129752) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362575901) (lf 137998641790996) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 130853024677926) (lf 843877) (lf 843877))) (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 7896161312436369653788) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 91269867372582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234301610) (lf 140751984590896) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435940873) (lf 864777994168983582) (lf 5435940873) (lf 5435940873)) (node (lf 91277957943850287122137102) (lf 8265105207707556298792) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 1130534361642156102) (lf 1712209) (lf 1712209)) (lf 17248985305)) (node (node (lf 10671562903) (lf 954862082686738484) (lf 10671562903) (lf 10671562903)) (node (lf 9002857884217955877012) (lf 10402988040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 17181016076) (lf 53332287348761) (lf 53332287348761)) (lf 3408159))) (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 7896071238244798824472) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 1130511268676403222) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 135252279214136) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 878296495538143256) (lf 11476770955) (lf 11476770955)) (node (lf 828755251310133384) (lf 8264916051025648255006) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564335753) (lf 138001057775664) (lf 14564335753) (lf 14564335753)) (lf 909419)) (node (node (lf 12013723795) (lf 810740302842593320) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 7896125292435443646508) (lf 4362477615) (lf 4362477615)) (node (lf 16309215443) (lf 140754334449752) (lf 16309215443) (lf 16309215443)) (lf 208914994790460)) (node (node (lf 48929945346069) (lf 963877535526600768) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339638497305) (lf 1130484879725854732) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368537) (lf 972855590743572494) (lf 14564368537) (lf 14564368537)) (lf 3391789))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 6346436651858344083484) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702576) (lf 13153894427) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 130856380121176) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 878288799225069596) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964965) (lf 7822338308443889827870) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 17181925424) (lf 59928551710733) (lf 59928551710733)) (lf 7986896947)) (node (node (lf 99516339626131) (lf 878297596391964716) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 7896161322331974303790) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 639585917098639368) (lf 119311307415701) (lf 119311307415701)) (lf 3350935)) (node (node (lf 101715094446217) (lf 1008923970718318659) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 1130537656284774412) (lf 12416622761) (lf 12416622761)) (node (lf 1728667) (lf 6789149498030877360148) (lf 1728667) (lf 1728667)) (lf 3277113))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 15503532199) (lf 7084333436405832597532) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 15973179502) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 936849882931986480) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154370575) (lf 918823944650850332) (lf 3154370575) (lf 3154370575)) (node (lf 130303739076749) (lf 7822203205952626606120) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1130517868833275972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543)) (node (node (lf 7822230220957683957892) (lf 864786796906020910) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 8265105220901695832128) (lf 101716973740197) (lf 101716973740197)) (node (lf 47834326425623) (lf 738665112659066888) (lf 47834326425623) (lf 47834326425623)) (lf 3195157)) (node (node (lf 1302683) (lf 7084261376612771282968) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 1130512367651176462) (lf 1548467) (lf 1548467)) (node (lf 193520556769360) (lf 7305793441184017317910) (lf 193520556769360) (lf 193520556769360)) (lf 3293509)))) (node (node (node (node (lf 548871) (lf 3539285) (lf 548871) (lf 548871)) (node (lf 105014031999119) (lf 6641611576436974796824) (lf 105014031999119) (lf 105014031999119)) (node (lf 499765) (lf 1130517865612050452) (lf 499765) (lf 499765)) (node (lf 942187) (lf 13288128560) (lf 942187) (lf 942187))) (node (node (lf 9740061028098481635332) (lf 3473791) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 6420223629252828135454) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430036103) (lf 891803996086911014) (lf 14430036103) (lf 14430036103)) (node (lf 7315693645) (lf 7969876246530466807864) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436219405) (lf 918821190502998046) (lf 5436219405) (lf 5436219405)) (node (lf 131404458746023) (lf 7822203208151649861676) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223437) (lf 114359612014672) (lf 6510223437) (lf 6510223437)) (lf 140753999134936)) (node (node (lf 14429659287) (lf 1008905279020490804) (lf 14429659287) (lf 14429659287)) (node (lf 12416508055) (lf 1130504670667014152) (lf 12416508055) (lf 12416508055)) (node (lf 123709622509781) (lf 6789068429939049660430) (lf 123709622509781) (lf 123709622509781)) (lf 3522847))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 8265060162915189489688) (lf 29140078370853) (lf 29140078370853)) (node (lf 516127) (lf 1130534358420930582) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 135253084520516) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 810731500307120152) (lf 1155085) (lf 1155085)) (node (lf 101166412497032) (lf 7822203200455068467230) (lf 101166412497032) (lf 101166412497032)) (node (lf 118760544960648) (lf 138001997414448) (lf 118760544960648) (lf 118760544960648)) (lf 16040943791)) (node (node (lf 29138736029715) (lf 878307491728326696) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362477609) (lf 7084360467899201519662) (lf 4362477609) (lf 4362477609)) (node (lf 48933972369477) (lf 138005084799080) (lf 48933972369477) (lf 48933972369477)) (lf 25636552766)) (node (node (lf 31337759285257) (lf 954875282128011340) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622761) (lf 1130493675819008012) (lf 12416622761) (lf 12416622761)) (node (lf 190221015138330) (lf 90169885884436) (lf 190221015138330) (lf 190221015138330)) (lf 3359023))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 7527028272577902870556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304824) (lf 13288824902) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 2097256) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416781) (lf 8265096195010743402526) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 1130522266074546232) (lf 59928551661581) (lf 59928551661581)) (lf 7852679253)) (node (node (lf 117108525703317) (lf 864785697394393132) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140480991253) (lf 7822284277342989189172) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 82472499068936) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3514795)) (node (node (lf 828746454143238280) (lf 6346382606463792283672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416524441) (lf 1130485979371716622) (lf 12416524441) (lf 12416524441)) (node (lf 15101305045) (lf 140747420860436) (lf 15101305045) (lf 15101305045)) (lf 3522875))) (node (node (node (lf 4764917767) (lf 3277175) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 8264925057125391384604) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 16510050422) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 1071957873766367280) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 963859940924637212) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062944631225090188) (lf 7527082322370501181480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436432455) (lf 138001863475268) (lf 5436432455) (lf 5436432455)) (lf 16577880279)) (node (node (lf 47830433718291) (lf 954858784151855150) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447589) (lf 137997836312584) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617969311018801217558) (lf 140746615554056) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3277079)) (node (node (lf 10478020865789331144716) (lf 8264852997332330070040) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564851) (lf 1130522263255973902) (lf 1564851) (lf 1564851)) (node (lf 123710025179345) (lf 114360215797796) (lf 123710025179345) (lf 123710025179345)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 999903581552459918) (lf 7895990173451506008088) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 1130534358286712852) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 15838576688) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 107215269134371) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999369) (lf 7895963155152276619294) (lf 57728185999369) (lf 57728185999369)) (node (lf 14564253893) (lf 1130522264866586662) (lf 14564253893) (lf 14564253893)) (node (lf 15906726093) (lf 1153035866970128452) (lf 15906726093) (lf 15906726093))) (node (node (lf 1225023082331226124) (lf 954870333990141982) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1071952929991475342) (lf 7527082324569524437036) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843409) (lf 1130537660848177232) (lf 1843409) (lf 1843409)) (lf 140753864687800)) (node (node (lf 10671546503) (lf 918839882200670272) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974287270054) (lf 1130522262853320712) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101272279) (lf 101164599672846) (lf 15101272279) (lf 15101272279)) (lf 3326245))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 6198817663272125448220) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564847) (lf 16845668388) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 135253218738246) (lf 7047258149) (lf 7047258149))) (node (node (lf 3020005381) (lf 918823944382414872) (lf 3020005381) (lf 3020005381)) (node (lf 11745468587) (lf 7527082316872943042590) (lf 11745468587) (lf 11745468587)) (node (lf 630859) (lf 138003205521456) (lf 630859) (lf 630859)) (lf 16040960209)) (node (node (lf 29138736029701) (lf 954855490918711336) (lf 29138736029701) (lf 29138736029701)) (node (lf 7717953587) (lf 8264952088618760306734) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610181) (lf 1130537662727225452) (lf 64327403610181) (lf 64327403610181)) (lf 2105537)) (node (node (lf 10330428896601853558792) (lf 1008918477656555596) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526425) (lf 1130511268005314572) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 107762072190996) (lf 2056413) (lf 2056413)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3260781) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794660253730) (lf 6420241642551826022428) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 140750441922744) (lf 16846028880) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274567) (lf 17181868148) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828892453707914) (lf 878297595318222876) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 90673421238059478307651620) (lf 7084324435803647606824) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124496039062568972) (lf 1130537659237564472) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7852433461)) (node (node (lf 99516339626117) (lf 954857684640227372) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864357) (lf 8265060178308352278580) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834291348) (lf 101164197019656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293449)) (node (node (lf 972878684850667656) (lf 7526974227183351070744) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516147) (lf 1130494775464869902) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 118757322850326) (lf 14832803997) (lf 14832803997)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 8264952078723155656732) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940561512599404548) (lf 747687708499165220) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621353597059760168) (lf 972886377069330480) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 95667109314694) (lf 1008892084880957468) (lf 95667109314694) (lf 95667109314694)) (node (lf 26941189349415) (lf 7527136365566029725736) (lf 26941189349415) (lf 26941189349415)) (node (lf 7449747471) (lf 1130538759554515012) (lf 7449747471) (lf 7449747471)) (lf 2023639)) (node (node (lf 47830836371463) (lf 1008913530592428078) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702591025301) (lf 137999849668635) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 90169349013516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424537)) (node (node (lf 103914386137229) (lf 7084306412609045069848) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 1071941932995690510) (lf 2056371) (lf 2056371)) (node (lf 141302345474265) (lf 134151425392676) (lf 141302345474265) (lf 141302345474265)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 7896017195049270280216) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 738675561106538518) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 2097200) (lf 1990887) (lf 1990887))) (node (node (lf 756688309476966532) (lf 734173610880778264) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168335525) (lf 7084324430306089467934) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564253833) (lf 1130534359494672422) (lf 14564253833) (lf 14564253833)) (node (lf 15906676909) (lf 1153035867104346182) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 774711505823563816) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 7527136367765052981292) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151123) (lf 1130533263338471512) (lf 5839151123) (lf 5839151123)) (lf 25502318700)) (node (node (lf 7895918115861830975622) (lf 954868679756505152) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107989973884518550) (lf 1130537656016338952) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101272277) (lf 17181032462) (lf 15101272277) (lf 15101272277)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3260771) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130181) (lf 7084261378811794538524) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356228145) (lf 1269808) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564549) (lf 135253889826896) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167751181) (lf 1008889885857701912) (lf 5167751181) (lf 5167751181)) (node (lf 15772016811) (lf 7527136360068471586846) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 130852286480432) (lf 1679437) (lf 1679437)) (lf 15973843152)) (node (node (lf 83418980840614172431630340) (lf 1008898686447255592) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 8265006131814288850990) (lf 16308936883) (lf 16308936883)) (node (lf 12544308436063486623812) (lf 140754334629998) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260675)) (node (node (lf 10330573028832560971784) (lf 1008922875703066708) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1515673) (lf 1130522263121756172) (lf 1515673) (lf 1515673)) (node (lf 2056415) (lf 129752305074196) (lf 2056415) (lf 2056415)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 11745435815) (lf 7822194192156302082076) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 1269864) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 91266444820518) (lf 7986798663) (lf 7986798663))) (node (node (lf 2080497675) (lf 864776894657355804) (lf 2080497675) (lf 2080497675)) (node (lf 95119232770189) (lf 8264916056523206393896) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 891820488761327684) (lf 130305886822541) (lf 130305886822541)) (lf 16443547861)) (node (node (lf 6641530511650192507012) (lf 1008913530458210348) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 7896125303430559924288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 134149546344456) (lf 65426915254343) (lf 65426915254343)) (lf 3457297)) (node (node (lf 253979) (lf 6198817661073102192664) (lf 253979) (lf 253979)) (node (lf 417819) (lf 1130504671069667342) (lf 417819) (lf 417819)) (node (lf 15101321375) (lf 936831191234248726) (lf 15101321375) (lf 15101321375)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 8265006121918684200988) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758931077) (lf 882795697320525860) (lf 13758931077) (lf 13758931077)) (node (lf 7449976939) (lf 114356189265968) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739465) (lf 878296495940796446) (lf 1006739465) (lf 1006739465)) (node (lf 61026049810471) (lf 7822338313941447966760) (lf 61026049810471) (lf 61026049810471)) (node (lf 1504262754050588742) (lf 108862053875782) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 16577896633)) (node (node (lf 87421443301523) (lf 878307492533633076) (lf 87421443301523) (lf 87421443301523)) (node (lf 6936804533563976614036) (lf 138005219033115) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 107761535320076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473693)) (node (node (lf 990895282651873428) (lf 8264898033328603856920) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9224227824150015983770) (lf 1130485979774369812) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1013431976714764496) (lf 101166210285606) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539277))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 286725) (lf 286725)) (node (lf 1288063580369010710) (lf 7822194189957278826520) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 532541) (lf 1130504671472320532) (lf 532541) (lf 532541)) (node (lf 827459) (lf 135251071254566) (lf 827459) (lf 827459))) (node (node (lf 1677795335) (lf 3383707) (lf 1677795335) (lf 1677795335)) (node (lf 57727649128485) (lf 8265096193911231774748) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 137999849750566) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 17180721200) (lf 1941613) (lf 1941613))) (node (node (lf 5436219407) (lf 864777994370547742) (lf 5436219407) (lf 5436219407)) (node (lf 96218744414351) (lf 6641611587432091074604) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 1130537660177088582) (lf 6510223437) (lf 6510223437)) (lf 17248985273)) (node (node (lf 118208171548823) (lf 963869287243235380) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 16845438984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332377) (lf 7969930265536739541004) (lf 53332287332377) (lf 53332287332377)) (lf 3440927))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 8265006119719660945432) (lf 1400995) (lf 1400995)) (node (lf 532543) (lf 1130522263792844822) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 114362363281476) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 783709901133471768) (lf 11476787339) (lf 11476787339)) (node (lf 101166412513444) (lf 6641611579735509680158) (lf 101166412513444) (lf 101166412513444)) (node (lf 118761216065732) (lf 107762541953072) (lf 118761216065732) (lf 118761216065732)) (lf 909415)) (node (node (lf 7748434236364146507923) (lf 878300894658461736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 8265060173910305767468) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 138004547862632) (lf 14430134419) (lf 14430134419)) (lf 7986864191)) (node (node (lf 31337759301641) (lf 1008911880586788928) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953443865) (lf 9395462156) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843417) (lf 140747018207246) (lf 1843417) (lf 1843417)) (lf 3457325))) (node (node (node (lf 4630814725) (lf 3228009) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 6420223628153316507676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047669808) (lf 13154607172) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 135254426697816) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 756694358065217564) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403964941) (lf 7896125284738862252062) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 1130511270958104632) (lf 59928820162629) (lf 59928820162629)) (lf 16577880275)) (node (node (lf 117108525670547) (lf 810742495423397932) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638579237) (lf 8265096203806836424750) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 1152999579059339272) (lf 134704738771093) (lf 134704738771093)) (lf 3416479)) (node (node (lf 119307280490633) (lf 1008923977362178134) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622745) (lf 140754333827084) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 828743699055116308) (lf 2056395) (lf 2056395)) (lf 3359035))) (node (node (node (lf 1543626759) (lf 3162487) (lf 1543626759) (lf 1543626759)) (node (lf 11745419399) (lf 7527055294175667142684) (lf 11745419399) (lf 11745419399)) (node (lf 1663171) (lf 16846274670) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 972878680487821360) (lf 16040911015) (lf 16040911015))) (node (node (lf 253967) (lf 918841536836894748) (lf 253967) (lf 253967)) (node (lf 130304812884109) (lf 7895990182247599030312) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 972885277557686299) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986896983)) (node (node (lf 7822230220957885309060) (lf 878307492130979886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 7896161338824648720460) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426781003799) (lf 747672311913824264) (lf 65426781003799) (lf 65426781003799)) (lf 3277077)) (node (node (lf 1269907) (lf 7526983234382605828120) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 936833944174329870) (lf 1548459) (lf 1548459)) (node (lf 23623114840) (lf 91270471270436) (lf 23623114840) (lf 23623114840)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 855771350710796430) (lf 7084333434206809341976) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 1130522263658627092) (lf 4094009373) (lf 4094009373)) (node (lf 876611) (lf 13959299120) (lf 876611) (lf 876611))) (node (node (lf 92919001325703) (lf 3506559) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061833) (lf 6641584558137745408030) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503777927) (lf 1130512369261789222) (lf 15503777927) (lf 15503777927)) (node (lf 7315693613) (lf 936849884542795832) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219401) (lf 918841536971112478) (lf 5436219401) (lf 5436219401)) (node (lf 131403384938639) (lf 7895990184446622285868) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206733) (lf 138002668781648) (lf 15101206733) (lf 15101206733)) (lf 140753999134904)) (node (node (lf 10671546515) (lf 1008913530995081268) (lf 10671546515) (lf 10671546515)) (node (lf 16577405095) (lf 1130511267736879112) (lf 16577405095) (lf 16577405095)) (node (lf 14564384981) (lf 90169483231246) (lf 14564384981) (lf 14564384981)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 7896161310237346398232) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581247) (lf 1130537656955863062) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 17181474884) (lf 7315726437) (lf 7315726437))) (node (node (lf 1946263563) (lf 864780748853870616) (lf 1946263563) (lf 1946263563)) (node (lf 1400875) (lf 7895990176750040891422) (lf 1400875) (lf 1400875)) (node (lf 118761216065672) (lf 114359611818032) (lf 118761216065672) (lf 118761216065672)) (lf 16040911023)) (node (node (lf 46730922074131) (lf 918826693899681832) (lf 46730922074131) (lf 46730922074131)) (node (lf 11215908654132681343016) (lf 7527082325669036064814) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327135158341) (lf 138005219033192) (lf 64327135158341) (lf 64327135158341)) (lf 25636487230)) (node (node (lf 48929945329673) (lf 954875276826345539) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622745) (lf 1130494775330652172) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 91269397528596) (lf 1827037) (lf 1827037)) (lf 3408175))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 7822176177757792567324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 16845946950) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 135255768875116) (lf 1892455) (lf 1892455))) (node (node (lf 774704907278172292) (lf 878296495806578716) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538124849165) (lf 8265105202209998159902) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 138001058168888) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7852679221)) (node (node (lf 99516071190661) (lf 864785690951942188) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412517) (lf 7896071253637961613364) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 90169080578056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3547567)) (node (node (lf 972861642219094152) (lf 6420169582758764707864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516157) (lf 10403037198) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 1153055654958497812) (lf 15101305037) (lf 15101305037)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3342711) (lf 4765048839) (lf 4765048839)) (node (lf 26940786663461) (lf 7084360458003596869660) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412128261) (lf 16846340214) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108016365720617126) (lf 140749836845104) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 96217938911367) (lf 963856087936163868) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763674252) (lf 7822230227550390878248) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747531) (lf 1130533261996294212) (lf 7449747531) (lf 7449747531)) (lf 2023667)) (node (node (lf 47830836387863) (lf 1008901980485435427) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447573) (lf 137998641618964) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 1153035862943596552) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3326231)) (node (node (lf 1279038238836817932) (lf 6346436649659320827928) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564843) (lf 85221681463310) (lf 1564843) (lf 1564843)) (node (lf 141302345490649) (lf 118758262374436) (lf 141302345490649) (lf 141302345490649)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 8264925054926368129048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 1130537656821645332) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 15972810800) (lf 1876163) (lf 1876163))) (node (node (lf 10268778629) (lf 734172511369134104) (lf 10268778629) (lf 10268778629)) (node (lf 89462576903014139050622984) (lf 8264898036627138740254) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13356277897) (lf 91269867831334) (lf 13356277897) (lf 13356277897)) (node (lf 15906726061) (lf 972885278631592004) (lf 15906726061) (lf 15906726061))) (node (node (lf 1225023082331226120) (lf 1008893184392323102) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1071961176664260750) (lf 7822230229749414133804) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 1130538760359821392) (lf 1728595) (lf 1728595)) (lf 2056435)) (node (node (lf 118208171532423) (lf 918841539252813888) (lf 118208171532423) (lf 118208171532423)) (node (lf 1107989974287270038) (lf 137997836943368) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777879) (lf 114358739402766) (lf 1777879) (lf 1777879)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 6346391615862070296604) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564831) (lf 11141341222) (lf 1564831) (lf 1564831)) (node (lf 7852630117) (lf 118761215164496) (lf 7852630117) (lf 7852630117))) (node (node (lf 5167489029) (lf 918841536568459288) (lf 5167489029) (lf 5167489029)) (node (lf 11611234443) (lf 7822230222052832739358) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 10402725936) (lf 15772262603) (lf 15772262603)) (lf 17248936145)) (node (node (lf 46732801155093) (lf 954870334661230632) (lf 46732801155093) (lf 46732801155093)) (node (lf 11289920812058490978322) (lf 7527136368864564609070) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 48933972254741) (lf 140754334613612) (lf 48933972254741) (lf 48933972254741)) (lf 17248821441)) (node (node (lf 10330573011789929414664) (lf 1008918473160097859) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581241) (lf 1130512367516958732) (lf 1581241) (lf 1581241)) (node (lf 1810587) (lf 114359142055956) (lf 1810587) (lf 1810587)) (lf 3326257))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 6641602571436743295004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441906360) (lf 14496235547) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274535) (lf 6789149506826970382372) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980775231620) (lf 810737553593761820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421184014633310388236) (lf 7527046293573482151976) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531337228) (lf 1130538758749208632) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 13724904574675183108148)) (node (node (lf 117108525670533) (lf 963864884028997667) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864341) (lf 8265096207105371308084) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 114358336749576) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 972878684850651272) (lf 7822122132363240767512) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516139) (lf 78068547018766) (lf 516139) (lf 516139)) (node (lf 14832738461) (lf 135249997512726) (lf 14832738461) (lf 14832738461)) (lf 3473729))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061863) (lf 7527136358968959959068) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940565910645915652) (lf 90170355744804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621353597059760168) (lf 1107994367903711280) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 95668115988618) (lf 1008913529384468508) (lf 95668115988618) (lf 95668115988618)) (node (lf 26941189316623) (lf 7822284270745919422504) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449698375) (lf 140754334285892) (lf 7449698375) (lf 7449698375)) (lf 16577880279)) (node (node (lf 10256524826167014998022) (lf 864790088797028387) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103915996881045) (lf 138001057775643) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 91268860657676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375389)) (node (node (lf 121506572181645) (lf 7527028270378879615000) (lf 121506572181645) (lf 121506572181645)) (node (lf 1400987) (lf 1130534357884059662) (lf 1400987) (lf 1400987)) (node (lf 141302345474257) (lf 135250937036836) (lf 141302345474257) (lf 141302345474257)) (lf 3440973)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 8264952076524132401176) (lf 352291) (lf 352291)) (node (lf 12684992669) (lf 1130494776001740822) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 114361557975096) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 711652308504789016) (lf 1006739467) (lf 1006739467)) (node (lf 92919941079177) (lf 7527046288075924013086) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564335813) (lf 1130537658029604902) (lf 14564335813) (lf 14564335813)) (node (lf 15906480301) (lf 140751447851088) (lf 15906480301) (lf 15906480301))) (node (node (lf 82814444134824463330082835) (lf 878296496611885096) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719405) (lf 7822284272944942678060) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 1130534362850115672) (lf 14430150867) (lf 14430150867)) (lf 208914994790460)) (node (node (lf 1253401) (lf 954870336271843392) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 1130538755527983112) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 7674593210272011567118) (lf 15101272277) (lf 15101272277)) (lf 3457321))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 7526983236581629083676) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 2056240) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 17181573200) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 1008913529116033048) (lf 42334217805837) (lf 42334217805837)) (node (lf 15771984011) (lf 7822284265248361283614) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162635) (lf 138004682096688) (lf 59928820162635) (lf 59928820162635)) (lf 17181819088)) (node (node (lf 86321931657363) (lf 1008898681950724136) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466515) (lf 7822338317239982850094) (lf 1466515) (lf 1466515)) (node (lf 12544182333624451366932) (lf 140754334679156) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3285391)) (node (node (lf 84122774184073) (lf 1008922871206674499) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 137998105378828) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 134150351650836) (lf 1826971) (lf 1826971)) (lf 3424565))) (node (node (node (lf 1006706695) (lf 3178869) (lf 1006706695) (lf 1006706695)) (node (lf 96218610196615) (lf 7895981168451274506268) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 2056296) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 140748628820006) (lf 7986798631) (lf 7986798631))) (node (node (lf 122891) (lf 864780749122306076) (lf 122891) (lf 122891)) (node (lf 130303739125925) (lf 6641611585233067819048) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 1130512371275055172) (lf 130306960629901) (lf 130306960629901)) (lf 16443547829)) (node (node (lf 7822122132367603810436) (lf 810743593928343587) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 8265060184905422045248) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 135249057988616) (lf 48934106488855) (lf 48934106488855)) (lf 3490065)) (node (node (lf 221203) (lf 6346391613663047041048) (lf 221203) (lf 221203)) (node (lf 352283) (lf 882790748645785614) (lf 352283) (lf 352283)) (node (lf 14967038111) (lf 972859988790083606) (lf 14967038111) (lf 14967038111)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 7822338307344378200092) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295801989) (lf 891802896575283236) (lf 14295801989) (lf 14295801989)) (node (lf 7315742763) (lf 140751447654448) (lf 7315742763) (lf 7315742763))) (node (node (lf 3288457229) (lf 783715955963707422) (lf 3288457229) (lf 3288457229)) (node (lf 61026049777679) (lf 8265060171711282511912) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504246260973486094) (lf 138001997692998) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 17249001689)) (node (node (lf 10268893331) (lf 918833285130780707) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 1130480481410842632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 114358605185036) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 990895282651873420) (lf 6420241640352802766872) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 738675560972320788) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 114360350015526) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359055))))) (node (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 1288063580369010702) (lf 7895981166252251250712) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4094074925) (lf 882790749048438804) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 12348489776) (lf 876647) (lf 876647))) (node (node (lf 2751537159) (lf 3408255) (lf 2751537159) (lf 2751537159)) (node (lf 31338833158153) (lf 8265105201110486532124) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 1130504672680280102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742797) (lf 140753461166128) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288440841) (lf 878307491057238046) (lf 3288440841) (lf 3288440841)) (node (lf 131403384971431) (lf 7084333445201925619756) (lf 131403384971431) (lf 131403384971431)) (node (lf 663629) (lf 140754334302278) (lf 663629) (lf 663629)) (lf 16443449529)) (node (node (lf 10268893319) (lf 1008905279020367907) (lf 10268893319) (lf 10268893319)) (node (lf 12416606375) (lf 1130494775062216712) (lf 12416606375) (lf 12416606375)) (node (lf 1549287205854937112) (lf 1153040261258608652) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3473695))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 7822338305145354944536) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 137998776467478) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 118760409858116) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 878297595049787416) (lf 13624270987) (lf 13624270987)) (node (lf 92919873962120) (lf 7084333437505344225310) (lf 92919873962120) (lf 92919873962120)) (node (lf 972891882010476680) (lf 138001863180336) (lf 972891882010476680) (lf 972891882010476680)) (lf 7449927727)) (node (node (lf 1220629) (lf 864783491727163427) (lf 1220629) (lf 1220629)) (node (lf 3288703017) (lf 8265096202707324796972) (lf 3288703017) (lf 3288703017)) (node (lf 16309182611) (lf 130852286480488) (lf 16309182611) (lf 16309182611)) (lf 25636552814)) (node (node (lf 48929945346057) (lf 1008911876090257472) (lf 48929945346057) (lf 48929945346057)) (node (lf 1405154423310975000) (lf 10403020812) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272217) (lf 1153035863346249742) (lf 15101272217) (lf 15101272217)) (lf 3506477))) (node (node (node (lf 9463472261) (lf 3260777) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 6641584557038233780252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187618913452080) (lf 16845930564) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547845) (lf 17181638744) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 756690503801831452) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 8265060166213724373022) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1130512370469748792) (lf 44535388872717) (lf 44535388872717)) (lf 9224480056519836713138)) (node (node (lf 86321931657349) (lf 878300894926897196) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638579221) (lf 8265105211006091182126) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 81372987424776) (lf 134704470204565) (lf 134704470204565)) (lf 3449251)) (node (node (lf 119309428007061) (lf 5829873772398985314328) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526441) (lf 698139315632504846) (lf 12953526441) (lf 12953526441)) (node (lf 1663131) (lf 972858889278455828) (lf 1663131) (lf 1663131)) (lf 3391803))) (node (node (node (lf 2617368583) (lf 3211639) (lf 2617368583) (lf 2617368583)) (node (lf 15503581351) (lf 7822203199355556839452) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 16846323828) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 101162049536048) (lf 16577781959) (lf 16577781959))) (node (node (lf 385039) (lf 954852741669879836) (lf 385039) (lf 385039)) (node (lf 846771849111306380) (lf 8264925063722461151272) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 972885282054144068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986798679)) (node (node (lf 1237015) (lf 918829986595848227) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 8265105227498765598796) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 828737101985349640) (lf 65426780905495) (lf 65426780905495)) (lf 3162391)) (node (node (lf 1269899) (lf 7822131139562495524888) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 1130517865209397262) (lf 1548443) (lf 1548443)) (node (lf 23623114832) (lf 11006246948) (lf 23623114832) (lf 23623114832)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 999886538786652302) (lf 7527055291976643887128) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499757) (lf 137998642249748) (lf 499757) (lf 499757)) (node (lf 942147) (lf 14496235568) (lf 942147) (lf 942147))) (node (node (lf 10268778631) (lf 3539327) (lf 10268778631) (lf 10268778631)) (node (lf 57728186064937) (lf 7084306415907579953182) (lf 57728186064937) (lf 57728186064937)) (node (lf 1035945575395639430) (lf 936839992360697894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315497005) (lf 7969885260326791331908) (lf 7315497005) (lf 7315497005))) (node (node (lf 1225005487863463944) (lf 954852741804097566) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 855780147877691534) (lf 8264925065921484406828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712333) (lf 1071971070926241872) (lf 1712333) (lf 1712333)) (lf 135256306548920)) (node (node (lf 118208171532435) (lf 918839882200645667) (lf 118208171532435) (lf 118208171532435)) (node (lf 16577257623) (lf 1130512367248523272) (lf 16577257623) (lf 16577257623)) (node (lf 14564384981) (lf 91268994875406) (lf 14564384981) (lf 14564384981)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 8265096191712208519192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 1130538756467507222) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 114362497499206) (lf 7852597349) (lf 7852597349))) (node (node (lf 5167489035) (lf 864774695835664408) (lf 5167489035) (lf 5167489035)) (node (lf 3154485291) (lf 8264925058224903012382) (lf 3154485291) (lf 3154485291)) (node (lf 118761216049288) (lf 138002668585008) (lf 118761216049288) (lf 118761216049288)) (lf 131407344877742)) (node (node (lf 29139004497941) (lf 918841537642201128) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 7822230230848925761582) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 17181925480) (lf 46734814781461) (lf 46734814781461)) (lf 210014640652350)) (node (node (lf 48932092846101) (lf 954875284275494988) (lf 48932092846101) (lf 48932092846101)) (node (lf 1515701) (lf 137998104920076) (lf 1515701) (lf 1515701)) (node (lf 1810643) (lf 9932505108) (lf 1810643) (lf 1810643)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 7895963154052764991516) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 13959299099) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 135255903092846) (lf 7449944167) (lf 7449944167))) (node (node (lf 918820095354028164) (lf 783715955829489692) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 59926403915789) (lf 6420241649148895789096) (lf 59926403915789) (lf 59926403915789)) (node (lf 12248998395249496195084) (lf 1130533261190987832) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7852564565)) (node (node (lf 117108257235077) (lf 878307491996762156) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412501) (lf 8265006135112823734324) (lf 64324987412501) (lf 64324987412501)) (node (lf 9002984002601856041108) (lf 91268592222216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178761)) (node (node (lf 972878684850667668) (lf 6641530511643681980440) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499763) (lf 738675560569667598) (lf 499763) (lf 499763)) (node (lf 15101304989) (lf 10066722838) (lf 15101304989) (lf 15101304989)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 7527082315773431414812) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940565911115702338) (lf 2097307) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 197919140266084) (lf 140750642249776) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 783713206178758790) (lf 963877533110681628) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062952877763625100) (lf 7896017203845363302440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449747527) (lf 1130534361507938372) (lf 7449747527) (lf 7449747527)) (lf 16577781975)) (node (node (lf 47830433718279) (lf 1008901984982138926) (lf 47830433718279) (lf 47830433718279)) (node (lf 101716973625493) (lf 137998775836694) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 78074720927756) (lf 135804250415303) (lf 135804250415303)) (lf 3375385)) (node (node (lf 1279055281468424212) (lf 6420223625954293252120) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 2056383) (lf 137998239596558) (lf 2056383) (lf 2056383)) (node (lf 141302345490641) (lf 11006705700) (lf 141302345490641) (lf 141302345490641)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 7084360455804573614104) (lf 1335331) (lf 1335331)) (node (lf 12953559197) (lf 140754333892628) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 16375513136) (lf 1876131) (lf 1876131))) (node (node (lf 11342520453) (lf 702645109250031640) (lf 11342520453) (lf 11342520453)) (node (lf 89464347826477860678582280) (lf 6420241643651337650206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14564335815) (lf 137999850209318) (lf 14564335815) (lf 14564335815)) (node (lf 130307900154029) (lf 8781623064364780814404) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023082331209736) (lf 1008893184392585246) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1071961176664227982) (lf 7896017206044386557996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 140754334384208) (lf 5839167571) (lf 5839167571)) (lf 2056427)) (node (node (lf 14429708439) (lf 954868679756480547) (lf 14429708439) (lf 14429708439)) (node (lf 1107986675349635222) (lf 1130533257969762312) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384921) (lf 130851414065166) (lf 14564384921) (lf 14564384921)) (lf 3211559))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 6420178592157042720796) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 16845684774) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 13959495760) (lf 7315693637) (lf 7315693637))) (node (node (lf 3020136461) (lf 954852741401444376) (lf 3020136461) (lf 3020136461)) (node (lf 15772000427) (lf 7896017198347805163550) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 16845176880) (lf 13758980235) (lf 13758980235)) (lf 17248919761)) (node (node (lf 46732801187861) (lf 963862690173468712) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482931) (lf 7822284274044454305838) (lf 1482931) (lf 1482931)) (node (lf 64327403610133) (lf 1130537662861443182) (lf 64327403610133) (lf 64327403610133)) (lf 3162371)) (node (node (lf 10330573028832560988180) (lf 1008918479804039244) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416524441) (lf 1130517865075179532) (lf 12416524441) (lf 12416524441)) (node (lf 1827027) (lf 118757188632596) (lf 1827027) (lf 1827027)) (lf 3195187))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 7084324429206577840156) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1597507) (lf 14496784472) (lf 1597507) (lf 1597507)) (node (lf 7986864231) (lf 828752495148138532) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828892453707908) (lf 810733699330375708) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90673421238059478307651596) (lf 7822194198753371848744) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 140754334187576) (lf 114912724033677) (lf 114912724033677)) (lf 16443662549)) (node (node (lf 117110136348821) (lf 1008900885470511148) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987297813) (lf 8265105214304626065460) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 118756383326216) (lf 48934106587207) (lf 48934106587207)) (lf 3375377)) (node (node (lf 1269787) (lf 7895909108658213191704) (lf 1269787) (lf 1269787)) (node (lf 516123) (lf 85221681004558) (lf 516123) (lf 516123)) (node (lf 1008927826794610844) (lf 828744798566744086) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663433) (lf 7822284264148849655836) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295867589) (lf 137999715532836) (lf 14295867589) (lf 14295867589)) (node (lf 197919140266024) (lf 140750776483888) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 95668115988614) (lf 756694358199435294) (lf 95668115988614) (lf 95668115988614)) (node (lf 61026184060967) (lf 7896071247040891846696) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449698319) (lf 936857584546742342) (lf 7449698319) (lf 7449698319)) (lf 17249001717)) (node (node (lf 10256777027746147745798) (lf 864790095440904244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702859460773) (lf 138001863180315) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 9395634188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391773)) (node (node (lf 846763051944411276) (lf 7822176175558769311768) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056363) (lf 1130538755930636302) (lf 2056363) (lf 2056363)) (node (lf 141302345441489) (lf 17181212708) (lf 141302345441489) (lf 141302345441489)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 7527136356769936703512) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 137998776008726) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 118759604551736) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 756694357796782104) (lf 2885787659) (lf 2885787659)) (node (lf 101716168335497) (lf 7822194193255813709854) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027366537) (lf 140754334040102) (lf 14027366537) (lf 14027366537)) (lf 1067481769849749676)) (node (node (lf 10134659219) (lf 783718705078321192) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 7896071249239915102252) (lf 35737416622121) (lf 35737416622121)) (node (lf 16309199059) (lf 1130537661385048152) (lf 16309199059) (lf 16309199059)) (lf 25502318652)) (node (node (lf 13745439023113) (lf 963875879145439267) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542185) (lf 140754333794312) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777877) (lf 1153012773601722382) (lf 1777877) (lf 1777877)) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3342691) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 7895918118056491204636) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 12349300792) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 14496366680) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 734173611149213724) (lf 95118293049483) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 7896071241543333707806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 138005084799024) (lf 59928551710789) (lf 59928551710789)) (lf 17181802704)) (node (node (lf 99516071190675) (lf 1008913530189774888) (lf 99516071190675) (lf 99516071190675)) (node (lf 1990835) (lf 7896125293534955274286) (lf 1990835) (lf 1990835)) (node (lf 12544308436063486623764) (lf 76974940848136) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3293443)) (node (node (lf 119307280507029) (lf 1008922877850550356) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526453) (lf 1130533258238197772) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 135249863294996) (lf 1728715) (lf 1728715)) (lf 3178809))) (node (node (node (lf 1543577607) (lf 3195253) (lf 1543577607) (lf 1543577607)) (node (lf 127005338443943) (lf 8264916049926136627228) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 15838961772) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 9002839861568947552294) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080497671) (lf 864776894858919964) (lf 2080497671) (lf 2080497671)) (node (lf 103915460010125) (lf 7084333443002902364200) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 936856480001851419) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443416757)) (node (node (lf 7822230220957885309074) (lf 878300895061114926) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025196665124454420) (lf 7896161332227578953792) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254295) (lf 17180983304) (lf 65426915254295) (lf 65426915254295)) (lf 3522833)) (node (node (lf 221195) (lf 6420178589958019465240) (lf 221195) (lf 221195)) (node (lf 11584834534455200006170) (lf 1130511268139532302) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843297) (lf 1107967979624464406) (lf 1843297) (lf 1843297)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 7896125283639350624284) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 90170356203556) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960523) (lf 118754235842608) (lf 7449960523) (lf 7449960523))) (node (node (lf 5435940877) (lf 878297595452440606) (lf 5435940877) (lf 5435940877)) (node (lf 91276186993368266130636814) (lf 7896161319033439420456) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1504262754050588686) (lf 1130533262130511942) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 17249001657)) (node (node (lf 118207768879251) (lf 918833290969448500) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 1130484879457419272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 9396092940) (lf 53332287348821) (lf 53332287348821)) (lf 3522845)) (node (node (lf 8117414155484147122316) (lf 6641602569237720039448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 1130494775867523092) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564909264) (lf 118758396592166) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3408207))))))
set_option maxRecDepth 524288 in
private def p30451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc3c14fe385760fea434c8690fbd3f8601c857a8cbb086c32e82569fbf086c32f82569fbb116c32d855b090d3f6e42086729097212c3cd4fd9904a1e627ebc7ed1fa73f4c3374fd58c5a19d27e9c82510913f463f388409f9f0bdc12a457b88b218ec29984748af315e42db857a9f9b164428e85769f9714d423a400380be05dc001808a90971f3442586709f93196c2b384869f8f3e9c03187539092022c1ccc8250ea50e5e1cb83eb07313f160238f8e9f87086c13e82571ede19da3a7c21b04f609543a7808a8ed721643b54385847205641c0c38507c60e027e0c1db08561cac75c82049f7f06142ee85769f7b052c2e9854c9f5f14347d74fbb880a103c5884e53808e026c00e80d09bef394c6fb83571b813ee66a38d5b06ae35327dbc22100a209127dac42308a93ece08f815a9f63144c2d28f9a9f5f172c2cd85fa9f5b00940608ed89f5702ec7a9868f05ae3ea643e87a590b61e923d4c7db0f513e9e32986749f4b0abc1804fa38c9609327d0c0a101993e7e21983909f3b047c0cd4f9b8e6217fa769ced306013e6608f81609f2f0f1c7cac733010d3e4e05080f29f2302840774f8f814203427c6c1451f113e2e2178f2e8c030f1c04345ff8c0216b42ff47cb87be1f6c3e54f898ba6111a7c3c2e905de0ad406741fd83c207f27c2c0a1019d3e0e0f381e1019d3e063f4885f90e6217a7bfc0a101e13df611282b5005d3dee217844a9ef3116c036848690c721644314f77866e0fea7bac2230cca18a23a7ced50e9d0a7e14f866500e609a2434c8730ea11ece43487b29ee719cc7b8c2551edf3b544204f6d803e00940784f6b85660c3a7b4c53b10ef21ec404c86f10111b1631487150d8a172221fc421087d1d1643b87451ecf20a42f24f65880a1c72239c45908e51f9e43887e69ec73d8c7b28e0104da37ba7b2c28504f237927b1cde71c2209cc6fc422f843208ba7b0c4590c6211ca3dfc6310ce91e561d3879510e21efa7afc2b3014a03ba7aecf5d021603f46ca4f5d9ade04146be4f5b823e057206bc4b3099d034e069801501ad3b5e21a8ed688ab11542f24f598ba211dc2704f5783b6109c07482069eab143c35f4f4588423d127a9c40f0d1e1c827a8c4051e2b179c22ac443042320bc41887d683df078c108416583b2179429b81ee82bf057c00b816488a70884025864906e20a84125408788aa0f84229407f80fe021a3b9c5e70ae31cb4247c883104d11c6437877281ef002c0008f14810f118c2b88667091d001e0318107000e382a02dc633045d002635489ee800f041c02f8dcf000e041c030805d00b636446fc8e15061a0022003c1070212001c70640098cd6118c07b8197091d001e2318107010e0214030805b1bf219ac24b848f1c22383c2aa84910c9e38240048471000e379c29485331b5e385c08f805506f2062c0b04f4f8c9e19da238c00b000211c27a6c33f07f53d2e36f870e9e930cdc1c94f4780ae05827a2c4050885205e3c787c08e7b1cf440b85868f8721643e14f4388c2088402c802e9e833c4c33a4f3f85660b9a5f9cbf517e61722789c78f108504e641287e2800f14d4003800102711e3e439878e902b04841fd4793823e1d8e02a837902c1002632786310012000478986750176212c11787438e861e4a054c1e7015111c631886751e1e11d209cc58708e2205443980b90ec604e278ac5871e2a11d279ec859102d3cee331866b06213cd67868bd68e9b1e2c2f3874d10651e0679a87809e731a8418a4ed189fa1d243c348019da22002755c5cf1d553cde20e81fa9e6b22144134f3382aa05140174f318282053c0174f2f85660c520fdc5d303f53cb62e8854a9e57118c2474f2988c619ac2474f27882e1142789c64f1e253c962d48e9e9e37078478d47fd910a1ff23b2c8590ec9214643488509e4721cc3ef4f21904e2036442880c9e3f1ddc41447498e9220023d1c8790f453c7675f88288e8f1d1c4084f1b882e07f278cc7e3104a1e4278bc4151ded11c6005800108e2161c78ac7df10e62052756c5d51d593c4e00580010c6211cc788c6751e1f1f7c43988429e1b078c0f380f09e171ef4437887a9e130acc1884f078efa21fa782c0ab0d0a3bda781c0891aa13c0644188749dff10542254efd87360fc418c4efb818e07f277cc225044e0fea77bc2b305d93bd676f84409de71f443bbc8790eed3bc676f843e8ebb1f5c089874b8e961d72777c2331ddb1064173421381da084a3ddc8790f753bae23284670b913ba628b856c9dcf049c364854c9dcb0cdc771c2b308320fea770c1d903dd3b7e75f87d09dbb106c76dc149088d3b660fe81f90836058276bc1e30306084276ac8710f2920d60718d9081eb03d400e80f68fb31d343ec47b18e9a1ec239cc739106a1842769cec70e593b4642d888a9d9f0edc766c08d1d97061c0e94ec986023b1e44587af90b61eba3d5c8850f553b1608f802e9d87078c1094ec18a3a153275fc87910ed3af63e78ebb910a1e0275cc88d0f1320c43c44883910a220a75bc0ab05d93ad6209844a9d6710641744eb18c22210443888349d5f220c44287ce9d5b07840658eab883a07f23bec74b0ef93aa60ec80b703e23a9e0898ea58eee21e43ac41fb83c2052c0fd444783c207ea222c447079a1112751c1d9080607ba750c1db0846081274fc09903a9) (ReplayFast.packedGroup 6 0x432602a8244a18f10ac104872b218b059c3718394a187096c18750c18e9213f285fc5cf03f9418e0de8f9c902f012c124463d8c7a0d4c40b41bf823e06fc02790629d8b01dc7624007800e022a7e5c65520b521a601a900310d23f2a31dc5390c7542f601c8fc6907b01e441e50bb8caa19d285cc6550f7d42de20b844aa16b3b5480247a18f8a1e8416b50118c7e4042859c5dd1d8542c6325805920e542be02a864906f2092a856c80f0ad1424e3199092a157192c02c8482a15300e4045502587324092853c6331ff5429608f836f02c1428e318847508e6145c850c4d10fee1f1a7e7c6591f9d427e1b7824a8c7b0d4c31e509d8c7e11ca31ec63d0461426e25a8682a1330cdc1ca4817902e0e9a84bc53520e941e6335826886d70dac83c4f119e2211ca84ac06f0142415a849c03d058e08ba848c0692009423e40487c8a11b1924125508b866e10cc1ca50898b5a15da843c6130491421620c8ef6a10705fc092508182fa3df283fc53508e941f636f854ea0f70a1483a507985be091283bc65520b941d631f822f1e3211d27a0cf4100b541ce134824b060e0922838c64b049541be1f682eca0db192c124506ba002157439ec73d0fd541a603881c10135419e0258244a0cb18cc7a050638a8a0582830c14920bf106c2ea8446a0bb0114319867310863c8c3c78473045e12ec1608fc4a0b718cc33a5011808a11d41188529202121ce32a887289d3195413f825489c7138c2d884e8a0b33b547ef50578cbe01b476a8fed04a9415634e86ba907b0c3441e5053805e0634077505190f221aa827c435072941364218f230a0e3d82819c631206540060359000a0970a3c4fc50498766112a823c5e5208b1e7c4145043866e0dea820c2bb0c5140fe2a384828147028c15f503d8862114281dc4c51ec140e63168fd6a06f1ddc75150358c5a19ba819c7e310d540c63dc8774a05f10bc227502d8cc63caa815c8410f7d21ce439886ea0533c8c813c8430ced409642486768cf33b5433c50238c5e19d2435c03f10d518ee31d8474a0433c3c237501f8c620c2a807c6fd0d7d3f4620b84469f933f4433b4fab867a04927b8c5d503f13dbe2a585bf09c13bf63c585aa9df70eec1cb4679908219de33c86030ced3b66420866e9d5312dc054488588663bf243ccf0f0f7d21ce7b787be90e31efc318804310863c8c23a486f80ce0bd432a825490d7131c7b0485b8c5e19e242cc433072520fe2ed8ec2907b1994134483b8c623e9a3b2c76500211d3e030874e9073078476c4831881a3aa2185c655061520be316900e904b19547b8465d8caa19723cac0610f29208e2078faa9043116c7e4405b8432016a06bc50501ad081e0ed82068fb7175477d4231843208c20f8c1d903e107ae0ec81ea83db07640f6446f88b211ba104c1db041108160ed82048407076c101425984360962128c21b04a1121e22d848684ab086c12a42538436094a109c43704251e2e3ed878a8eff1f6c3bf475f8fb61d7a3dbc8310f6d1fe6418882e8f9b20c43fc42b18f9a0ac23a0c7cd0e811ed63e687b48eab1f343aa473f904a1cfa3f6c8250fd91fde42d87f68f3b216c3ce475b90b61d6a3dec86f0f791e7e43c879e8ec321e43b0411d90f204723f9c8790fe51ee644287b88e77216439d481f90b221aa19ac87306691cde43887368c2320fc308481d907a184240dc83b0c21206641c86108b57208c2d547c9903a16aa3e3c81f0b551ee640c85aa8f6f20842d5479f903616aa1efc7c907bd1d863e383de866b1edc19a473b8f720cd2158c79f056104763b0811c80231cec00847378e6e004239fc73f00211d063a080109fe307847f84fdf80da3f7a7d1c2211f453bfe2178efe9d570784755412583ca0492363c7150d8d0afe11282be84d3088c13441f783c207da0fcc1e103f107fe0f081fe849b0884126424b8442092a123c221048d092611082488907118424146838e2e1a0a122c2210489083e0f1820e842b078c10a420d83c6083280ec4110e3d406e1f883ed072540660bd802ea02f174c0b042578caa086c425825685df18c43f18f7285d70bac1f282eea02b1bcc387501380ea3caa7b9c0431f953b960ad802501990c2e13c8f72860f10cc772429f84460a7c183830b1fa540461a181608f371f343cd500f851e19ca7e9c38707f53dc613c821b1e9e0bdc7b84f7384360bdc7b947e39fa61f8a806c62f0cdd204602187bf1e1e3f2a2b6c5ab102215b232ec27d10961972805c09b201300540794fad8baa3eb2803c829100f21e44034fcb88b218c47e5500188b640027e1c6551f853ca60408f2888eb116423a50058436095a801c035035a022a800c55d090d3f3e10d8fce90232044437881c9fff01ec7954ffd8c623fee32786729ff318bc7d3486d9e1e3e9a41bc79b0c221f3441f476d8ba21532006c6570cf61ba4433886d10e61f3441b876d0c2200340bb484f90e6213a3cac27b0f2a19727fbc2cb0c6e132c7f747c5910a1f141ef4587835a14dc2c34ff58de60e5a2a9c0490135153e2a785af0aa53f660368fd89fe71bcc2bc4ff18ba607e23b3c7dd06db21c43b3436586da0d941fd4fd99fba3f6432e4fef8cf61a427f6c2f101e53f667ec87ec8fbf21cc3ef857a9fd7018c7ee4fe990e620dc308485d90ba219643888649fcf116401c84749fcb)) (q (ReplayFast.packedGroup 6 0x1d443f4808b020206746258653090e1554786819b178e067c5e440f983ce078c031806100ba322c07c8be09953078406941d783ae32a265dc4bb09b63d846524c758eca317c16082e300b631d263fc1e103ce31fa0ebc06318be07840f38c7f0eca317c0f081e703ae033c06684bb09b60b041718ca51ec231d43f287438e86016a0ebc65301561d940eb81e100a601448d28ca518ea32ec06982c100b61e343c887e70272121c23984b30a0e428a65dc053194a194c3b28c5f09b232b482687be98fb471462f8c7d195232ec0318cf70062336a67bccbb232e467266dc65301561d9462f81d703c2014c0288ca518ea13bc65684d901a60b0402d878d0f221f9c09c8cda98fb317c2e385bd0b6a170c080810d18fa33dc5f98d0f232e004c7864cf78ca61d9462f81e119ee33847c180d30062014c02882c118f618cc7a04cf78ca6018c055876503ae00e47fe884310823c8c3f38cdb890e13d48514c7d8eca317c0f08d0119ee13648cb91d301a600c40288cdb058231f47fe8f1300b5342e6708f8299f70b8c6f54ce189b2136c6704c7f806200e401b8ca518ea136c17180d4986b12ec7b04bed84ca0c3a5ebc6b318bd1d9662f826b186a1d9463f8c3f238202041358c3518fe30fc8e0876500f22f5c1488bed19f613e42788d270d66342a5ebcc350eca09ac63f8c3f238201e46548bd709f213c465d8cb58d6632b263fcc7f196a0a2c63a4c7f85220a0c63f4c35986a2e0a61fc051187d325643186d498e706f404d4c3f8c8a0b8c1244c35987e30d40398c7304d630ec8e08c95237130fe6398c3f04ea30ea639c3bb18e5465e26c8f82992b0b8c8cb45fb8b4a17ea639cc730026011c8e04c73992a31cc135809a98e701cc6398cb52352320a64ac26b0c8a092417191c100e632528e9c05309ae3e0a8e8c3f507ce07840f380cf01a6014417451cf83ca079c1118081005d4736316827f0ce5472e2088720a3933af42205079810241e28d9c38d0aed32568d98c3a8ecb1d94641829119291d9613b827f196904ee3b2813aa38f1f1441351c5a38230ec5d380fd020e2f340378b82a38330ec5d380fd2381470e0368256a3833c345e651bf898e00fc163863f237b08bc78c8472a0cb419484951978096465a8ddc2c71bd5457e09a915ea37330c41408c3ea36f194c82851b584f241428d9cc3504f2316a8c1c055230546c602e849717d146be41e838b0555424e1429092a35b018c24351ab8d023dd28d4c27318e9469e2308463095546963188633194a016463a51a38ca219d28d0c27b0362022a8cfc6190d3d467665484ef1959466e7868bc6a333132c2394c7983ce078c07cc30d01f1306e0d5819f18f20e2c60d4ff780c23f3a42acff710aa04e4239519783ca079c12482210c2a00ba8cac423088131ce8ca828504f231ca8cacc7f04da32528c9c2851e814646036830aa31f05b4101473d8ab61cf47ee424786e2091a8c6c0bd03e1462e12d8699876e0aa2349c6930d3218a28c4cef50e41461e2ee86f3032e15da83ec22504460c3a0acc15920f94616287847b095d06560c78195005d460e1bc8316a303118423284dea2ff0c9c04481169da70abc0738ed2a2fb10d42ee819703dd45ee21a8183041945e62ee8185041d204e27e8749102545de2ee818503dd3b4e18e84290d523b4a8bac435032608328b9d1671e3e17928b8c50922df459c78f85e6a2db1d7c4194489891212928b5c0c703fd45a62df85b90aed0f4610382d98f02179216ac2d907a20b528b3c40d016e07c28b2c57d0a7d458e12d8312a2c309841cb515f8da61c8c43b915d8a2e160429f50cda19a44d218bc64904990c4e18b83ed06253fc60a58ff0a27b106c89e515ba1fe3d4a8acc25b072d455e0a5854aa2ab096c8a9d01b0621454629587b8a29f1f642d5514d8b9e3b72444c8890e55452e35483009d5f3abc39551498e6217f2764c6a91d921cba8a3c0ab03ed4516157831d1045450e2928124a2830f2439a844ea25f44bc43d513f88561cb289ec14903ed44ee3228248a20f049c88350db881a436c369877f110244d279cc0d91e7144e632282469f13105c7c4513784b60c4289ac68f0e4544ce324870ea26312cc268512f901214fa896c2651f3d1a5634d86950c5144ae212872a887f0e7c21f5049885a4122894c40b0da61c7a893c4b30f714496119837aa2470cdc1bf51219dbe1c7a88fc7b710fd44761308390a2373b7c39051198b9e3aac223804f017e04f40174f0b88163c2c38f51178a420492405c77f1015445617386450495444e20891118d0a1c82887c14906fd4436119837ca217105486f51098a3a15d2883c6c906fd44163999100a20701e401751018792021a87fc87f0ff2178287ec42d21f70ed422550f98bb63b5a87bc42d076a113a87ac42b0e56200e75c820681d303a435484ff0ffe200c3a4879f0f16222c10485650e5d43ce25990eca1e31aa439650ef825e3b82785cf0b06b943b6396880109fd43ae1f882e8a1d30fb417450e782ae111a872c3bf010d438e3db888ca1c3202429d50df885e114286ec42f0629435686a84cea1b7101c05e813703d543662ce85cb0bf91ec63d88802a1af1dc40d950d58fee1dea869c6e30e5543463e6887ea19f192412350cd90fa1fdc26847718eee1dc275ac42d07523ad2865c3b5010d) (ReplayFast.packedGroup 6 0x1f12919cebf0e4148c60f283391dc548be208922da44e3b828ffc0ed23fd48ae7a990d1a1a2465a8b5c15322d548a607a8d90a44f3c1c80e522594d62f245a052238a1e4152910cf9100263e3a90fcec30142473a90ec14302a600ba90dcef3088548662e891b8a42f3af4221521588ee138a909cebd040d465e3479196a42314e4438520f8132059c0e8520d8842108c557520b832a07ba904c4b7239d481e3e792059d763d5a23cc4792025480e1f883e507ea4102900c3f107ca0df28ffc0eb005d47f609f802e86770cec36351fb94a2428c4ec51f98b521c3a8fbc339005d47d620c8ee31df20cec31450eb8ba211dc8758548a3e7103c8b38f070e4147c643e87f7226147be2ea81fea3db1f443bb9166a3d7050c01751e986560ca456d474b8e961f5a15fc4b5096e0afa8f2c44723ca07f21c1c1490705410677c904107f5479e1918329161d479602780d0a3c707f4223804f1f1d47867798444a3bf2b6c57e91dd8652208a7aecf5d1aee383407f8d90a3b73d7c7c88eeea3b304246bb51d786760fea8eac46108c612928e9c0e3040d0d8e20c8362a39f07bc761807701e5473675e843ca37b0cac1918ae6a02712bc80984a4a37311dc26f51b1814a0afa8d4c0e5040d469623b91a38b42153a1b1c2e906c60fea8d0c6d510c6206a8cec3231e89466e12d80990551465e05d91318a0e44c23e6c68f0f99463605d8112a2bf0adc84d509d8b3e42728abc7d9088144d680e81270d92153a88cc5a122ad443e3bb8bc8a21b107406582ec904710147a9882311020f543ec8442a20f10d41fd510384662f741bd50ef883621ba875c5bf09bd439e0a8854ea1870ae45f250a3874a381a84ec4770a9d425e314907504ce0e4a83fc6cb1fd141ee364871ea0eb1bb483a47cd81760b5a3d3c7cd0f4d413e19b904ea0eb1bc4314506d8836111a5c1c0991705418e20c823f207f0acc1745011817645fa7d6c6ab0d5a18a27d1c65523993e0e20291889e8301848d04f35808a41ea78cc0151f591d9604087649e27193c81a4f0d8c5e468a693c40b22bd343e28291309a17106c8874033881243ba003c033000d340613e90b899f710648864cf7808a41d2670c04320fd04760ee811c8e77087c39d4335843e0cd2158c21d0561336e206918c997710440f84cb5808a4272123c649048d18ee021863a996301c48314cad881e44d2437c5d321cd0dae028836a904309e4437406b80d620823edc1e10fb5084e0f1821290d3105c0fd46478c8a21a202bc64700ad32a602c906c994b01647d14c8b88563aec4418c8a991f10c48bb4c8b98fa081437181670aed320e0aa81fe98ff21d44408ebb11061f64103913f05f23d1263ec42b0e5531ee20887771d7e3b84883901c98f304c463ac4111dc1317e12d8f9e98b716fc0558551024e07aa625c6ed0de21a4a2fcc5cd0a2217e260dc401065210f2603c41d2231097e12f86ad1e112ee65dd8bb90b9130061f082e88277027401d813a97fb05b41024bf38bca123e247872a97d315fc7744be58866430a2d5c4b30b552f860c1843507212f761f883e304660ba25ebc311062a02848814bd188320f0c11990eb22192f3e2ea81fc979302e40f84bc78ac21e7a5c1c233055521a602882e30499204e01c86311f8e194c3188fa70072210c4208f230fce11d42c091ac8ecb19ac79585dd086a07ba3a8c517102615aa3a1c0370c663f1a274c06109d1171e31887e31fc1170e32282e1049116f6791878f2021015e02b903e81ab07940f380d48b6b11dc2574255909609520cdc63f008a46f202ec05d1706317c8e2804703351366421878f03af011431f822e833707840f380cd01f31a7406740d584420144017405d98b647140418c5f03c2079c07c846303ae01740188039006e00d48e78ce1033603542488cfa80bb075c8e2805d0b6a13648e280f903ae01742da84630b86473c02985bc8b87471407c81d700ba16d40f281e70b7a3d0c2488deb1a1e32b46478633090d16f67868ca502022f722dacc5f19c2004c7c1405d83ae03e48e28c5f00ba004c03d91970e8501760eb805d09b316d45eb8f0d09b116d665a8c5e80bb017431881d701f247143b285b5190632b403085bd009e30044348497196116f68cb8c5e8b6b3c340808bd10b6a121e030830a80bb075c07c8463238a02048e7804f187604048cd805d08c6473c02880810c621d9408085b50b86193c421884910e21e3c1cc8535090e022c78685bc80bb118c8e78051009e020463c85c700ba1d0e65684d982022f9202ec76518be078426c849701a60b043a1805d020221a46584743979e425c5f445c7980204045e345c39ffa16d22dec05d23622f922dac5c70b7a16d42e18f0d17e5121e60d81350461075e0eb8013021a040c79a41d783ae47142438c5f03c2079c08680cd18ea3c6465d44879f0647120ebd1c518be043463f419b98f6301c3228c3f05c609341b782a881f347140418c5f18fa075c07c8031007200dc01a819b0a06121c26d8c44890f07840f380d505c631ec5fe86430906150c256419b9a16317a07cc76518be07840f380f9021a033c8cb80cd03360b0417187e50e8637aa0cdc4bb1ec2338207ccc5f0eca004c027819b195212ec07c8f231ec20434670419b80a2013c0098765058203e43c7805b186103e607c81e503c6))) (q (q (ReplayFast.packedGroup 6 0x1b2429191111d6a26944d4924514f6050c05f802f00e60aaa42bc523049e444475a8b3b04f6107c57c8321086a2b0494c91d28a470ebc8888eb510ae2cec57c83211c0e37e413e8e108677148c37586d9067509ee8fa9111255a26944d4827b04ca099c8319296a3eb4444956827b23ea4a1456051f5a2224ab44d489a504f63c240f191f4a52f4a5c38a87170c514abe2cc8578a55b0efc956528588564a12923c411248d4ab677f827aa5570cdc1c8427b875e09ea94fc0ab253d4aa6440872281f303e417352a78832054c06281f6a4f7026c840804903ed48fe09285b703dd47ee6fc8d9105fa38528edcf9304194206023809a9ebf30ec5c5828f172930ee5c48ca3052632da5e6cf5f1f220bb213dd1111876106413d826108962cec4d289a921022b048ed80e3179a47ea840c4192222112c4d289a903c647ea61dc27b0832112c59d89a915f20c8461e8c3b066e0fec84083950cd209a403c91751b22038c56050819c0e0cdc03e8e1105120a4c6f38d51047a420493d427b8832112c59d88570832112c4d48af9064230f47038c3b1bf209ec19b83911aa201c493d817d247d4a96334807904d14a8e65d8ea5021d4a6694c8786a5434a8413e827b1ab14a8670082931a9d435e20890d71dc10d9e1b383faa01701bc805527b883201c493d809a9d8f10a4763524588221a1434e8723248a2d72763c6a906063b1c397529f8efa32ea93dc23d24f54a763958c7b110d4a6e20c823d02a60dea94cc7af06054a5e183923103ce01748e2802f0d0a03248e8523f88320fec91f814d1ef94a16159830f1e1203643509285040d4a561338310a52710c422551f5a0c61aac3568fad0e2a47d2948c01d019d47ee19b8cfb083208fc36c91faa51b01241c052859d7244fa8fdd0190c5241d41318392a23b064c88e4ee3886e3b8a831c69b20c54446942927d250a47ec888832b127624fc0f083af24e544462029285056647ec0f08419013e4a341ce8425251e110c93987d104423afc888528f917a0e9449f528da50a47ec0f08307075e328a888d11105d14a2e06282e69dd3160477443038d520c0a944c6f3032e0e52942d1fb0832101494282330786215c155822300e64a2444087d9233a25cc19b826319f60dec36c815302861a547be82e8a5130eac19b907b19f54a1620291fb0832027c8de9285084a110c3e887d50fa63afc3ce847110de4a0c943c3af066e101450a8b4501120e9438f86c906fa0dfc1148127052a06cc0dd824f02ce16047fa8b46a50710149415285a37a1014573928388424a06221927f8f9e220c878522d89921c8276cc7391db10c0e0738302a3f747ec195922d24fa24ec49f8a51080a109492387830fa211041ce927303c646a454a5273866e08fc183871524e549f611983ab04b60a92916c337064610648de8a6b04660eac202837d245a0dea8fdc3af066e109404f8419080a110c3e88ebf18f641ec67d91faa4f701241bd5279875e106419b8c7aa4ef101438f52759546474c5875273866e0c1c2198717212d49c636f8151070149be11982eaa4db16a4389526b8d3a0baa934d21b1791499e7f28bc8a4cb02dc6bb52639fca46a2930c23906f5497e11c8380a4bb08a41be523788062f2204fc3c5013d434e037807703993b6e12d8392813f48dc04f90d303c2106c0a48425066e10cc685837b0d92497411c913d20c23b6c06885b305720fea92ec40523d219f292dd157111d122e0c4848b0af149663e78ebb2351495e21191a8a1a748dc04f8405084a0cdc21990d308860ca48f4825b18be0e4c5f081670dc62a8c92acc7d1d720812869c4330f9e1f4475d88830eee434c91e90c598fa431410250d38f9e220c86952538b5e16fc27352518eee0ca4927c7d10885492e11391f6a46f106404f92370656492c0f08149066e10cc1838d0b06f61c5438b8649044208cc49f86291f5a099c784524d883210dc89e8edb017e03142d685b3042648c4017524b884a10642028337249608cc12d8c5f06f606f4151524b88660cdc1598a51248e221c3c190d3152a3ce689f8f39040d48de04f8c3d246d434e21990d2a4933c1c65d52479d7e1ddc65d872101561a14842524590fe1df45e4523798760c1a04fc09f23ce101421284430fa21ddc91b91e7080a109422187d11d7e0cdc922907b1a15491621291e7080a110c3e78ebb23a61f443bb923d23ce101421284430f9e220c19b843521a7060c8698394813f0cdc20c809f0292342c1bd86c9046646f4890c4050e53109433ed1210885027e19b84050e5229ac212809f088646f433e8cfb245b049c364922ca4871bcc2cc8710a0331c5c15b83fa847f106411f86dd06f91ca6210832308320cdc20284430f9e1f4475d888318f61ca492190188e530cdc21a81830e520e5291bcb0f1046459c5a0906114d548d635086baa44b1d2c08a5019840e29020c0c181203119f61198419246e0dec43f8bdd0efa1a74912409f88320b043e892350eee3afc65d8bc9203a1c8404f86350cf948de20c8233246d1ca637186a90e5147be06591eea48729040718a6aa483486c770523f88320fec1bd823d1ef948f65519167148148ee587916714d548e60bd9116a46f0dec1c08bdd0d921a1438e485784660a922c8c5910a3a3ef233ec67d0562215c34852358fa21f3c0ec8c7b065e) (ReplayFast.packedGroup 6 0x48562879214a5cf4b742df8f58a5c71ddc75f8ee1257b0d5480e52a986ae407294ec409026e3b82782c4110eee3afc7824f3988563ce2947c04902b53c1665d8f050e4149ee371912a9b870d5c6e1525f846241c602c9070a47b01bc07951ed802e007c04d51df8db618a28ebc411255232ea861c2ed05d24236028908ca147009c00c80cea057119c23085489eb70144027837a92af040c6a848319eb64a8a411c37f00aa0df23edc315062201e47bf478d8052006c06646798856081213dc42b040d027e1d7809e8463174427385bf0aa1027e4188957065219e420d8231066e1e3496d843703c60bc461e83fb0572027c135825b18be37e4152818d1c2219541298f431daa40ac704409f8f1a078c118843708360ca461e8ef91c0e027c19b92db04f649ec9478d510fb6208c8ef495784620cdc3c6867910624b6c973922b257919e69738831013e255c19492eb04620bc470383a52146096c6fc8e110caa19e412950a38652103c8f68a5092af4b9c53d8831244e1b248b38775110608c43c689a51352027c19b843704f648f412d8c5f0726063437187270d42458c18891d723fd20c604f827b1412428c13d895712b608c419b878d25b64b9c4188c5f23a606348ff90c2a14709ec5048a5f04621e3413d92e716421094202895712b60cdc21b883104b6317c1c9818d0dc644ac94e888707ca1ddc75f8be51dc240748ff81270d92497a418cb2125c6428c56d409f866e4b9c118878d04f63b5c8bd818317c2027c2d680d918be1d945908edd25c620c453d52bd935226943ed8b5ca4ff16a425752658e06353a91eca2524ca2be23c6c3af25da3ad41188433066e09ec3c6825b18be0e4c93f8aa315820ca491e8e1b0de6106c37b82a919620dfa93fc2310866096c888478d9d6a08c4219833704f64b8c91e81e1083649fc5518ac113d62a54207925d074a208c3e88c410f463afc1fd82ad0f1949fe1188337086609ec97192ef081e106c13d92e3046210cc19b9111218a09943e7927b24ba49fc6a8523da5e22a8c560923d081e4af2978d2ef218a103c3ba87cf22ce497453d526581124b8c7038d51074a49849328a7aa5df2c842028423088643143e752ed9d6a027c560809f134a26a41188433066e4bb453d81e10836342c7f192caa5db027c215827b1642498c8b352eb881e28944ec91eda3da4972974d2611aa14b9e11884131ef5477e8ef808914554b9615c80c11d514b8e8f492d7a5ae2c82970c6a101b20c4a96fc58d0a3a4b7623b8f2ca5b7064c89650c3a18600ba96cd22b16b94b5e1938af88487054c1218380a5ab2d748688caca5a7496c39652d1844a088c18852cf84ca44b403b8312900744fc2158802a0fb03c483e52a386f64afc1244831816e4a8c41880830a064b362d484aca5970cdc36e86d9212d3f8e38b8fe2a59314742c692c78ba211dc2a452c58a061aea960c193031a00ba8ebc2392401356638a91d69a9f013c028838084630ebc11842739ab2353c1398d4ca513004c07952878b7a210a940c015013549fe512808915f149868408047003a03328b5c5d5083645aa91dd27f087947ae39086851ea9474e20d815324c13d16200844285ff0bfc0b3824f07211f6e877841b03c2175483087db1e3247ac83647298d92049c8ae423184623b4c3944ebd886a4a224d9c9b3136e00ba437c6df0ba64a02394c23104f610a491d873323ce3d1459042319d7a48ec118841b04f625bc4b98b0f081e0cdc39991e716761ca4437809f10461094221837f16821f443ea87d302a6050c2ea8ebf0f3a11c439092870d0a2b9c88e802f018212dc760c50f09c93af6118827b2582479c962920d1d7a3b0415783370802110c3e88ebf0f461f3c75d882323a61e3620d8ac70baa1c7c0fe86c901561e32760d20d0802110c3e78ebb1d814b16960827b16764b0e7698b20a5831ccc91d50c588563aec44190c4a57f0dec324837e9e8b49fc7a2527582a60e0402881f6a23b10d488e5107866e441a394c27b0d921ca21efc3df23a548ee13d80871c36479e8f3923b16753af6590840524ba3af493a472996762c3c8f384010e514636283918ca503055c18043df8f120f7a16ac0bb0d1e0b520d9c78508e206ca15fc2bf07f548ee191831d164108c61188a6b04f63b4c52f4231846248ec13d91e70842100c940523b84f6479c201923b257b1ddc3e8925d884a110a760d1a9155d08c613d83431f2a2cec5908411016e459c07382308f1b497416843018b1e3b0216bc06f013508c621482af063a1dd43bd87ab0eb61e9418082ff021e0b5c16886a700c209c431c8037046242d43c652bb855e452e21480e722954ae62e884dea56f1de423881b49f53103c6568fa90f994ad63be888ca44f489c8b352a98efe4aa2952c33725564a941ca52b38b8216cc2a552a1a542354c6fd827f1c414ab628392aca5633bcc2204f87809e3e1a956c0e702251dc63b881baa52342040239290a533100c94bc1311dc14a2e0378073061d49560c3912ca37b46f457c8321167543a6874844ca48b04c48ae4483890642ac02982e6a3eb106411e928a889f10c4227511188560cdc1c992ab0a471b8c0b3925483db02e40f6427b84f610cc2914eef8b7202fc054485788222f22291c27b0a460e2420c827b07d6215c119837b07da3bbc02782e919f6)) (q (ReplayFast.packedGroup 6 0x8be164822e80cf019c13c82f504a94f967eb9000a05f1ccc1df902ea7c7105c0fb53e18ab6196c37442558caa0952145c273051609fc6f253df88463c529eec0e50a124e129edc7d10fae05963bb8ebf0ff2059480e53d9826231d478f93d6a11b00e431b84748ea70dc4846429380720a4c32987530f7d3de632f8f7890ab132c01f8854a7af15fc2f24eaf884a3abc92e53d58ba2139a9c8d39122553c06780912aa7a7172c2a453d18b7e16c42a453cf8ba21522874c41521d14f368ae9007a00e178a905c431241549b61e4873324d94bbe9778444a797101421285e7104e20a441988831d7e1f64895871f08821b8c364839d0e1d4dee9bd822b1bd544be89486d3225d4f262048ee0a5eb10a45f9523990ce1ba288cc5d32231466e1db919a8e870a2c3a1487384f221ca78cc1e11e3143c61db92f4889f105c2274527828248e21fac42921e10d061a0852687cf0fd402e868507ce0bb25ebd2d117ad03a621580e8a0a701dc82952b188064ac263fc42118fd15c62b885e4a78f103c38f53c5881a07c29e1c18b1fe54ad695a8ea2a7830f841ca53bf9ea6295a9dec38f0e1d48ce2029232a4e30f1493852b1a56207c27f2cfe51d450ce609f83389e0f3c1c7a953bb88462ff27cec07d1f393ade63d8cbb07e23ada900c05724014ee600e801301994e3633586289a831dd43bb8ebb1052081c08285e692af10ac3b9468392ae4e346a0810d1b290af615e8682a76f100c78a5391a7222232247c48f0bcd4ed62658d7ca72708849c953b3a15612a29d8c27f190930ee2128772851b0a3461d51079a9e3e12052c0a507f53d7e0f19106851b3d7c146829119992486495832312414ebe90e8446a75b100c0f85393844a0ba2732ce6506564e4a92ec40524b94eae322869ea753353c7c753a78d0a017219cc52506714e969d28a570646294a9d2c329063a298a9d1d3a31442160c5af53a38b0a15fc511539992360ca449451d9a73247629d0c41b24960dfc1be822124394e7e2ea84dea73b10148ca4e9f8782054474f494386460ca44a142a384420a8a3a6c74d04054e6e34286baa107185c311869e902f191440b43398672420a8cfc613233d4e364ab8101020a35528fec04f23f90a8e11182a29adf456c52b4109821235bc6be80fb1aa935be07f81031a7d04266ca8d6f021235024abcd9112ae383216cc2d904094e1e9c3938ca7334e646be81071aa94e66085810d1a7d476670691d91aa14e5e0c285970ae94e5603b807925554e4e1948a8884df09bc6f3538b863a2ce26e2cdc5271547de20d81e11df247dc1fd4e0385f20bd470153918ff2179a9c7cedf08894e3654d831d154d4e2e9c58321063a2b4a9c5cb07064e2b7a33ec4050cf94e269c4832306562a2a9c4caa706422a3a9c3c32906462a5a9c2c4230bce1e041034e65951e0c9c54d48fb921a3d4c47d4dc788460f426b4cd671ad206ac6e349ef86460cac4f74dc586520c8c1958ace9acf39946b381ad1b894e0e9128444a7030c8c19489fca6ff103c58350cd8d1e103c866537d94023d4c50f4f3991063aec15984331e71477e36b91dea6f732a489c8fb709c54cce20887771d7e32ec39080ab26654de60c38265072d4dde92c8c1aa6eb3edc86481f6a6e7052c0ff53718ba607f29b7c64504994db62e9854aa6d703140a381f6a50301bc94080f0a51300549445369802a004c07853678096026a9b2c02701e14d160739344a6c708ac57c53558baa051c9aa52f582fa4bd29b0c1cb03a6168c0b1520b8bba482a9afc047039547be20e91eea6bb3ab45a94c838ba610740628c82a6b7105487b5319825e4c62976c43325d94d6686791391f6e32948648230836706cc1024e5d8456379a17ec2fd1cb94d5e1f181fca6ab031c0fc535387fe100458c5351867a4d029a7c183039d20de10d883704a54d3620287208ddf1b2438546eb8dd61bbc34a46c58cce1b12904c5b924114d2e09a915ca6934c7c43a5347855e101c3b0503d882e40f2886c69d22194d16354930ca687102c39153418772317a99fc015004a0582291c43304b610ac62f852307251c7638e87a30ec20d3416951e1874247840195267a4ce46a283ec027004241f299ec6a1264d3a7e2d08e9ea677096c1db8be0a5534aa47705339846e0baa99bc237054903be013802101dd4cd6012801f01e54cce34282eaa663013c0ad532f8eea4cb675d92f0a65710ac92c5329867e0e4a942c25b08664a12993c25b08663c22363c42525a5149e29386c6a64b35e470e810b1c0d4c8e447872c9b4f369c73e81011ad94c860128017019d4c7e75d88831e713c2e36981351e154c7635087268b6b167c2da5269880649a298dcee1203a049c97d5319826a2a1298bd29d1e0e44a21afc35f04520ba2447c411111d4c561d092b100654c4e7838856911f221c4479311a5c6455a987c22104460a92986c4b30a0e13fa985c23501920baa984c047019d4c1e19e839488a3105422852efa5de1f3a3aec75d08894c1637183b90725463e072918ea6070f8c1ca530181b24bfe21a90b2a5fb0d2c16852f9a5f22f9297dc6c906014be61f88c5ea2971eb48a552f783064562772c04f1dc94b8e20892e2a5eb0cf462f52f387b20d1416852f1885646a2977cebb04f54bb675d8883218a0fc479c52eb8de6062c7fa9079255d) (ReplayFast.packedGroup 6 0x3f9c0358529214a30620dbc1ab0cba144c0db87091a5d06de01c80630e0e0e7432d8503006a18c433788431082212479187e707323f9c239806b235a12cc2b0871921521cdc31d8b6d0f721dbc0db473796f230543dc8135104e178c392c09f15e11c6614887190c7632fa38cc291180519763848cf489a31f8c31d42938c6219141c581bf173634cc64e8fe71e1e3e8a0dfc6310d8219bc4218f2327fa11d423781bf172d06ae62c81ab18b9077e27a87b883572ddc0d584a3051906ae318865b0a06116c01a87bf1086210479187e703562dd42518b8b007246b47b0856109661ee441385e30dca335c35b86b50bee333c66889390cf63fa20eec1dd03be1cda0d5cc710cb618c432e8beb0946140c22d80350d6e17dc0d587bf108618c401a8b6b172e1c643818b9a83571c9432d87bf10821f9c4218f230c62116c0318039052646b49fe8f610356158437286a31fd21ccc49c8927279a13447a84beb97d61ad46324beb806a34ec64f84a3107a330c5cf810117f12dde6628b7719e92f9e1478ca696ef33ac6748b770cb6140c22d80350d6e1ad42fb8ced194e33bc316882f051e210c38c870319e11c6633d86c11fd2087410f89390e4a1c6232ec06d0cb92eee0258ce90c62196c2d985c108a6152468f866f1086210479187e70c7601ac6068c2506de4fea5dbc055213d1c6638c91c70bc12ed669b90af18252dc660890af1a65214e67a8d231fc234f23efc0350b8a16cc2708c3f09bd1e6e2778bf48c071fbc642425190a61b0464a423ba16a210203fc79b04b100d65da8603006a094403f8c2b04d608843f786450c9208dc11d87de834b017c0d290a88fbf317401c85c50b661f7c083810116e2137c5db8f8f17cd2dc624b8c67007219dc4218f231ec23f8425d8bbb1f1e2faa3efccbf195e125c33b8cb30fbe210a3c9cf0f0c75180e6238035806a30ac1108b7084a301fc01a8c2b0442094432487ef021a32aa128c07f185609ac11082510f262ed433587ef27ee18ac11c867310863c8c5d88602976b00d46264bb1807240ea3c9c035185608843c98b718c961fbc626479380fe1e4c322886d821a32e23c9c79304a201fc01a8c2b04d61c5c11087ef1a0a3374811803920a2210c5da8f231ec212ec9f78cfe8fdf1c5c38a846327191e4e01a8c2b0e2e1c541108cfd1a4a118c33587ee84a301fc01a87170e2a088432693f704a21e4c67e8d2508c61fbe32286288f2701fc32693f704a2194408680350e2e17141fc85bb0b6608846558cc11972118c32286c484a309ac1288603821a329a128c603007213142398f23108619dc11cc10d196d01fe03f8b84806b01fc01a8b84837f1a1c0028fe8806b3174615803504c64fda01acc2b053609ac43680351946331466981bf047208cc41d803910863c8c7b084bb020e04045d88f8f17b500d6436865304d600d401c88130fde2de412881ab0f251fbe318803904d606fc1bc8fc7102600e432981ab16da1e4e41d884310823c8c3f393fd1ec246b428b853f0966423a0dfc6490e2a1b84294883b1e1e4ff201ac86d19e200d40ce81b1035606946748c09184615143c9403590da33c4653865300c609ac01a81bf235900d63f787ed0eaa21240458007105e00d45d98ced1812261e1bc8646837f21b46788c2b00c609ac4c38c23071e33cc7f58ce916e22ecc33b88490732022c01a8c0906f206fa5b8d025000d261e2ae806b19d21be4679486d988e09ac615829b10da194c031845b0072204c9fe8f610a5a3fe442088490fce0e648d690a9209a3104615829b187a13460d2810702022dc4259862f0d921f243dc879f0e8e1fc441387ff1dd213442f1930d0dc61b0433d870d0e721cc404f86d3130d21b6317886ca14b01548524c2b986e01fc6158b84a7f31a1c2374c2b98563b549fc53fd8c623f9a9f7c2e30d3d44ce38b93fca0af18c438a83710c921b8429484751e1e42ea615c26b18ba1954030900480ef1f9c5fa8bc1093a12440508d1d1a06415c800807718552dce64b8061196e34a47e787990fda196424e84911a3233f48008b73184d42f638b83f707de0c3c5f786af09e2198c67e4b73996e0fdc1f783111a5213e45f78077020e3e4c5de421b83ba077c5b9821b0e7d424682c88409fbf34647918fe084a318c485e407fa7de094403f8cfc84a34fbc13593f91daa0a747ef8c9680ff0a749f78cb704d64fe476a8c9704a2309c03f8d290cb20bdc129407f80fe44ca128c71700d242447e7864d04a24fcc69453ef85420a741f783f3072209ac14e867710863c8c9ff8655280a4fba9ffc26b27f23b549ff9005053a30daa02c3f307de0a74150839308c61c5c2e283f90b7616cc110866709361b149fb8c93093219143248c89192232649fa8c9ca7ff4ffc03f829d280731340368c36a80332440368cf8a2670a8424d84630e2e1c541108663226618a29ffc3f307de0a741508392a7fb198c35753fb837a3e629fcc26b108219dc62e53f78e2e1c5411084610c9618a29fac6350a66131423753f385e21aba42dc85b190e42e4662485b88c61c5c38a822110b618a432686630f7e3d3c67753f19a623ff4676485b8c8a19249f8865510b632729f8c82f204634ca9f7c6530caa32329f6ced51042326c27c8c8ca7d7324c659882117d54fa6318862f19e14f9e13c806d04a9)))) (q (q (q (ReplayFast.packedGroup 6 0xd40e48d31187e2f0401f84971a3a3dcc2bd8bb4890b00d468d8b971ee6171c5b841c98c9e118c38b85c50e2a0fe42dd85b30442072433386c50d2a19246998499172e171c120c4971a3507264208ed50392118c01a83f70e2a0fa42dd83ef0b82088483c866b01021fbc34a82411e560bb45eb8497032215da0e4c1c90d6e326424c82f709d22e5a0e4cc3705ee13a424c8b9e838b1c1c31541ab8e2e4eaa07bc28f195d01ae253856d006a07140358c3f177a13c43c98ba080d715b40d580f7090a00d40358cb709e22fbc41e8c9704ee09d45ca81c9199901ae2b681ab0f2613c43298bf10f862f641478bdb071a0e2c5fb8bcb207201aa3c9c1ab01ee121401a883d0f263214148828f170e07246434793835603dc242803504fe09e413e8b891946072603781c926cd07160e287dd0f2632da3eec7dd038a15b40d580f7006a1afc27884850f262fbc41e8c97094a09d43848ccc8fbb07142b686b10f2634ba3e1cbef17b209e45e9456d838a00d4277856d1a6230fc5e08d290f27194c819456d8d0a03dc35d41c5838a33aa0e4c1c90949071607b8ce3035600d427784f119de2f7c41e856c8357311c0d581c50086049c07b87df006a16cc2e087930c9215443e186530fba484468947dda0763c3c41d47c39a1a34ac262853915f51e4e0d586370d0a071402180f70f26194c3398871108614d429c8f230d7e40ec68487031a251e4e0d586370d0a071402180f70fbe121401a871707ee1c541f48d0d098a24bc23984a90fba1f84025885104920b047f78d291eea0bb485e9095192d06ae0e280f70356343432988710a6a14e46848d130e06345a39bcd1b187e2ee20d5c1ab038a03dc3ef859f0e6e1e4c3e18d250fd300d461f8bbc8f8700d42638afb0a7234aa3c9c1c50e6e46dc41d87930df91cde3818d2f236e34d401a8c3f17891bf601a8d33187e2f0a268c6871d6107160e284a781ee314a0e3c03f233107160e384a701ee121425284a9038a131c262803500aa026c03784d1187e3182268c4f11741129e0d580f70fbe00d42d2850915f906ae07b81aa838f03dc3ef8485006a302c37e84d1038e2bec39b8c0d094e14cc2298c148e6f1c2460b44d181ee302c2d985c10a5215449598707181e134460246fd806a1314263865d982230fc5d144d18ca613448288ba289a318c401a8c3f1822300c2629021105d071e07b87df181613440e38c0d006a19743818c0f236e2e8c61f86be8cbb03dc242803507d20fcc1bf824b009612a2268c03507d216cc1f985c10c8a192495f8c11182a15442628afb0da62baa0e3c0f70afa06ae24284a481ef00d438a81ab0afa03dc62e8653038e192485792b30dc20d0c1b88c4710261efc4088841108e30145bf87e70f86012c329900117f601c404d819d074d071e62e865301ee06ac2be848527d2071c678867510821f9c8008c230cba14dc60484d109551976678857d0b8216cc2a4803507d20fcc255804b09a23024834865d1989071e0d5857d0b8216cc2a48c5d0ca603dc24280350dfa12ac02581c70e6e3fe442088110fce40048348bfa8e6f194c3f446fd98ba03dc0d588130ca61bf429985351736305426887bf185a21043f390008dfb31749f481ab0afa17042d985490ca603dc242803507d20fcc49884ab00961bf4268837f04962bb432287370fd3204460a47378ca6116c7fc86cd1086210440887391e464fe460846fd8ca615f424285bb0b8215d457f855b0aba155c6168b6f2046210c3898f2308de12cc3cf888722561ccc57a465d86fe0d5457640f7835615f424280f7095518ae1b892b30dc10a4e5cb8291197103de01a80f7215e114c62e82930c5630141478c02852703dc229829318b918ae0d58c5d0ca60bba07bc0f718b913460388035037a4d9a07bc1ab0afa17042d985490ca64fa407b8cf10c56400461684d10716327413c8cbe89a303dc268462b8fd23c8c6708c15038e13462688cd2838f00d40e340f7a7d2194c0d593e501ee18ac32e8c87051e321232ec27d04f2328a315c62b183a09e460f462b809600d4834456d991209e465340f783564fa432980730ada03dc80087eb103e18ac2998cf30d824f82315c04b006a197483540f783564fa42b68073009600d4315838b185e308c29980f70cbb067404d40f78ab603dc39e462b835615f49f4870f0adb194c0d5838d071e15b48008c21051e307a2b6c6531fad0a4e5f38cc4843706a483541ab98b2128c149828d0c560a4c32e86c90e1a317431781ab0ada086c66b456d8c56128c5cf421b8ca619d442087e710863c8c4248cf500c60e6422d81a50ada00e45b7838f043518ae251865d18ba18bc14981ab0dfa2dec6798cd50c562e7441d88431082212479187e7073215b2315c62b19a91c663fe93448cbb06ac32e871918cd15b632980391fce06948d684730a2e12cc2b6471983561be4636465d9a42347c37b8d228c570a3c61e44d1851e32fa149c1ab18da1c042428d190ca633a468c8631006a16cc2e084ab08a6152468f81c709a230320e3c04b06de070c0dbd1ed02c106ae24281ab036e34645dd84aa836f06ac32d845b006a1c1c251865d036e2e545cd86310cde210c4208f230fce18ec0358b7f17022edc0e390a50a520a4a0dbc1ab0cba196c01a81b7176e071c3158c5d0cde210c4208f230fce) (ReplayFast.packedGroup 6 0x1654257417982f212140358003047218b40d28ca7191201840e2830b05e244cc67741a5800605e4035823917623c8c4218fa3186d05e60bc806b10da000a0bcc179090a118c03580030a061f7c01a8715044230fc32281ab0d2a1fbc33181a5098e2ef45e08baf175a18c424341a58442121432287ef00d633ac0df8ca7191201844124179890a000c28187df006a0fdc1f78221034a33b40df86450d421fbc65381790622322417b8ae0834b01ac0d28d250fd2041c65b41a580d600e404184850006140c25786311ec21f947918755108605e40d28ffb039106963188179034a42ec64c41a582f2121403582210fde19246998f0d1c9a1c041c7862b199d05e60bc848500d6088465b8cb904fe19143014179890a118c03580030a061f7c38a8221052209dc6928c97035619ac34a406b890a000c01a822100d606940bc8b97171a30fc32281c916fa1fbc5c4864f236a2e1a0bcc179037e31840e4c463000600d438b8715044230fc32287ef0c5219343318bc1197a46d464d41bf88c61c5c38a822119da33bc32286630c5105e6001803502f233b461f8bb30216329a0bcc64f000600d4318849b0cde210c791886b037e3dcc0bc86fd215e19720dfc0350b8a16ec2d985c10e6d05e632780030c6219bc4218f2310d601d402584630a061f7c01a82210af600040bc8c3f0c8a1fbc5d7901f175905e61f485b3177e05e42798bf0834b01ac00180351a4a30fc5de810b196d01ae0358c5d188e126c0d2807504421fbc324866b1e5640542dd85c1071646ca0d2c003098a18b434284630a061f7c01a87170e2a16cc2e082210d76198c3148649034a321464e849b192615249fa853302321f8457d860710a21afc3998691064a2d620d2c655034a09e465f8119093632ca08cc11927e9069632a86630c5a1c5c33988431e4640ec00093f304a901ae035868508c6000c28187170e2a08845ca8b99171a18b43318459098a18a43248b9b034a40d442188411e46219481d93f508de00140008b9320fe182c0df8b87171209e412a82f1226506fe33180811e5615542b786e9173906965ca8651173a403c257417981423e1404d802f027a111a08ccf23108640d2035c6850d424b14001c06b18a6000c08c829319f90466001806b19fa000c0d28d2919d600e462981c90c6e118c01a83f707de088465b8855177a01440df823b20f219ac04087ef062a2f5c79586491efe04642aa8191092e34ac1008c271a32017c0bc87671fc108ee6668cb71a52325c32c82f70e9e125c0d88d18837f314c001823b196e06946948ceb037e091c6958c9700c23f3c3cb84971fbd08ee65b8083051a09dc1238c96834b000c62986b51a5d000e6298003034a33bc35a8cf4834b000c62981a504750db60388c72847701ac626849917321ad45cf41a58006314c0d2806b1a061ad468341a58006314c0e4862d034a06fc1b68d37071a326c32a827f00c208ec7d1438d871a34e432885c7092e34720e2c27f03890db638b86630d5e0bc4123836d05224ec21b6cc37038b018412a41a598a6125c041800318a60a341b686550ca2129c791867710920e640e28ccb192634840d2838f1849129e041828d204d0db6041828d03920db479188431fa90db6041828d08c6072431687170e2a088433988490732071468e86630c52192435a8852838b00e47f08f73038a3d041b68c668007000c61e436d806a088432490af0ad9071601a8cc51996334c7b990af180906fe01a87150c9242bc0e2400398a6121424c8c53090a118c32781c90d4218b401a83f707de08840df8b8d052219cc420884710923b541b68f3d0732129c64490790cd602043f782471e56192466284970aaa33c4674858703623024003800300aa2ecc611811f17ad129e17b84e8848f16ec2e0866b01020e2c1c68f2b092e15da0dfcc53090a193c0e4862d0d0a00d442a84a7048e2df43a98b9b0fc6116432784bf0a6615ec0df8001173a0c2c1c68b86897f125c5c942478c5a21543278685006a0a447fe88431e46091c3a98c670b8e125c62c4247806a0fdc1f482ed048e2f0c31d8ba306de4322253c4a7051a3ff442287b310863c8c62984850c9e072431680350b661704237908d10e212fc5bf90af0e4a125c2a447258d1e125c289832d27962c02253c28d1ffa210c7918c53090a00d4253849717263dcc2998b7f215e2e6a25fc2f105ee41e45c344a7806a314c0e48ffd10863c8c01c8f61020212fc03584a68adb1fbc5ff44a78a2613f43ff87491d7e20b489485e70e4912160358c4c839301ac0e48cff0d6e341a0e4c0350392349461f8bbd196e041c149c4991729072623187170e2a08840e486630c52191435a8d34848321e42bd41c98442072412087ef0c8a12641494241987a09e461b41c9894e07241208d310a1e06aa120c64f1ffa210c791856d048200e424c8b96848315b401a848504921924699857b048118ae0d28c28890b012c24b84848adb00d489d81ab006230d2253c22119da33bc65386450fde3224412806109322e320e4c463006a1c5c2e283f90b7616cc11081c9094e4fc47fe8c3f0c8a2f043f786c5007e326c42d8d3920ae3c3469b44a78c623fec65e41c988c600d438b85c507f216ec2d98221039232e461f8645175e1fbc362803f190a1adc24b870b20ae1c420e4c8431e46)) (q (ReplayFast.packedGroup 6 0x161c146827703d2076423085d70712179c41388290eee3afc63a8cbb203a472c29885370f72130c1f78ce919ce3baa2c3c56f051a076423284610b5a0e242f3882710521ddc75f8c75197640748e580ab0d0a139c2c385310a6e1ee426183ef08c6118474c8e8f09ea1ad474b458788ca118414685ad0712179c4148ebf23961a143bb8cbb0156139c2a680b9135d0e2614682770822118423385870a964c5c4df8389205515362cf84a684ef153413b84610bde17d46238c451dd515be146854d88c23892286c50d0a990a362088487051a15bc2c3c57d0b2a16942d4859f138a22f44df85170b0d17062f985ed1dd5161e94b81310ef2202429e456f890e15f42b784bf1ecd15be243857d1ece140c2308777197602ac75f91cb0d0a138c24385c707df31e42d488b4851b121c1f785030ade161c14685c110523afc8e584610eee32ec055868509c6171e2cf89ae8b8315f42f24587890e140c2cd854d135d0a364df89b70ba20a322b7c4870afa4c5c1c688290ade17942a5456f8b4a121a2b6c425088115362e6828c8a97027c4c644bf88221ddc75f922d1975129e3bb8ebf226a31d2243c50323a912161c4854887df131c2628280871b1ddc75f8c750a724072177c46108ce172c17783898a960dc63648127245d0bbe230846727a50a4e2fb8c6f0bee17ac2f88c711dd50a36232846123021384342828981560a0692491ca84ff14cc29a922e84ef118471642758a1e4752123ce810ace377211cc65105dd07261c48fd2838f04d40978a4c837f2bb4523813113e106ae20b90de834b176c2fe40f78c6e071a040c0811ba2157c71940818aba156c6ea407780ee36cc2998dbc80ef14dc29a8e2880d713c46cc4035850a00241448e6280133a341408e7a8007088438a8717006a000c2308ca90c9641c49fb834300d606940048d090356332403b8529215632bc686808108c21c5c2e283f90b7616cc64880f7092a1b145c881bf1a2903de648828f19f250047ec88251a2a19846884077801201ac686800900d606ac66481a51a12000c9fb803500ee42bc60581af01ee344433186650cc233e4a00873d1a2903de004803500ee000c8388ca90d421b7c82a90aa80ef002403581ab1992000c9fb864d1a2601dc07b902280ef01ac004800327ee00d48388343034a3424689862f00ee3444421885f0daa1b0468a86670cd233e46489191195d06ae0d2806b0012342401a800320e20d0c9fb864b195216cc2e08371176e344c2a68c0b215614dc686862f20aa01de33186650cc233e4a0082391a29002601a800320e2002436f8076801300d400181a50012192c5db85b30b82153403b40098006002403bc50f215500260d2800327ee00d483883430a52127c2488009171633346658cd3198e18bc031823919aa19843348cd1190e2094651400980064fdc0d586690cc2127c146800916e62e52004c003093e0a349fb81ab0cd21984248803520e20fa41f9837f02a2072433b88411daa00246468d031fee32aa004c3f707de0c4461e800327ee193442080631daa069401a93ed0012326c083807680133f3c64981b1001107265c78b8917322e1c03688248357000c01a90711e9606960d2806b18a5069624e800280d7000c0d284a100064fdc37881ab00d60724001423b88223bd48e541ab80d60694001864b006a16cc2e08453035507161d78f4a80d700d40018ca90c96118438b8715215601ac040cf75244501ae00190ab006a32a4911800321560694250806b006a32a4040869d1a350206001864b034a12849fb8661215601ac01a8ca90102091c13a90af176e1c3a040c003034a125425093f70cc242ac040806b0c9a00d4654823b08a6071438882770e62142458042478006069424a90ab010201ac01a8ca90a6e091c22981c504ee1a7467f8c991fb239320e2ccab194632140e28cc084ef09e41478c8684eb1a74608423b8476091e34e8d32847718bc337869d108233fc64c8e4d0fce01b47ee42398d823f747c086d4810306940358003006a192c65485b30b821284692808108a62edc2a6869d215502060d28003196e128468c827f19fa4fdc32584610e2e1c546668239192e3dd4040423984ea3f642778d2d0cc234a20d2c1a5021a30f20d2c06b006a2e5c5c48c3f02162df2035c50300064fdc34281a5047601ac5c7800327ee069411d8b950c5a2e243268239170e09e484886728473069411d80030c96118438b87151eea08e211dc035000632a434283f707d20bb49fb827f04761994123827717c633f46558c8d0c5a019a13bc23b006a000c654868507ee0fa4176824727ee1984332864d09e22f4c5fb8bef0f8601b4316867310823b543f384a11fba4faa11dc035000632a434283f707d20bb413b823b048f00d4001907100b211841f985c10442091a13bc27f04ee340a13fc495000509de3428035000632a41fb83e905da000c24a803520e2016423083f30b8208842798be3048f01bc0508f7f01363d0c0c091fd024908ee278879a847313bc5cc41c9806a3d2c83841c584fa3f620d2c685034a140c00193f700d6020c28184ac837f06c43ca41ab976e15320d2c00327ee05e433284930d0a167c8558f550e123104a018c371f8631720bcc503273502062778d2880d7198c35d40038006140c0358083090a05e433580811e56) (ReplayFast.packedGroup 6 0xba22fec7730bce0f3421588291186443c48645f78ba640aa2fac40508a917ce1dc91588be3100c9ef45ef84ee234a2f5d0450bc5152e94b81310ee115163fb882c8a73160c29c93ba8423160c0b682d8806b08442204009806a002229cc7810bc514b6001907289ab10d40c1909888cf1b7c2d190e6889b08ac1928e5684eb4a74405853e849b01dc126893f117a0224011801b0136171c4d4832b0a960e7c2028275084a10f43e98471037615f48d3424d8a96171c4d4840504ea1184233824d084a01dc45e83a1087a1f443bb8ebf18ea23d422685d30b3e41ec2a4444d868609d430a802d003618944df86e102c21b4c6e4436188ca118434e852c849b0934160834304d6171c4d48275005a006c03b85eb0a520d8429c815b0646113426a89728a73118467b8db289ab1b241148529058209ac231802d0046006c2308029083a3ab42e981fd207e26cc22380ab0d0a15149a1887d19ee1fdc252850309a90d8603b85eb0b8e26a445e83a10686101413a844d0d920d843de8538889b118422685ed8b3e153a226c59f089917ae1a182750c2a00b400d8625137e1b840b084578da636f2126c5c71352256c19483430036185412682751b5e379c22b8e0708c2382431f84631c1609ac016801b079638449438fa688af0d0c2e389a90c2a18941d08353117a385c37085a308ad175e34284e68b8f0ed47ca43bf88260efa13ac5c704e90efe1df92928b8f01dc45e85c70ba626fc09a854a8b8f01dc45e81270bd6171a13ac8f500ee09d42cf85d68bd7049c2cf85ea8b8f26fc09a85c68bd71184233936c8baf01dc45e812708c209d4097854f0dbe26322e3d06d1319121e20984868a7321ec93b40778b5201da265c40b1de244a2261cef31dc1121e19b83a906fd09d64df8131117905762308e2d005a006c0ae827711d214e46e0407788ae161c13a89a900ee118c230846704ee238488c899d225221fc3fc84ca84eb121c30a801b00ee0d0c261824b0792161c231862508c249b439984a504ea1b243708503136e21a425988f50172475c866868521d2256a268d30d0ffa1dd2243c0770816121c2f388291d7e1c7c364926c80ef09dc22b910500ee25ec76e88e088af115c268452d8baa032c27344d189a2161c4c6846308c21294295c5032795134629584c3080a09dc268852d1191170641485739d7e44a2295c40508ae13442b9846108ce130c88c859b126a44a478e852a8b370e7c2bac4050ad915ce2c3898d098624fc296c39f0ad9134622b858708c2119c3e88ebf09a214b44c69119225226fa296c7d70ff214ae24385e689a31f5c3fc82770b0e118c23088f5099714ac2f3445788ae09dc2c3846109a223d447784cb0fa21f5c75f87f924ee1794364857f21ce23a2268c3c509a21b2419b8d0a8a57140c25244d1a4ee22043ec84cb878a09dc92e84c309960cac46444cb866e10e400d81e1083605241bd92a300060c1c195892088af118c9e1438d8a16179a1c4c1671d4101de2c389a9071223842ea89950a16174c4ce85ad08c212cc22b838d03ea01dc2f18db71c4e3154297882680ef161c4d484630046118423380290b0a15fc03b88b113464e5c2b9890701e21bdc0728d9a88af161c4d4838911c2174c4ce85ad08c6119c22b85850afe22c44d193970aea15cc48381670dc63f0222bc38911c2174c2ea89950b0e26a4259899d1126178c41487f3100e3afc268845709961c6a22bc46308ae118474a84cd0a763a3c329868b0d0e146476c44d18b0e26a41c488e10bc620a43f988270baa265425985d3133a224c231845708c21b3c365852b1d2a1334747865309a219ba295c52d18aa1ee21c6c461174a118c1c6808309550e361c488e10baa265425985871352142c2e9899d071a04443ab87590eb61ee43f9882d099e14ac2f1438d8b5a036407380e512ca0e3448343898b0e0e244d440e98966141c07445878e62144c2ff4247848e39ca2b7c431216515362178f6a845f18e4117450d8592075a260c43722ed129e2d68446889b00b400d846108ce05842a485d302b50fbe216844d082644a446c438d886e3b0a177c4ef1c9d0a4e7838cda851b087410f876084ff104c817427787120bbc13b89bf262e152a13bc28d04ee0a4c6288c530b8238f213bc50d05de09dc14681e9003600a4067838d07de09fc25343ef9c6a17d4723438d803607a4014850d019e09dc146854d071a09fc3c183ef0982316462b8eeb0bb64bc448644c184ee076426584c1239621d443f877d18ea14be29787b88a9b006c0f480290a1a033c177828d094f26bc05c85131af90fbe2328467177236142f78d8685df0fbc2cd82ee87df0fbc1c4854b06860a340f48463005a008c00d8461005216b42e8859f1366129c42b80b9110e1d643bf84ab1102020c80e81110d920fd4072854f12e624640ad81bd086e07ba1f7c59f07dd12162098337075231ea1f7c46108ce12121c4c28d0bce0fbc1c4846110521ddc75f8cbb239602ac34285318a1e138a1f7c27707de20a43bb8ebf1976132c8e543ef851a179a1c4c28d0bce09dc2308829071a15344d74277851a09dc208802d0046006c230802907de0e242a688290bce26cc2598bc9017243521c4c3ef07120a3413b8411137e26bc2f3910f1051130e2318461013212aa1f7c50f0add0e262b7850f0a52))) (q (q (ReplayFast.packedGroup 6 0x3aec3be8207027731d409d8cba89c311ec06384e087e7145c2b5437787e60fa4001837b0dc10c5e02882df06ee0c5a00dc01b1d89214e00d920a9097006c9d7482f80364e82412c01b2495204e00d91f69017006c90e47ef8036477a3f5c01b2581060600d81808dd7006c37547e980364b2a3f2c01b23fd1f8e00d90408fc3006c90147df803649323eec01b24e51f4e00d8bd68f87006c625479b803646aa3cbc01b180d1a5600d86948f2b006c84b479380363eb23c6c01b20e9065600d81948e9f006c798469380361a4a39ac01b1e651bde00d90528cd3006c7be4629803618a2017c01b005d0a1e32a8061050e401432a8633050e212a045c3af1e91017e01b805f0115198e3a788748b7b047c0de80490b7917de00185f718ee2ebc1678cb88cbb194c82d45f7800619742fb8c808cbb0b241638bbe8c6f18dc02282c9232517de1658baa8bdf108c20181f10eee3504927452ba40e46720f3c01b08660acc19b83072462079c1f38f5b005e4e545f641bf838e06fa27bd3a309ed035600d80d5238113de5b08b630b022892232c149224911861fa8eb91ead11461958444870f13dc823436586523d1213bc5091e2901de21a8183075a426200dc0770035077e28b85e1104e220c406872b0e4e15a41eb81de82bb179c016d32d104d006e016801b02ba15f4295866882bb006c2be827702ba22c447085830b0a268c4ce886f0bee25ec364840b0e3e0d8643f80298ff2008e28485e6803709dc0ae85ef11c207842f288271052220c75f8509003616cc2e985d5133a2654894915b12f6253c0ae83070ded006e0ae85ef0bca20a475f882711063aec13b88e108ca1184228873506c20fd44b28365086a07840ae88b10052008c00d841d05664c9c18383fb1e12026c495897b070e02241d18d5286c305742f785e510523afc3f9827711c216ec1b0827702ba2384232846106c911460ae85e510523afc3f988271d7609dc470846508c21e341b08365929e198c7a98685132a143c9cf436183c23bac0ae841d06c226541b28451015619723c6c15d0bba4bc448347718dc62fa23aac50f0d7517be2f787550ecf0ca42fa4755914617d44a18425080a17d42f28bf3065620cc371891d0fb211041ce83a104b610cc7a489468bdf10940ae85f506460cac2f781e1083a179441488331d7e1f643aa8921114e101493b872108821b2434283a117a2257a3aac8330fb220a475f84250eaa2284202872108821a141d08451060e24923aac029264d17be13b80290bde4c9c46445f5884a17d23a9c8270e9f220c1fa473da06e20a239bc4371e5d1c961ff87248e6b05744588907231e268a392c3a108811c5e37985f28dfb371c7da82f90ae11bde1fa89648adb100c2b646ef89de38ea225c0d9089519763428d0e8c4310b437743a987523d2217ecda505fa3a1a30ac42f1e11112e70191fa82bb0574126c41521f90576225824d0ca21e3488286210a0609dc466840f0bce20a475f86151ea61c7c34288e50cba1ccc0ae440d881a4a5a377c3a92131194620b90fc8c771ccc388444f8e66113a1efc1db08560f7a310c0290e661af230ed3032091185675f87212396103c46646078e8a1c822fec4172091161e31b88548ac31ccc81e44ff8966118e21486a901ce43b2225c735089511461fb863a8897144c01486bc87df145c09a912e85070a0c13682851ac90d9601191c11dd60fa41fb836380060b9a184c5a70b0d00a6014802d9f620932014c3ef00521a842848c3b0bce1bbc4ca88270ac24bfc3fe80d9261900a639991010c421874357844b0862142427f83ef0c42185401680290d62114434f40298052006c06784610ca209dc472402d889610c40f183ef005a006c0148417207a42dc358836301a247949f185ad0b66174c761816106120d921b1c43103c6185400d860305660ba41b183b10495112e28484ff07de1a8423184610bfa31447128e2f18a6105c3038e371c1a1dcc318841f085610a422588ff27ce0acc0e48dfc8ddf30ec3b9842b120d181e30385e68c4b0f2485b460b87663bfa27fc5030d42255c27f45618d42209c41488830ffa1cb439383d7084a26544d184b3178e13ea27fc60b07de140c3508c3b0ee6179c4ca890707ae209c41488830ffa1c9c25984ff09f61e7c06c856125fe268a305c60b08261ad4310861d21be1aba305c0770a061a8461d86b50c16432c458460b8c1615f435a85030d421dcc2f383cd104e20a44418ebf0e4e1c7c37186ee8c1709dc30588d90c4a25ea305c6b50a061a84305840b0bc2209c41488831d7e1c9c38f86cb8dc61b242cf870a8c4b1ad4365460b8d6a140c3508615005a006c31286e102c21bdc474899d207a182a37bc1350da63732365c6210c3a06ac35743ef8a1212ec310861d08c6119423083ef0baa143c9cf84e10d623a4c74d8e7d1d3a194c31886cb1bd630fc1358f11007235b414e86af1cc20bc49f343ef84ee143c28486a108ca11843b985e7079a109441488e11d7e1c8434292b911d21ccc1da83ee83370b240cd46cb8c6201141428f108d8b036440146698afa4752331c721080a103c4a746618eee4f1232ec46508c24f5232cc4210885194671293b51c7118ee00182e88c7304c40f6462b881a0b2c0f8460b92ae244a303c8271052220c75f913f11f5180e00183f707d2) (ReplayFast.packedGroup 6 0xa43eb426f84de115c45b426f84de09cc4c042718d420bf417c82f71b3d021e2168086838f143c8dc4087810e0fa487d4087810e3e540e383c70032008404d41c79f2a43ec2249100810f071c39990fb010e105c20983c7220209c441c891a84e3088c1108270907300ac00c815b04422314491889f025e36bc1648daa906b09e46b141c780ba3be44838417082620d448d8923118a006401582211f6224ec882815b113e071c097859f1b5e36ac6dd8db7058e420c2c191d70ba24bec49b4835878e4c3a409c225044e10549c993a707f5115e45481371129071e30b86270dc224cc49181c708ad1c1620a8019044a0884013863d81f24e4a145c7311b8109ce09788e684e30a2c1398e0104e237ba2ddc7771d7e4b8c9548de88acf088c113885887bf0f2c9874351a61e227a1a5c32b261e248a1a2c223044e10d40cb86f307350c661dc870e859b1094151d1291dbe1c92137c131026a2352116c0811c6239142b38dd2819b062c7fa4085819a4c3c04241c39bf2363c0828dfc819b0ee4042c085120e246a042c1c3044a089c1108085045a03345d48d73174e35e41378929085a0b341fd88c50826248c1a9922684df070c06683291aed033611680850032009c066826f05450b360f089128547381c1948929085a42da137c019004e033406885d503c208b4042861f0c2e08940108627044e08841378929065230f46f382a3059a03bc21987e3102607cc49183511b5d0b3600c82250042009c21a81831026227c1d089228547088c11383911f3e10d4077c91f01de20d447b426f83c2088c00c8227044210b420b8fd107223be41b68c33186e2e141438c5c845b0214193826f11fd021648383af0446070c1518d75044235cc00c8021124608b41dd809b113e34fc04282571afd0a8e00c8027019a0a8c0f9841b120e248c166822d0776248c00c80210442026c18c8fb90e0a357a18cc89f0446021418c8345035a36b412b8db8868b37fc12b8e3e8633088438387091bed0b364918019004208846d583bb0136227c6a68135035a24cc2cf8dec8547006401380cd120e0ed40f082a30c3e185c31382271252247c1948433187a1f8a151c3b50032009c0e1831d1aee03340f082af073a08941138907187230f449484010842306c3e78ebb0f8a0a8c1fd84351eae23da151c2211bce07cc20d8daf0696248a0e1c221120e0a8c1a280bb03860b3447d8319123e105c49482cb08423e0a1a3c42326ed0b360e18345016e02ec15180ab068e080407782cd07c20f7c07183b91b250f7e4b48bcf119d0b360e18347040203bc1a282a30772364c07182cd016e0f7c46742cd84420ff41668c3318623be21efc1e111fa20e42d9890c868f070c1a280b701760a8c48380ab0042009c1a380f307be078c8e785ad0b763be41fe88fd119e18f40738d9291fb02ac78d883990723b4c4b148398652088c1138425087a1f3c44193050e55188e07d8d5e87bf3b4c47e434787c210d445f8bcf1211070e219907d0c3e00848be8f2b08660d1415189070156188c30b8223044a08841ef83110d3e1acc99291d90c7a3dc40e1834708ee20e408591ba907337e47068e0b1c22382432f90508c7b0ee447d4345920e246c1dc8223054637ec1108de9120e0d143c788431f9638821a2c03d00b63882151c2a3120e0d1448d43df859637c41638e1285970b3c1658de6868f006401585d510710a8e151834707be041c11182211bf2379c1438e1087bf08846a682c71aa10d1e00c802101360d161ce930e863302ac47d8bcf12590a8e05b839d0446089c5f0863d117e0c6415192ab1f3e10b4467852b11b90a8e48388fb016e088c1138be1117e08841a2837b037a0a8a1a2c22307c2444218cc63d016e0e74111822717c2088446a891d07be059c0de892107261b8c1a288bf03b6088c112842b040a1e0c3c4888d0e5e1a849a388cf12320c621a2c347068a36aa490c3df02ce101c45f81db083e10cc10280ef119e1e0c07182af0ec20d1c6c443df880e22fc1ce8223044e08847cf80ef119e038c1578d8d068a0f7a48ec9070c7a23ec1ce82a2923300849b2463d920e24640558ff1227a0e74111822717c2067405980bb00420884013863d124224746a680fb01e23632490c97f0da626aa48ec223044e17547b881fd037a0f841c84919815644f430b86271fe21b841108df3058e385a489c42d121b105c77c49078442088c7b148ff844608846f48dfb04da381a137c223044209bc6fc48fb923602dc46248f584b63d223cdc3150f360c3a477c11522da179a474c31525a21f9200ec01d0026033a472d1c90409238619b83ad06fd236605c92b091a710dc41f44d189a22f22466d2050ee9006e21b801a91934bc43c0c7810045230e8b681148cc7198c89440e983b603a2292c525031e15da45ec025003e20ba45ac5830bc913ae27584ef0f3e221c39348b1880a446c22148a7880602dc92893c48e8b1d1489448a3878a073a261c403098615b2450c7771d7e4c6a109c5db0425224e354877290f30c8c94148718e96045a436c42510cb0ffc98a401b8bb620fc00d81ee90bf1ddc75f8c751dce1c7a3cac42517e509d609b8274812b0254047802e8c370284027801a8c3318641d783370c36184c3ca485b9952205c271485585663004784405f833e017a3bec87510fe)) (q (ReplayFast.packedGroup 6 0xac448896301f20b94140899100421a1402e8ef9044630dc63882f70d62227a010c02112c6009c20f80f3044608ec4d2851303860bd417b8d9b0d62365a11dc50b0ee60bdc17c82710d6e367207cc6851122089411082e70d3a0a0c4c8402b912203e4015823b04420d449c9841d11ba4ccc4148fb1004626921a8c22504421a1434e899105060b9c05590a323e2089c11087210e36102c364838312ed0a0e1fe841d0e424c4c46e42818156032c14088dc8477224411186150dc20d5c301402b81f2224400c822500560884013823b03d21c14456933310520a0c3bf88812396407434286c905d63acc067897702b64c5c4cc85d11f620c044d288b513410a0e1128221197600cc0558eed12ed08ee4488223044a0084110823b0c2a1b8420a854d0c060b9c7bf87050d6240f211dc0f905e2224411182250042088401388ad11ba10749c982e70196264411d832d0f6621141a882830d620c4c188843701e10d46111822500420e243598f7f086e0c42141c2230442141c74e8e611f9637aa11dc22300320084135808901360a0c1118221106a358207cc891044a088411d83df01f2112420e939305ce1a1405580cb269a21f43fb8351226222ca1a8c685073a0e949879131125903e61ef8019044a088401381e906a2106407c8eb286a30e7421c80cd073e0e841a843df87be07a400c82250442009c22b83e10c79115e1ef81e904460894188845704421a7417580ab0c2f109495844578442428c17586b10d66360c0858e3c87bf187c30b8223044a189c113844903c210749c9843306221f8c1abc6b118e108ee448832b06ae088c1108fb104761a7442a86a107be24ec2848c3a8477088422b84030446089485182eb05ce1a141f08311061e1a8406c86c5073a109411d46c5a61e13444964357880a10749c9832b0d8a0d5c3428425231110ee91987d086af1a1421d83572466221a1abc39d0446089439686a1062210dc1ab4891810e0f4c1e346c588661b12209c41323291b16111822506220c3c35086c48897112c8fd8d9705ee363a409c813010d1df63bb85f19052008a07fc403084617c422180ff24251b8621788128c23100c9204567884a3c52264c40917910f1e9cc832b064e252a1c4c6b306250bee07292ee84df0eec97540cd819a25da10bc6d10d9a18420b1c0cd089209bc212888f02c6100c0ec8223044a089c110912b0e5a1b8c1c487cf0fa23aec3bb8ebf25c63a8c65d92a924ee472c093834f0156085c3e283bb058a0e4c1cb85671caa0f840b382e705f63a8454b4389911e44ac3718403044611041ce92e3073e0e5c3c181671d420d5e98788f684df03340b184490806006401588cb086a056c10b826f0dc61094447912a868b1ddc41488b484df088c1138393073a15b210bc7d10fae1ddc75f87f9006632ec05585e50bce15f4281922d25ce22ca066c1630a523ec42248989019a209c41488331d76220c3bb8ebf0fb23a8c93b81270d920d144c2821711524eec48084350446089c895856d0dc60e741c942179122085c0ce88cb1202108c1038ea100ca05c409d40cd8a52033413786c9245e0d5c93b40cd84460064015812702b63a8c1dd88cb0eea03344808ebb1106261475085e50697157c63e426f8806076413781f10eea1dfc75d8881068a472c4c285e5116a179c45488cb234a24044bf8ea1097a15643dc426f880609bc3ba877f1d7622041a28985116a0d2c4544345868a14742c783010de624042d683890aed09be29484031d460d5c13791ca86af2244111821710ea3aec1ab819d0776232c0668901130a108c1038ea100ca05c43be435790ea3aec44088a9116a26141a2890111360684750426f869622a445a89852636174413783c68697179c91691a512fd09be26485e682c7185c31386e1089222fc0b18981069609bc4548ea30eee20a4139434b8696232c480434b8806108c9ed844108860e741a54163805600640b1931706ae22da465c223044e0eec5f048b784de22dc75188650eee108c414890f116a0d144dc4357a62e088c11383bb06ae24cc46592e30f0620a45f0890f0bca3a842be920e91974c5c2018223044e232c8ca8be1121d232e20182210b761f421abc39f119636c41cf82211bd20e7c1ab826d271e49da465c223044239546e18e5e917f3ec42248989262e26ea44fc225044e318c63283fa9137100c3ec877f232a31d444d812f12011be638086f9070122563718859875623d2224c457112a00640158fb111e211242be85850b06239c475851d068a4f2c45f84610a0a233c471885902b64b72224c425080a089411085e50bea181c41984490d0a1f64759872511a92166111885908271f3c75d8883082521662028223232a0e7421991108bf31cc42fc44498892232a41ccef50e3d115e22b8fb111e1115e11183bb019a23ac1138be1117e108c202822108ae239c93888d51072059c42c48398446089c1c88f9f07c2233c41c8c7f0d0a4d3242cc42311ca0e7c98788c49073088c1138f9f072e233c3718eaf06364e4c46544578446089c110857f0bca0b6441481671d7e0e4438f912907c21b241be88d488930c941e988c485930b2c6b982c91aed0f4e1dc930e85470a8c1e98f0a858f0b1c79a441384f64b8489f43c791c622cc019897e85fb071c2cf847727a109ce2c285e48053) (q (ReplayFast.packedGroup 6 0x1146c08df5053a30fc7268005098a38ec25184991c8a1854719400580d2001c7158e490c6200fc6c080451bea0a7461f8e4d0ce6210c79180431b7e42bc728800508b211bc299907f1c8a19ec24d84a31c9e38cc71d883d00d501a603880691ab901c61178e4880d3392405280691c9a01c4702826b1c9231ac636804b102e38642e182dd051e0724711407180e23922034c26b1c92001c7158e19052209e4142828f1aba38146fa8e2300d2360407e85871b3220f4727406988a639440398e49000e38ac6358c6d06d60a7c727864f023238cc24c849b00d238ea08cce490c9e001c71584ef1c76128c8408e45033a0704299906b1ba902966fa82851c31020672480071c56011c024804b1b0236fc6fa8535058d01c613c8e1880d30464722405f9c9219540038e2b0c623e9c42090510c3e360202cc007217238aa020c0071c5611cc67084c5098e36fc72689871b01001e724805f1c6601646fa80070fda212431986530cdd001e03480071aba1284722805f1c66194c2a6804080d301646fa80071aba127c71d84a11c8a017c7198653008201a442087e7200213c46ea8d9904da3814111861b1c32115c6c0406984d601646fa863300be3e9c7194059800e357402080591ca2151c02b918306f242bc756809902bd016602f8e330ca6001c6ae84a11c8a01646ea90010fda21248064059800e357424f8e3b00be38cc635807100b2381414e82710cca0bba02cc0071aba010408f81bd00d23944317805f1c66470c135827d00b2388a034c5470ec5017e00384951ab9001e72480071c0a02947198081093a391402f8df504921d0a02fc00704363812003c05f1c32041c6c0800709ae189a003c2210082001c1b786471c9a18b470c80671b32186c6ea8fa310821f9c32a90ab0a863914800863c800f3864186804100d2029400340698106388c70282a9050e37d411090af1ca218bc03480671baa186c6cc4007843638cc7118223000e393c04182ab107a092a10dce19014a088c020864b06d2388c10d830d820e360210dce330ca6020c1868dd509b6391425684d7043614a485544db893a189a186c0410c36092e0808d98800f0a443298041061a39140d88f4f108221243f38399200213e40038dd5049636621b4c29b176d0c3624e86ee8497186c6c042498362069c31f8e22845f0a4470c40a58922020671d810d1c31017e1368df480b3192c5db40419c32392431b8d99008237d402f822f1c6601642aa849f1c7602940408e05107a0bba040c2790101082e2298e22814b09ac14e8e0501033f247bc405980be12841178e3300be01046fa864b00b218dc6cc8e49061a42ac040826b0cee136c42040819c9238cc72286531b7e02946ea80812002068c3f68849201a39442298e23039e412a052c24b049201bc6358c6d20d21064110870f0db20da4911869d0f262f34079820b01490c36724805f045e38cc7228653008237d43258059061a114c728862f0cde21043f390011baa0e2c702827923850c367248e23051e19dc420830d09b70a7482c8e04861b3d2c125422f892a017e6ae8e490522409472482911b7e043471d8491093a38cc72280632005010631b8d991c9236fc02082850d2e017c726822f10861e3c849805b1b020b0402984db1f1d08be72482850cba01b47028e49050a197c335830d0d021aba02fcd5d00da38147248285008208a411787910f1e0e64421905b00be193c6ea91af1c9d1a5e72482850d2e1e3c42184950cbb19747194697850a424c02d822f1b020b0472684db1f89197e8538e4e8c7f0e2c6ea46378202357424a8e3309e2127c71d430b90a22182136ce1900db0c2c6ae806d1c6609b424a8e2a84db09b431b8e3a84db18fc6cc830b1aba09b48df8e4920ee360231fc8731c9118de1858d5d00da1264719430b9c92197c715863f00c2195431b830b021a393472786b31c75197e036863d9c661244313c10d1c7501b6724865f00da09b485a86331fb5187e76a90951042366230ac653107620444208dbf0fce15361b690011ba914960d681a71b7e186c6ea44f38dda0cfc1ca44e18a223e6a233c51d230d05de08d81a102ed115e1429064889310941d292d2868b0d1401943fd8d420fde212932287e70bac83884e2801300246f543df88060f7c8ca81a9035e3f9475043df88061f3c3e88ebb0eee3a840d18ee084af1c943e787d71d76220c3fc82070bce13cc89f406980d2095a17cc3af05f1071e2e881c686ef1c541bb43cf8afe0fca1d4c5d509c10e260f18ee2870718b47f7436d80920db21abc5dd0a490d4e00b88bc86a310b41d4422587da0892181c69722bd0bf6208931a84af09f412b42f988661fa217bc41b10950bd61e792f285e7103c3e642e588520c0a141c3af0fb90a062148ec884e34fdc858423b8776490a112c3f70fc103e697687ce819b052c8f7403588460d92015c2b32219009e9388ca908cd008601a85e480332244126802b112200641128221004e00849c982eb1d660ff420e80ab019a03e446e8cbb262e1dfc4cc8881203a1b2406785d105f9070e23480d681f30334055844901f2108495881d90156088c1108cbb0eea1dfc440901d06920d4c3e282f31bc903e67d881c2804300ac010868501f1070e0b1896e81f31094191840506561c8448f930f11020e748ab40218d0a) (ReplayFast.packedGroup 6 0x125c756895908be116c22e832918363abc3e786e30ffa20342b58167041a07bc06c85b91da613f44b8850301d603b42f983a908ee167c25791ed005d125e7d890ef1316174c22c845b08ba26d42a1850709b6269c78d80ab099e1fc427a8ce519b2125c66f45439f6226d4877898b0ba6116422e850709b6269c78d8fd10156150c26787f118aa13d226dcfb108b2117421291dd0e4a25643e881a50fe6136a292c5330a4914d6253898a8a4b3ec422c845f0a4a027c27a898b100a04d429e45338a4a117c22e90468a4b116422d849398aa31242498c428a4710c40428fd08a1b059c06c875089eb117c22e87b88943117c22d84a086d710ac1b58bfc808b1cc402244f18b3a176c2fc439988be116c22e80e5073113762e7914889b702ac267449588be116c24a40678bb2019a263c1db08be11743dc83c70eea4a621e3c40508ba117c0ed87b710fe1c7c212879f0f061f5c307860517fa1c941e3885d0da913163ec856c8037107475580bf088e031400d44a788b2117c89486d31ed1114e072845289430b74856449da11e14f224dd14f27390a7e19b8ebc851311dc14f86c921d64f4434282891eb1125616e880f0ad511ce7a9868f08df21f43fb84d288af1b24390868521d501a62e6806888a7116c22e8ed1040d0dae3c2874706d5104e29080c1018e01d401743d3864649a21e3c60f0c12221c3748c7c824712dc0914399a1821f1a1b7d0e10f910dae22f845b02da15aa1b4c089074606ea188c20b04290c3613c8a0c86030cdc1d591d3223a00ba17cc2b307c60cf41748ef700a200ba17bc43304b60c4420983f1073a148a177c5d302321542171c38d1e3e132216ec45d08be1e7a167c43322a90b1e23b85a10ba2052c88c8f6f0a42030404a84ae853f1744917901d024e21fc94f8f6e8523143c257428fa25221fc3fc8272850f176c142c22303dd0a0e2168c5f22b2096c1f886e3263a0c4213ed21b03e109e62148509112509c621083231e2909b6200856684d3157c2ad8de084ab00bc0ad8161017e4dc20d2c41d03f901162d381a4803300640224039803200e2125c0190c35025600c80948037006400d4249803218620f3c01903cd090600c8852846f006417b422f8032202a113c0190fdd088e00c87ea830300640c0422180321baa10dc01905f1082e00c87e483af00643ef41c980320a0a0e0c0190f8506f600c8694833700643c9419580321e320b1c0190329048e00c874e82430064349411980321cd2080c0190f2d03be00c86f681a30064314402f803200ba052c6852469021e0e385bf25b902162d681ee8033241c00c406d87fe159a00cc3d3044e03bc00c8929020230f403688c51f62021c49d8421123e02141c4816280db00644948101187a029420f806d0109029600c80d11251021e00c89290442029448d83c71e8a379c45887d1059e198200cc08701de10c440982c1003230f2080c329003103be47b81011252021c1608019187a1b8407741018846034604280a5880a088416080191162110c34287d127264ccc20e88c48103405c0fb40718bb2164c2fc406d83c2107477c406ba1fe44a2034c5db0a2217ea033c51d0b1615da030c237207d017e6cd86231b05016665480550a9d01162e987350601010635e86810d7d00fe11e8824807303b4075802f0fd64d42003c2a900960a92002c221005e0ae4334908704d1000670c80011aba189c0028e0500d200046ae80071c5600e401f81011b3201e472488431e463d8425d878f044631ac636804101ee14346c08df501423dfc02880f3086e1f947c280d1060a10741fd81230242010e25381ee8083140c0028e05000235740038e2b007200fc0808d9900f239244218f231ec24ff442087e7044618c46348e4d0d66393c32780411c66125c7228ce11b7e041c6c08f7f0c361d92020d1ad09ea145c08390a0807f01a433b8e48800b001c71580691c9218c485d80011aba001c7158e49021a38ec0028e33092e39140368df504420184034884110923b541cc88212152041c6cc85251b01001603490911c9201a402c400180d239240038e2b1c320014702806d1bea000471d84991c6600fc7fc8d010416394201fc0011c7612647198e49000a381432a8e1900d2001c71588410086187c01f8d80800300047268e19000a38140368df500960884724865500d2001c715905100be21cc6c08e331b32028432382e300ea3f147d084dd05ed000672480051c0a195470c8069000e38ac318867300ce210c4208d991e4601bc07b8d81212a028471984991c7640ec0008fed04a9001670c80691c92001c7158c6b00e6001432686531c66126424d8e3b1c8a02040208e4d098a066c6fa829d0a5a1924728902927e9010672480050ca638cc24c8e3b093639143278e4f00d2001c71586810cee210c791878f10d636040208df5008a32d40eb857b09760b0472886410d3d010614e8c3e800b001403480071c56392431886731e2212ec0218e3b098a41447268d810082126c71984f11b3241747e282e31be901060038e2b00d2392400286310ce6010c71d90511b02210c7918e191c8a090472880411bea41740828d988087001c7158e490c62210c79184750a5221043f38069094612647228e33048233848008e511b7e37540de85bd023e1d8c6fa400580d239240038e2b007e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x262c4ac86d30d1e11bc65641559f620b7447985d302aa055c48b8fd1134e002c2be8399117607ec1f183e1083a3fc4293895923ba26d41e3d355018212440c0854287333ec416e88f30ba605547e889a7084a0b747d8809f1316104c47985d302aa3f444d383c70e4a1f443f9850f0731104e7d882dd02ae245c005857d08cd0f1e16e8fb10016027c4c5815511e6174c2be84250e4a1f443f9839925ba11dc973852120261294246849087333ec416e88f308b211744da85070a1a133a1a3c09321e2023401741f3830e12420abc2dd02ae0b747d888f303e60b1c45d41f385ba3ec40aa88f323de25642e9809f131607cc4d3841707320d1c0ff43998856114a1a3c1551f620b74479800b0afa140c23b92dd095e104c25241f387420d1a0abc1db1f6226d4283839882ab3ec416e8155122e23cc24a81f3029622ec29483c721fa269a0aacfb105ba23cc24a81f302ae052c0aa814502ea45d42488255136a116e915895882eb3ec422d845d01b2082c0ba8970892b3ec416e88f30ba6125478d89a6892b10947d882dd001615f424b8917092a119c4e144959f620b7424a89b5092e245c479814b1176055c4c583a1001615f422c845b08ee12749e884b5096e089c08c849b091a3a246f186fb0abe3a4224ec50f1eb1126e7d882dd11e6055411141638bba058c10a44979f620b74479814b1176055c4c592590e4912567d882dd11e6174c24a868f034a256224acfb105ba23cc0ab898b029622ec249c43b0e49124606080c7005d0ef622c845f0da644a443b8540858f143c16342dd88b2116c16e8c49188612442848c4e86df142c9e542dd88be11743dc82dc839b02840e690d3008e00ba16ec827004503ee371839d23f1002e299800a801f0ca422a400b801e002c3288fb11386269c07d917d122d06ee7d883a11dae22ea07dc45f08ba076c07d80d91dfa09ea07dc1db08be117407d86a121c644fa07dcfb1138603ec0dd87cf080a109422181db1f62117c230897105ba26d42d5878b23510b767d8802b12b20c948b1893c83770e747d88ebb1eae4bb44b840fb9f6203ec4d3917d122e076c22f845d093503ee7d8917d122e076c07d88bb10d20dbc1de85991c3d03ee7d8917d122e03ec4de8493026a167207dcf891f6245f448b8127092626f40ed82dd0f0609ec22e845f0f721dbc0dd87f11f62116424a80fb0206133c4da449588b2163c1da84771d15124e0ed849c87bb14742c791868753092c0f7436b830a16640a488a2801f3ec4479800b08be117482385e5104e1ff447681db11823ec447985092602003a0bac6a907ea2004280400f88b6117427e400b8016003c46f8175118210c41b585470dc60f240c1861c82eb002c00788df06d6076c24a84a10792059c371842d0a89003e7d8800b11e615347d8800b11e6003c3eb87f90bc9003e00588c106d610942a386e303060eec21a909911ae0ffc2208443073e0c8c46385f311a1002e1b584930a6a125c1ee819d08b2117400589930a1617848ad8829129a1fcc20e9147099d002e007800b08be1814306845b08ba10142a685930bca411c413882907ae1ff44068ebf08aa15ac39081750ed2213c348850b075203f427e43dd892e3ec422c845f08ba26d44d384a712b21a3c05d832909a61fec3fb87a905e60f743e344a79f623cdc4de8fb1094e167604f898a8a1b3ec405580bb03fe10744ac44978a6a3ec422c845d27c602ac24b89b50a1a161e28384ce8a1b3ec443489bd08b2117c3fa88090a761b2436984871315125e29a93e310d2125c2ce85090a19148e2d4863a8a1b117c22e850d0b0e242a286cfd10b5a116c22e852308621434761459da7c602ac1d444978156116422f845b08ba26b428584cf0fe220343dc856b03b6059c24b45358292052c7d885330a6a26f22c3c1db0bd511ce22c845d08e515460c0852286df3ec44de836f1315124e1b585510926161c0ed845d08be1e7c41485e30a060b1a2c3c493019a21a42a8854f120a23e420285928a9f052c0fd93550a9d124e2a885870baa124c48890611d5a4d544c189530816164c4cd8fd11e3604f406081810a4a3b4c4b5459388be1174194904707ae1152249c5510baa3ab4830859308b2116c2ce849306dd167622c845f12f23f44093853d0a12401a2c9c45f08ba17942539047106625141eb87d906c9161e2a685508af70eec8fc45519f62154448b81db0af626f41b79061131515ee7d88869019a269c4ac85778652108c92c8f448aa33ec483093551316129c4de814b03f6153e7f883e30182149c0c0802f07c2168c2a1d0d30419149621b820b04190dbe22c845f08ba1b4c1b7449d88b2117c22e849c86d70dac44b845f08b6149437185690e8e20ac7d885e5117514967d888bb08b2117c22d85251172129c455841b075e150c0b383cf101e201c29e853b024e1b248914543866e3ec445d8395086a153444e45259f6222ec87788ab0816194445785e50a4a20a475f871f0d920e742a1454d88be11740ed90468a8f117c22d856909421d1c1eb88888a8b0e541f190fc8a87167c3874525880a14921b5c53306d5149622f845d00420f5c82344db872a0e5c19e8261005d125e29189108753116422e850b0bca1514267436b8a4a3ec447989bd1f620ea41b5891687533ec4877898b0ca2269c21a83a1084a) (ReplayFast.packedGroup 6 0x209c41988830fb2109461d84410e561a841ce86e322a911ce11b802310661f64212872509422bba1a6c4050acd09c620282710ace0c8c1958ae50046109441488331d7e1f6493b8473269909c61388b0c8453047c2e38179098e0d3458f8023105a1d6c4148ebf0fe61eec41387fd11060acc20e843705e214244cf81e300562d6c2598237169a102c89487210e3e1a14343868b1dee0ba430180ab04520fec06b832f0732002c366840b042e20743da8139093a0cb47f38116893b002c04483a302220d6406e80e1026604ac39f43998d4a1c9c32d84fa846f0acc20e843703c6418c6ac91f503360c5447480ed01d608dc918434d8016103c01188291d7e1c84344871f105a1e743ad922b16b60bc4284899f073212745a6834d15ee02241d1822b022a0a5414c80e10caa01fc10b449d881e008c4148ebf0e3e48ac5ad86c908af45ac20d8337075e448c96d8353045e082c9724399a4562d6c1938af7069b0ee412d800700724b9411192f884db032c9354251865209b211bc5b3046d047e2e382511446275c21288a7140e047c5098023105220cc78287d9083215b49718a1a823f1014191811f233a17d42b38a290fa24f6c2be85031d7e112451642518b8e05e41a6849d09a610dc22b82c110da09441958509004630ec413882910661a844418f050fb244ac20c856d0dc60e645774457882212d4011803308ae20a2269c2c1098e134c128d1e10822109489085f524ba490445892690b0a1f3c0d7863511061b1c7f782512255134e191832b15ca21b459882332666221c3e88829225615b42f282730dc60e742be8f4b1685131e13c8b38896b1ddc3bf882911020e342f285e716b615f49d184a78a06112224eca79080a127453485090ace30ec19586a1264e293a24ec405064646742fa85670fa215f42c285030a163afc541844914fd0d3624e834d086e45c42088b1f10da14240118b170ace209c195888315b22254895434d894e459c3bb88290fa21dec3d291f30d12489c31a877508ce02dc20881d924ba09cc1a68b38894f09e4586449d94f22974202842506524774136867d08aa22c453f85030d9215f42c2868521d62a0a24dd34510020fd222dcf050be10d360058883063a10a415787c50e5a1cac168821f0d861a9c1a691a082f3171c0bc8a31159a2d8c04f8b5707421014211852b0d8e23943928b470d42059c3e787d508663aec441879d04f631f406c86e322c62214581824f0656022414a822b16520acc98f4457a48e2d32185cfef06161b520bcc5c708b623240bc444988ae1c7a0bccabf13d21014212849b093a2a4c19584491162159c3508178893b109424e8a3f1d5a2b1428584a1a67a30ea24ec86524fa2ada24dcaa1092f0ca4284826c88b7125c9ee845b1671125e55f8aad092b00a48ce448d81c60c8c91444738e4a11be364868517a22cc207fc5ef01fe03f607e810b2709119e194938a88bf1ccc885445b8f023d5a027c5cf217e111c027845a88bb1cc486c4153883642fc2e7906d02a6116e21a8287014220fa22cc43703060eec2798267072a114e0de82f88827173c02243eb8a4a03040c043d38dc60ef635082ce8753181c052857087330e748aa43858a0a1aa461d42dd8d3a3d52122cf5304833c741c64059848a433c02c41f58eea21d431591ca828b051496e41cd87da43120bac8270719055e3ba882710ea32ec91685e682ab1b7c96440858d9247e2005c2dd1f62002c0aa89bc8017002c0ec808509ea1f3a042cfb1010a22ec00585c7134e21b44c586df02ae100c212925d088205d41ce83a512b20cdc49e831b070a25c49a0803917ca06ee15c822282eb3ec404288bb0016171c4d3886d1316100c2128441073a0e9419b893d0dbe33ea0abcfb10b8e269c00580851176131c48b41559f62171c4d3800b010a22ec20181d908be11748189296810b3ec400585c7134e10940ec845f08ba1edc446872d010a1aa44b840859f62117422f800b03b21ee43e785c7134e100c21284410b3a0e747d88085122e171c4d3800b03b2117422f87b7111a44ac371839f25ee24f2042cfb10b8e021208fc42107a502164d38423001610440ec845f08ba1ee43cf87750f9e21d43c193ad18ea3d5c055897124ee4654390844306aa1a14315898b210a2562005cfb105ba05544de800b122e076c22f845d010a262c88f9128810b3ec416e809e80173ec416e88f3001602147b881f7136a107422d4085824e3ec416e8085134e05544de88f300160ef44c5841b029207f445d85ad0375021616e8fb111e6002c0aa89bd08624f8c78d85ad1d8607bc08f81271f620b7447983bd1316054c0ba400b9f620b740aa89bd11e6002c042812703ea055c4d381cd1386160445d8edd077a262a0e6c4310bba0ea42b741579f620b740ab88bb05ba3ec40aa89bd001616044e185dd0375055e7d882dd11e602140fa8edd1316049c0aa83bd137902167d882dd02aa26f4479800b0afa02144da85d5018e0304223906d07c60f844c583bd026a22ec0c0923f078d021616e8fb111e602ac0aa89bd001615f40ab85af0b5a11cc4ac80c5017e09044d381bb11760604042820f07d604940e641bb9f620b740aa89bd013e262c0dd82a284833ec416e88f3017e031400582410aa2270c2c088ba82af0b747d888f308b21174223906d083a)) (q (ReplayFast.packedGroup 6 0x146621289e713ca142c1c6840510523c5475f832b269a49dc89489db0d0a1b245e889e0838717bc8be8ead15760e344148ebf0fe6146428e85d321de163c0d28ab10156102c38f86c90386152228ccead15760e34414850b1206278c55e85850b2a391c71a8c551c7e1ad435b8e431c821a8c352868b1e2612cc421879f0a3214ca105c0290e49063e2ee84371d8607bc0c7820a8917165c2454609871a2b0a2f7d17d0bde1664756860915620dbc55946098b3210740fd8ead0c1218f628493ca8c370dbc5544609957a2aec120c241225113362599151099905fe0bf802e8bdf4a9c0a48339227a02fc01781890b9b166445145b1817e02a42d881a486af166430f9179030a4abc1ab8fbf00f616bc01780a10349119620e84648b87102493341b7803e004c0b04049809206da290c25b076e4ca2250c4fb0f31048e90a81c7010e4ee4091427d880609f2233d2fd268d09c6062802e80231dac00841458a42051212ec2b925b620ba118c3af2115075e04483a3037105ee219913681fb09740468698815b3ec405640fb8a26170a056c5cd015a05ec07d81d709420ca452e8aa101fa2ca20ebc17b01f602b413881d70462119c5438acd013e108c5ab847fa35211be3c18ebb0f9e1014971919488cf4f7451f8509004620a475f8f0524ee106430d82e18b464f2a118cb6314f22afc072850900461d3441481670eee3afc782933310ae31d480e83e308320b7c1708b5b024e1b245a6929d16be08c49a0907083af075c5b18b3914f22afc0718427082203d428492671b2a143c5ad41d7864629a45a38aad01fb03f42f7410b8216179a07dc17b015a03ec0eb847f16c5075e1948aa127ba2ca207dc46f02f602b401581d7065603ec5818acd16ce108c07291a90f0e1d2499e930c81f7075c20280fb04e1075e237802b0c1105ee056827102f6119c0eb84a1065229745948955084a0f1c28480230ee6209c41486a50d46220c75f912b24ee4d3436085438c6a150a250cb63163e45c453c41d783ae0cac2508a871606027c2128b57111e189e99e872c8943128422d862715de18a601184c5905220cc97184c48c4f008c4148f0507c64cea30cc6a5098f1a8c2a1445b8832116a250ca4f0a1212820ebcb6314f2008c414877710ae075a233c467098e2c341918b1e898f131c191832b14d22d1c5728023105220cc99987d9046615b49718b30878f215c78f838c82f702b4138846f02f60ca45b1922b03af0f1c5ad417b84e211bc02181d7080a2ca407dc023104e20a441988831d7e1f6493b86c9084a44ac07d8440808710dc159841d0c3e010c292820b03023bbc761404382f604f402141d796c62c7c01581d716b511be13880ad08ce1864191832b168e2c345728ead1e6e2cfc5a1838d10523afc93b934d225211ba30cc0ad08ce2ce458f8ead09362d6a293c7190ee90fae20481f0803b00747bf42b18d0a494a056cfb10159053e0a781ce815b186431380ad0b7e2b32056c6270c3218a4138842513821014178809f24ba2d5c3e787d111061ddc75f872d22521a943518b6907d62a1c0ec88a7197631d480e80ad069e002c15887c487d73cdc0fd8ff116520f8c8ee852716ce4d541f5463783063b5c9aa86318a4a16dc09e8faa8c5f0d1c8c546298c4e18649418b468c4f1864311c02924b9187e20e936a8a87150c7f7461b956e1b4c564444f8792113a30cc271220a17ea30ac41707923dea307c4fb0a6917ee5b185fb04e218241e3847f91922afa1e3c4370a12008c4148ebf08fe2c7c8b793c714f21b248308b4d22522d7c2d1814b1fe23ef429083c688ff3afc3bb843700561a7421d8a7926663c145a68c75203a0b7c1f19317024e1b245af85a30462149c3b6847f0902082c28f819b1e5d18262fd860904e118362f38f1d1ea518265b18b5b03ae2afc302c50b02b9075e1c688290eee3afc42b8f5314f22c7c20e81d703f62d348948b5e8bf7173426345eb8b420a222f1c7771d6d17368828270898f131c5b145c38e621afa2dfc423080a4cac22145bd8c6a1b54431850c8b3b1c547a645938a8a002a2b7c6c10dd2207c286456b800e00e200dc5cf00351546348854390a2150a10bc69d0a221afa005c00b042d077600581dc8277002c09d454d801641fa2a3c00b106d004600580108a8b002c3a0400d801600322a1c00b103114d6005881c8a67002c7f4450d8016206a280c00b0e7113ee005873e89eb0ad411144d38112044225ac5a50e251276369934288e73a94088443b886e078c34e84190566418c8428d590c0603240cd923111d10a8e7538cba84e33ec408f4179894a199c809404f883a013a08fc1790b8e047c5188b63013e2d5c13882a310da2a1a151cb63013e2d5c1d0840505462ca436386a123ba2d9c21d86850ea910ee04f8b5707420ca421d844485df020c148c4770b3e0a42151c09f16ae0e841518b69086e101420e82b30056320c5b385070966109424986c70e4a1a1435087d11dee23a43f98ebf015602fc00f8521099e49dc23486c905dd09c608f85c716c62d1c2028a310842027c5ab83a1064648ea114c69d2429047e2e38179023e288c20284951426142401188271066220c3ec8437084a159c3b984410e560cac350839d0dc645544fc411f823e05e4114850904a210141388437069a0cac2398ad90046) (ReplayFast.packedGroup 6 0xebc05843e780220ed4307838d105220cc3ec863b07ce18fc21284051472110493e83a514650f9e3bb929900664eb405583e703922ad425f858f279518ee3bb8a3b248e1982307c38d1e72209a236c8330fb220a43bb88271d7619142368ea08b77456c54d45958bca4bb4413456f8066336c54c4175a63e05d20abc41102ad004600883b58b2a1bcc1da863a8a4310b41da90f707c643121bacf5315a104b609681b48343068439e40a98cd202a20b1c41d02c50d9e1ba836688cb10cc29043c1878211922a6c3cb1e490b7639982dc896b1cc425a4287886a0a1a1f7c58107dd0ea613780ac86df01bc840433585662f92124c43310b1079e219824883bf10442dd41bf882222820bbc57f03bd05a620893da81af06740df40b18832079a052c3a1014a124a032c40507510046284917d0aaa19ac307801100ca02c421185e7105220cc75f87d90e4a30ec9c8865701ae2574596934d24ee046e343868b0add035e9c88c3b0cae179c4148ebf0aaa21bc06b8967167a4d3493b867b0d9e1b042a6923881af4e4461d86570846179c4138ebb040a05a441987d90e4a20a475f81db0aaa10149a692770d0e1a2c36086e910ce0cd4299821d0f8902c6554860d01ae2a5a032c9df084a30ec9c285e7104e20a475d8ebf040a01941b74011802202c421185e7104e20a44198ebb0eee3afc3ec82050e4a11b45328a61273a183493b83af066e0e9452986c919f62912058caa9146e109430688650bce2a5c552882910661f6422940118022277a01dc3a107fe1b1a008c423141e22944e685e7270a209c41488331d761ddc3ec82051d464eb42b6811b00ca05dc01d80b10021183e3358b350c1a035c58344538832114c2b6446d88063a8c0d0919488d711b4235860e8cd71d4c2f34661947600cc558465d943e1834500464599b600cc5884453873a114a18dc42106363d122f1c131169512e613c8b070c1a2cd2052c0a50d8d0af625c82bc820f041c6a945798dfe1c242bc45b1880a008206ac2b301a9134641484539d7e114a137c0d704de4d6a229d1130bc5041635484d08207369c081810d020a351206ac26508a603541fd448380ba471434291d088a70cfc133845288fb42ac900437393920f1c4fa41639f1a09c2012c025002e4cd40b142d785ae476202bc1d500ae12aa186c07900de0aa2137c73301ad08e61598415222a3c5a110cd691ace06c40d78d4883cb079440a41c395c644a456e419985da1914173418f84ca06647fa40a9805e09c40544159856a16c207fc3cb266d035e06b80ff0cc1035e0ac80d7067609bc831819b08fa0cec831819b0566106424186b90b2a38b41108e471c961c2c000871104720dcc6e04165882205920acc0d7061a09bc07f81c302b2142432e41598b1e05640c7430d81ae09bc18690630676066c911430d84de0acc06b90630832120c19d8595061a421430191d1060d0c3635b8489037905460a886df11c109be06b826f0619199607a85ee82cb221c0b2888c861b03fc1868661838614248be865c8c731d4c2f2430d81fe0c3428785090c7119361398f1f18f118e68be8660861b14240e180ff061a17a441388291d761ddc8be86390cbe09ea186c64d0b0a0c32330c0f50cc118e655e8a3b13c618e455d46619b2a197e07280e7154d0136252804d095911f634e86b882b311f40ac4649866e0ebc63d445b883208cc1d5926f1f0e116a2cbc6c924ed09be324826e87870f0c7a5445b8832440a188c667095903fe07f865f08b6035a07fc3110cbe03fc06b83430b2e008a32fc1c3004620cc3ec88291d7e4f7406b831124ee4d34364868517a249741958a3286230a7c06b41ed8966141427e40d78386197c06b81ed062214bc01188290eee13249e4812725be15ee4648aba8a5f232451d431187ba07b632f80d703da102401188290eee3afc94e803314421c7c36486f30af507b60e1865f01ae29dc2e0802281af197c28481c314da179c414877701ae0dc442b8b4881af197c28485e7104e3aec5a580d725e22ac206bc65f038629b428485e7104e20a43bb87f301ae2d2475f82791656177463c91cb18ea32ec50b8685024e02ac0c2850f1dee0fcc1f191430621035e0ec80b9096607b429780d68cb30c8c32c465f8a12197a1b8d2c906e24b7a32dc4250cb5197e2ca93ca8cbb179c41488c91d7e1ddc51d83c705fa174455d465ba5c61102329c4810192138a081ce7d1b4a040c6b5464d96b20f1c53b4575873a15d2325cab1157a0a3c4f143f381924c2c1f945ef8bde030c017464987822e0a323c41d005e09c40a381fe80ab0bb417580550cd10a7e1d7829e8c8316bc84445ef8bde00ba31fc4250e49046625b81188c13230c2f4436780060d9a188c437062117be3348ea88a9306dc804816087230cf41c84519818a08d4175417f831205fa138c0bf04e1070e46481c286df220c63e8ebb1d4249dc9a686c10c6a0032120cb2b166e090459a420b96b244a45a441c3838617bc8be8ead0a3243bc2c784250a920dbc1058ab28a930dbc4f245199d5a14642a481e10c122b0c55982730392165a304cead0a3215241c685970a1630ec1c688291d7e1a8420e82b3269a1a1477b84330fb5165e41987d910523afc9a6927724ba467434286c927122f445524549884a0ffc39283a10fae00843fc85850c11))) (q (q (ReplayFast.packedGroup 6 0x90e369934a827310d420e81e3048501f620c81e3086a0ebc19b912310460df480c823f06ce065403e40f787720ef206ac3cd179102be19b83ab04660dec3948cfa8147106415983630711015600880af01aa0cb402a838d10661f6419d88291d7e201c413880d015a142c1288385066e106c0f093910dc6160c29c83af06b210d48278f49031a064c17c83af27221b8c827818d02ce10d487783370836078461d86a10dce1b944a08acf16160c0420292770e42145c1e786c90d9e1a14343912306fa14d428082bd024e0d9c09c88412362028c29e80f709f23c346b8435987ce0ec202ac0ad0a1614e42c1838d10661f6419d8385066e07844148ebf27221b8c1d781c906b2413c0c6819304e201521acca8b0b2e33ea196c0af071a20cc3ec833b10521ddc91b850b27221b8c12880d5065a290c124838514a50cee1d28450865b02bc1c688290eee48dc41584711d7e142c06a8385002202b42c18539016228dc0da84050e422914342845a85f309247f1821b06fa448c411800506cd08f639d850c80fb13d482740558bca20a475f87950dc6109420c840524ee1c8401086c90d0a0e74891835305da01541f6901b00fa426206ac0af071a20cc3ec863f10523afc2858c3b0d42004405693910dc6160c128842501aa10142d88659073a0e9458282cf06e903560578405015e0e3441987d90c7e20a43bb92370a1630ec3508011015a4e4437185830a7210940108659073a0e940dd841d01aa4c9c5528607086a1a1415a8519017e088c26d40d5951a2b74303868501a906ee5309327148d06e61ec835882c70cdc1d591d30446317a057c23d015e106c00885c7015a142c0f0816302ae160c2dd8435066e0ebc1bb8fe325b6086c411837f06fa15d441740af8022171c05681630a16160c19d837722b6142c1c6882711061ff42598399015d00e61dc825b000e00e45f281bb25f102be178838d10523afc4158471105a1d6c28585831292102c303871f0d0e1a2c366800b0a021ed442080af15a6151c196867104b6396a057c08907460da40dc8133025605bc2a280af05f10dde28584b885eb0bd49a3433ba2b62c4211ec1630022171c05685830a160f1c6b741638b8e058c11e42419f324c1c0b0416382c60044056841d03c2055c2c183af066e4a6c11f8241086a40640ca904f0326063433482711ebe16cc0d2424183c2072419d416380220e34415847102c610740f084350482090e15980d50b3a1a6c0de819b2529090600880ad071a20ac2388827110620b43ad88291d7e1ff4285841d0582160c1218b2b048225842e9840b0c0e1c7c25983990d0e1a2c366800b0a021ed44208377065a19c42cf8e7e86ef02241d183690372049c095813302de07fc2a280ab05f30374088424380220a0c0564163883a02b40ab85831562192c2e981a5088e058c0938369151e0ee413082a9061a32c419a8397154e1b8c97a40d5856610d420e81e11dee0ba430180bf01aa0fec18780ed05f108f600885c7015a090c2c185e5105611c41fc841903c610d41d78337047e40640ca8f49036a08f422d8cfb04c61b640de423d878e29220dac435075e0cdc11f841903c640640ca9099031a064c0b38f4904d602240da812722460dec36f8377047a00147af43f987f20b8c21a845f14920ee41418a630566096c2b58be488bf0fe417185830816181c34385e510523afc38f86cd0d16236c285882b08e220b43ad88270ffa220c04483a306d206e4095813302ce05bc10684b30732036429a8111015e13ea1fcc3c714d9090e1e382428763183454b43198b3e0c6215ac2ed05d60fc415a823504460e5219dc5e50ea62a9a141c5830c71090e53c8a3b02af10ac10840bd8f9e07d47a24011817a171c0088a1f04de125c50140b183920fe40584011817a0ec413780110506063c22f84250676055c0c8824286770ec405e80110506063c212826f08be090c1d093dd1565090e014844083230e941d08aea831f1bcc21981e108360ebc0f38337067608c40c78fe301a2064410d92bf048600bc1be857585720d9a22fc40107fe2c4a1d8c5c7017a004422f83b08a0b0224193860888bf09bc58d92ff02ae142406c8af301120c9c47743b1817a171c2bd4283850602f41d8826f14b215dc8be8a3c885f1f3c1efcebb24ad0ec605e8283034245f4137917115390a0e2e3826f017a2c6c8b88a748343100c21183df0bca00840d082d8835700cc5a441a9947a00cc5594175940645bc4e94157832e1c5a05ed17d0179046e1d88282817b06a40ab80bd13c61554282840511324e4461d85e70cae20a475f871f02361c8205ec0110352055c22f89dd0d1e3d4c43e87f70e6606ac4e380bd1a1d055e0ab81a90a0a00442f3882710661f6479c92ed0aea19720abc1a9002210bc3998f2702ea09144e5852102ad05d621782b302e906a61c68605035209bc00888291d7e19447a9850b10661f6454d834d0de60cac1f3456f88663dda25fc6ad0d790f9e544824907cd11b61248a8887cf18fc54c43c3800603520d4c011076a0f9c0d4846d071a209c414883311061ddc75f87d922561b8c1e18f5314690f0e94c8cdb0ade15b454f83a50b1e0f0c544446d95360a4c51d41a9871a209c4198ebb0fb211b47508405232a06a41ce859488db209c4148ebf25da0ebc23693be8163) (ReplayFast.packedGroup 6 0x19413c807d023e4414595411f877e047c59a83c5036a083c0fd41b5823e2cd458381b503f70f1c53141b5823e2cd4285841b03f60dac59b80ad0afe456a08fc3bf20c2298c8b88399160d01f62e3827900ca2cac506800b141a078c2ef829f023e160c45a8829105610d419b83af100e3afc23882bf083201f411f9019036a1b64068819515be098c04542bf875e0cdc21a81e3160e4dfc8b993c70c0e298c364868508361754877835322460afc59b81270a2e14f423484e707ce1242224c50f0b1a112222dc2a5000e4dba03cc07922e9113641292a2856332ec8e580ab05610fe60ec85170afe05dc275856887db15fc8b943e7a72a45d21ecc5d1038e11dc62d9214857f171415f43cf8bca20a475f857103b21044303871f051a150a1e6c6df00f90ec631a8550875715f42bf844913a90e9e093909c871b15c4363872d035e4ad21c4c425114d01961c48495071a125c582838900ca29847568b2d0a160e9a032c389075201941d3c5a9279501961e38b2d084a140c032857d0afe0a24597430b884a0c2a1c6c38d073310641e281e3086a0cdc26a823f203206521c6c29f015a10141e284250c460ca426a86e322564e445f988870a06142c2be857f1d7e2c242248b0a861710147a884550a1615fc20284430cfa22c43e788830615083e0a4913d20da031405f85ad0302083c91e81ca861718d4757872d0dca0c2a136c0850cf908ce119826c87130e242ef849514160a7c08f838d105220cc75f87d924ee4974364807d27010e361c685e50bce4f5c507857d0a062844877828913990e261c4800b097610141cc895d084a0e9c45a8583105217d43038bf30ae23afc19486e70dca19ec2a19276874f0ea424b8b048733002c25d85df053e047c45a858310523afc9a692770d9218d403e8425080a11541948bf30ae2250437386e5098d0e262ef919d0fae1fe445a917d023d0e160be930686ff102c75f871c86f712c423485d6850b10d414243779b6e36a40d38d4686eb0e7c2264367867a050488b436387420ee470342c5858a03421accca52272139a1a8c4e309ca120425b802e81f303e4220421f830a16640e941cd87e207320a6c39f1c0d04fe09f814d005d087610e821f0f890cb6208840f13950c6e3e083a685cb4d143d882e4820b039c208810486031a1407d42c58866096c1dc819526510a0e4e4839f139d09d636484b484bb039435090ec84af1b4c13a423d8822217a11cc32b0b7d06467d8819083570f9415c91e483533e2c3ed9369047106462e38191144a28ac0d4842503c600e44fd81ab027207244ec8a1d073e23620d5ca090356027c50e41ab807227ec1928401084a0e7c115843d0fa21e8c16a41a9832210cc51289eb03520acc0588405143a4a1498f89fb0f9e0e7c8ca41a993d606445128a2b1412108c3478f53116221d419292ed077227ea0c8ca2b09362852094d25b225502be0578d82817b27445108137142d02be05d80b9139501fe9158a1e80ab1b2403e400b801602f4008807f015e02b42c188b5105220cc75f87d90f2a1b8c2128055080a17d493b80210d920e7420d81e1086a0cdc827807d2246208c1be822306ce0ae48ce8329161102be03f84250872015400880af0b06055c45a87950ae220a437186a1080a17d475f8607004249dc1d78685074a1b2454882cf17a24e1a057c425158a10141d790ef16ca16142f286fd104e4bb459f407f884a0154008807f0602160c45a87950ae220a441986e50dce3afc3ec863f12fa101493b934d088218d433d81910a0200e44268b2d06361a4203fc07f02ae22d455988330fb218fa03fc42516a2095c562400b817a002c20d81e100aa004403f8583116a055c414882b100e3afc2388129077e0cdc1d7843521de2d640578b1b278e1b24891837d06ce208c141825d166902be0da80af15e504a60088abb04fe09345548a9d25ea4f1c37186c90c420d447ce848680ff3ad45ad400b80aa0044094800b0ca22d22005c8b510523afc413888302ae06ac11e865104162c6c328800b0b06102c45a88291d7e1c7c36483a315e600e459a92f50dc60c62005c5830816181c34488b510523afc38f8651131e20ac238882d0f3a06a4178803915e608ac193808903ae0a5414c816f0caa01fc00541a9916a19444138883035108f63288aba8357093455d813903530fd459a41298ca22d6a05ec12900aa004420280bd14fe0cb42c188b5084a181c414883300421a1475f87d9074a0e8438f8a4b14de1b2401c8bd114ca0c6c52c40bd880a02f420288b510521ddc01992990b061e5437286e71d7e10942b881ab24f210942b8860703521c7c33d89510b7906ae4be86070e3e19ec2de40bd90da2d443268b650dbe10940d08ac500fa2c8c05e888322561b8c0d4857d038906a621284550bca181c41487770c5504a618088b510523afc3bb88330b0606a402a81ab06860efc4c78a7503b210443268c751976472c80e8b59024e04a431a86c9075e01f41c08b1b058a1a2411e8b35007232a42f6423d88524bd43e586e50dce08f20d5c301116a20a43bb80550b8e06ac53a4301802202b20d4c30100aa22d4196882710523aec3bb81a902ae121455d41a9a31e06a2196c15714790c06008805514fe2d6c0088055158a1ccc18090e516a10c0601985210ee90be61d083ff0879)) (q (ReplayFast.packedGroup 6 0x1de2bf80ac804f15fc03540098686054400280091d3e009a004c009000a012e0a4841b03c20cdc21983bf11c10026464800904fe012a004c27f001245c424b8a3a8097002400283c5153e28d454d8411084a05940b4912b08861b8c73291f90a9a02641bc82aa807f0cac1948a428013001419b818300ee0eb492a8ed722f616dc075813f039e072c092852500961be2002c005068602c40a84005800a028c877803f011615f4004800b015e076c1d783370686054421985290856431411f877510ea179c1968721038a1b8c7e08c7d21ea05cc2ac8171110e22343db828d097a04ec4e940af93ca277414989c681470d0c0a8800500220024005808b0afa050c05181e1083610cc19b83af1fc6431410d8827224608c42f3847d0e1e140c0bc40a38012001400580110116050c1a1815108660cdc1d790c5007e209c051408b86860544002800900161794413882911063afc11b842b05b2022c63e40058686054400280af0afa0ebc0f381030a1e1c3c37681c106361aea0a1c9e70afe27a2057c0050afa0d0c1178150800b0d0c0a8800904fe00140578142823f076c2f288271d7610ac2b88bf304f6047c33c414393ba1d9c4f140058686054400285830286063c0564143828600142c285830afa0d0c0a88163034205541178a8282c700242c18585068605440b1815582aa02b20b1c57d045e2b220a1c225000a160c2c28009028615f41a1815104661b7c2198337075e079c86288270bce140c23b8162846715f42ef84f7045f0ebc081901482872af40aa8abe800b0014057c5e5104e3aec1a1815108562fcc33c808b82ce02ba002c22500120d0c0a88233000a2a6c21285b10f2a0e94371846c800b417c0a1916b083607842f288291d7e0d0c0a893c70d92022c21285b10f2a15c41ce86e30d4210cc19b823104923d241be92cf0009022e004905f21de106c0f085e5104e20341a18151157a10cc19b83af031e08c455f82b9045e0994896808b02ce1dc2119c2250bca20a43bb84bb00120afc1198a3b0dbe0e9c63a42bf8bca20a475f877700120d0c0a884250bea16c43ca934d24ee15c41d286e30cae19ec36082bf0c560f3a15fc24914650aee06c8504846f27947a989dc84630cdc2b7800306f908961a1827f02a1040e0f386dd0db2086c03fc2250242066c84d40098686054400481e3039101362cf92c680130024026800b00220d0c0a8827f015a43bc01c8373020601fc2848405064a159a0b1c5d1279e4f440b184de83f710941c641638a3e0482057c6e30461028e00593d7144e27541498a0480bf1bfc35f403f801600440fd89d680130d0c0a880390a120ebc15d80090686054421b836b01da058c9454009875e0134008834302a209fc005843700be03ac0768509057600fc0518305057e00244f6825113e500269d9800881470d0c0a8803f01da03ac0058305015d00fe07680eb083208dc8838f3f007e028a057c34302a24ea41a080af083649d41cc40af801602ba1a0c00b06860544284801104fe02b435b81030bee3d7c20d860d02e90c161828387254220bc1b942bb809a00441a1815104fe02b400581e30d920aec0e481028577179c4148ebf278d040e4f68a0106560c2a02fc509009a0aec02f80110686054400584370206058c18a830f0d623ca425490ab00123acc1a989ec82c70e1c0b1405f8686054421b82bb00be058c18a830f0d6a0d0c0a884370e1a0e3c10641638686054421b83f107ca0acc15c816306810d4e005860d13e90d06418820c80bf0d0c0a882bb086e0e1c6a783150d6a017a15dc34302a210dc36e86d903360c5415d821a857f3cec7ff410d86820d4a026c34302a200e41d7834302a20f04026834302a210ec21b8e1b021a357c930850f06a6216c27986d906da0e02086c50f021a38f2026c34302a20f041a18151053e0cdc1d792db03ce3cac21d850f07a2026c0268703057d0f461e886831f4247621e8c3d10e1246121e8c50f230a49948ec43c1866e10dc0f1841b08ae0efe7f1821a8733106c07580ed045e11321c3c3f107ca208a1b5c09b057f4d9c94640af8a12034c057817482c7058c19b841b25b60afa1a9c50f097e04847aa407380e6026a18dc47903350afe11792a2847f4314413423395362af42068a3a83f707ec0058293140d084618e8fa483f7002c51441b5814200ba0a8c27900fb06d403e910500fa01940fd823327ba019403e81fb0466106410881511555084620283c5075215fc31182110c0e4e2451b868517ba0f02119c419154e08cc0a88b36846710ac0ed896108320f141d4857f27ae145c5f9857105b20f444149047066e1b94373867f02e605c406d88070c92298c0a491ef1a162cd4364846b0a75084620c84d10bc907ee464806503f5083e299831a83f72a9c9c3862280fb01f40dac06511922a9203eceb500ca01f450693dd13bd047e2b2838680fb019400581b503f601f40d08423042229a41078585023d083e211821114d210147da826f274901f60058a630c9a055c03e41fb836a002c5538a3703f6160c2c28aad06e22aaa0fdc4030bca17d4303882910661ddc3ec84530c562a5a0dac1b521de4f7459b842b0b0a197c1e841b580162a9c21281b50b0616145568155155506d655385b10bea0e945458233270d047e0aa8a6680fb2ce40aa8b3680cb) (ReplayFast.packedGroup 6 0x4ee13c8187027628420c3c27900fa01941a18035083a009c2848023086a3b5c1a69391105216b419586e31d7e07f40c381c2804f14240138b36827704ec03e431b905220cc3bb87d9006618fc1478a76860b2d641718a7685c3060c77d42bf8efa00ca158c023057e20a2066d071056101f6464827900fa03344ef800b051e2aac1708a37068a0dc455642e184f2232403e80cd13be0a3c0a28aaa819b09e4464807d006a033451b8023098a093455340cd919209e403e80350752040c55585a310d2033430d8aa685b3278c1a28ab085a70b2c93c8a3a85972ac40818abc857f3afc224408d811a050a155c07d141a0a3c59b428d80fa040c53340cd819a00d213fcf37006902be5068a6327920fac2d08477024e02ac0574187876e0e14138818722c109de4e884c9143d0046008826f006906a615981a882430484760414580160466287829108ee167c0a284a500ea12447ac811925cd09b62e9937284d31de4238836884af3a9c1f5424987fe0e7c195843c847f184c28785a908f108de7db90c903f108ce1f193c0846302f42f1822f825e04d453b42258a2e095a0f6c55703d9087e52b8a6d0456292210dc5830bca20cc3ec834502ae18fc51d420b874200820f3c10314410746413888307ea20cc3ec88290816283432d89cc83971dd443a92bd1d45071609386c9234507062048829262220ca0dcc3ff063e10fa0d0c5d106a1063e2199152830b14240c8417d80fa2cca0b4c2c1006905960ce80048017067400541518a06179c41487771d7e0ac411e40958a120592035c0951d9600ba01ad10502d2054401a806b001205f458d8a9b1622076c28585e7104e20a475f840b22521c7c58e86c90b463ef428a912682fb09140b4815100d615ea0b4d3dd02fa05440358a9d0a16002454c83ff0bce20cc3ec8659152e0eec212806d091e05a461d418183720b420bec329084a0d943e7888322561b8c1dd826c82d30f4c7324151806a0544004806b0046209c75d92f110523afc5589129058e2af20b2c50f1bd505460a882c700690546011849700d6209c75d925710523afc0048a9922522a7a010c425004100d6464803500d6054401a806b0a5d00d69ee816500d603d4014803500d6002454c919b0b362a2201ad171006900fe0be8366806b059406c800902d2108c1038ebb0f121f3c446803514aa0ffc22193a502e600fa0b4c06b02d105ce89f86a105ed05a624b8a3482c700240b1416580d6059429788c902a105960358165080605a49ee8279084a2a5c28487730ace1a848b18e6482d345c40b2c06b092e232451a415581320a420a8d1711535050e1dd818703a1050675d8883069619e209fc3bb26f210cc1c2802e815f494c796406b80d602bc05685dd030a1bcc7e640af80d604fc0a585a3015d04fe2849105028605440a0800902aa102409f82e30ace0cac1918ad500722c220aac3c71625050e0a891050012295452b83ff0ace050c9d24151a2de44140a0824504a229d20a0c5090282179c4148ebf00d605448e54141828214242aa806b05c2055452b4141a20a05020aac3c90b4611dc28781790a450506284806b0012050420385e710523afc39081518d0a048a0a0d16f04a229b2091c5a1024504fe0048b1b05c62c4208dcddb1cf2157473840778a4a05040e7406b80ee046c035844f02a21424128813e82a32cdc7698b1c8237028c03b406b80d604ec045406b80d61304056857f0206046a051ced703060eec05185ad028e4d7c0fc411b80ee10dc28485e1104e20a441988831d7e1f6431280091f76054489586e3023505461058f531621046e00484250e5a008422a83650d420e7419582cf15a102be1dd934e80d701dc00485d50c6e01ac8bc9177266a0f840fe849100de01ec8bb83e1030a323c0ce821f079615e46e293751d0a39646b587431ced01ae03b80ad0a2e15fc31b806500d602bc093912e815f140c31b93550baa3dc422380c107c2060410691db00de01ec96640a39dae060c3184077814601dc0579171027d02be05780a300ee0544004917100462c5441388290812220c3bb8ee1024e060c1d981cb0236419c0ef4151a2e22c72057c0a300ee02bc1c4813f84f22c2a057c0a300ee10941c4803915ae142419593b6814701dc52d80a3191e125c53b40a380ee296c0518a77015e00242848023086229c452d8407104e20a441688830f461d6c0c18ed722f6055408d85ad0b7203643718a4d0e560c9c11583d502260b4c91580ab05960d6453e40a380ee296c0048a71084a0d943e787d70776220c3fc912b015e060c3718397150605447948a4d0a120e7c13485e880ef01dc051931700ca10dc0b2813f0306055437180ad27ae3c841fc41658012323c0b1d171162104fe00480ad07da2c42051c07703b2028c032929d0eea1ddc441882927ae02b4212912b0bca179c39686e30afa3efc28a84ed0f71028e03b8183262e109400483890a124e449db86e306560544568407782c604fc03280a3191e01dc3a24163827e109403283ff08724e9413b4151876e456209fc4c1015a130421b80770bca20a475f8009030604fc894815082ab0ecc30e415194da14241d981770dc6187209fc009027e0ffc2848567028700e401f413f892e295209dc065020717049eb40af9da6299a051ca571da6298a045d17d0159)))) (q (q (q (ReplayFast.packedGroup 6 0x9c287808f00ee11dc96484890db61b5c03f822680ef102c0018023105201dc18d408f8006142401193cb1052274403bcebf0e6647aa016c40b0006160c28783610755006600780050afa000c005801905c600b40c28174805b002c016824d143d00b6005818527950066005800313a6091428589cb279609344e8400f806a00641e4800e8033006403b803504de023c002857d005a00d401380af0afe143c82a86a10d561ab411f80d10a1223243b98abd083e060c1dd84f2811f10941fb81c10d42179c281905480ef00d4013860b003218a401a8027000a006420480af0afe000c18285090bce20a43bb8ebf26664f2438f919b20e20712016c5d108ee05442f54019800a15f400c802d006a09bc010402d815e15fc01a8003005a0b7453b402d8afa18f2010c4770522143c0479055205a129200cc005006a009c305840b006a009c05782b30afa000c28485e72796209c4148a7511061ff475f84b30e3e10cc1dd86c90e1e1b8c393848f0d420f5c18a87b901b207b2008c3bb005900162e38004801f3bfc0134005804200142f284c50bca20a43bb93c9024e00cc75f8003001e407413b86c921390016010801900420044001840b001e27442f288291d7e1c7c3648077012a02b4002917d147502560018027043600e410f9359012901de2f2882b08e2000c4e880270752086c01c8a49074e0da2010c00f0042009c01a82b3000610cc1dd8077084a17942fa87950ae2209c19586e30d424bb4167818f26f20c5451980eb08b101de00785a30776009c00185e5104e4bb451d802d8306053c03b40218bca20a41dd85a325c6387a008c003001600644e8400f8006009c2f2882910661ddc3ec8021081200cc1f593c9253a02ac007860725c6459c342856d140a3c5c05e400f8bca008400784c5006a000c2f288290eee00841f580ab005a102401380110c0e1a1408f82d300724ccc83885308043000c01080190e8a171c53b4021804e00d405780f707fe10940108571073e1a8499380ec81ef00d400180270e8a182c53b402d875202bc2f288290eee00cc94e91731409006621283ff0006009c3ca80210ae21b8c1ce83a1077a0a0a008c027002202b42f2802d006a00641ff8425004215c41cf86a1264e0704076c0030206293200cc02d001e0062016c011015a002c001810313aa0b8c5134019802202b400181030609003e09d80268007000c0058119005a000c0058027005600640b2800f0b0a125c58a400f805a003c001800b004e00ac00c81650bea0cac194806d80722b42016c003028a003c00c800302ca00b42c28561169500b603680ad0032003c001800b004e05942e3850900562c4497f8039005901b600785610006003c0058027005600640b2897516962c447dd82730a12181c416882b02ee1a34344875b08e21b9c372853500722ba4044850522fe038406e80b309f605ac096402d81b21414574400f800605140138003001600ac00c8165005a232455a8a99084a1614200800e805b009c001800b005600640b288c915622ad454c8585081e181c34287331ea9006600c83ff00060e8400584250d8e1a84287939b1f05006632880030016009c205802b0032160c05682b1051e059400580270a1e14244648abd00722c749bd8af48033009c001800b005604641478b1d000a2af400c80ad004e142401c92ff05762bd200cc28f004e102c0028abd0a12181c34489970bca20a475f871f105611c4416879d00722bd41d1808906d2075c11583270a0a04cc095816f05320a5406e86550b25001601685e48007009c0018005003201b450b80ed0056125c4ff40ed8006001400c806d142e009c0088a19015a142c8ee830b187627fc19586a1264e27c2036c50900060064002815d0ac2278200cc00303a200642848425004e123c3b9806d00fb1b8c07b40198ca21424001807d015a102c01385e702ba20a44f18ebf25fe1c7c89480ed01d61b2400c8a2080fb000c0f3850b0416194403e420b8ca2287a0f3c65103a2179c4148ebf03ce01f6001811900f9079e001865126f90746013843300060acc0158139030a179c413931f03a209344f1406d84a201b419589ec800723240018027006a010c0e8c425004e0acc20e81e1086614243b986a1002b4c9c78481430fb6099413380151e7e06642964003804e00d40e88043056610740f085fd156205241d69043000615ba0e8c343006a009c02182b3083a02bc21985fd059600a60a5826d007e168c0148270830f0acc219859d0336050e15984330b3a3c2413383c3037a0ba209dc60b006901f600281e7142d01962e9814b04da168c05f8433007e191c014d28b0285009e2e38027001609e403e8065005204ec1ff83a1084a18fc3e887d70eee3afc3fc803304e6299c2d885e70afa129a09dc029004e09e403e8065057e298a014c13b004e01f403280290c7d04ee09d8027033a09e403e8b3907ba0aaa09dc0270b060514013819d04f201f403282ab07fe082a013c279004e02bc509917d00f902be1d48034804f09e401380af220a27348b8824d13f902be03e8561004f01f4032813b004e07440114027804e02bc2d1863c815f00d4013813b00fa09e4032818700461a744148777015d009e09d807d04f201941468629004d061e53182e3166904ee13c813b04fe2834284859f2795) (ReplayFast.packedGroup 6 0x2c82047c64f1021023600191e880ff000c5909363169d01de00191e680db000c9a9406b80064b5a025c00b015a012c30f8599083a1bcc0c5813f0c8202fc0fe404b801602b4379804a80cb176426e404b801602b41ab80f5001602b430f815902fe16643209169083a111c2458147027a02a2022c2670a5900a60018b3b08c22b02005c0290096002a014c309001600a400180a30bfa2ae45a7804500064a1411c8af0808b15dc58c402980161854014402da32e1e9c16a40298006002c0518029084a0114015802d00ca399454a839f099604645654065805600b42bb800300562b6c195839f05f5011600580a3005210940228043081615dc0018b2500ca12cc283825c80cb000c2df832b05ee2b6a022c00301461094219840b03c21074159859d004601940228a9515960e7c369883880cb0acc20e8064808b000c217824916024d24894404380062a8c9158ac6806b0f7c43a40298006002c0148b2124562d742ea80a3158210ac1dd8433006a21d475d88830e561b8c9bc8385092203949ab90c6806b000c0148b2124562d74894811916c100b62ea83bb01fa43c412d918b09220a9422d8347194a4b9405384e68053000c00582b3083a10cc01686d300522d82016c003001600ac5ae84b300862b04072840b0856076c38f88751d76220c3dc82030aca1caa011d32704b603fc0cd400b8046002c20b842d2281002e011914d001600b42e78b2b006a01145524035a29a169c1dd80350aee2c1201ad14d02023b3411c8adc805b441401185cf008a00b4011914d001600d42958ed3153100d68a685a7162245142708b48805b0eec01185a702023aac30f80bf003e01aa011c00b004605f4013c003013d008e3288003001600b476b80230b5a1b8c76e8b4f0842009a016c0030016027c0018ab90a562d3a013c00301ce1aa4397888b0f5e1d24108934526ba2c6200cc3e123c5002e0058413000600640138b3b001600b4587922b1682153c0118b450dc63c04894402d805a002a013c44f001500660058435030645ec76b83bb09e616b42dc801900461bc40138f930241009e1dd917b0306009a011ced70b5a0eec8bd8183086a008a00cc00b003200b476b85ad077645ec0c184350646478c1f18be1072a093c3718ec6805b3b5c2d6917b266a0eec0c181a504e2009e03785a903a50066001800b089e10d40c1917b1dae0eec06c85ad266a0064590831d055e0a04371802385c20e5403c83e31f2607f200cc003083a3ab479b81a5088e2d745b08271024e4d1428b86d300de1ffc0e9880722c9004600192c300063ab424d8b5c80173ec400180110b46052c0058aaf1e6e2a8c8a28ac7077600fc0168ff08023002c0018acb0cc62aba005cfb100060044011800b003215dc5874019800610e400c91bd0b7d008e7d880030016108c0ed8439002225b45a285170da644848948329237a21d443d8b0f07963aec44187b9028220240e68207040a44fc63e853b221a037c06d81710cfe1b9c372846b16810046246800b9f6244140018ac11676076c071842700462c8418e82af0776002c7f88b610a2e1b4c7d48b5d0baa3dc40fe812707c60f8400886d3100e0dfc3cf837b0a81002e0018ac100460eec013800b16c2052c2d1803f005b07cc0e7400b800603049aa85d501562cec071802316420c741dd82af0816145c369800b024e04f4248914b00061e8c40382d10a7e08ac2be8ecd15f1002e157842703b6111c1f183e1001600463c187ad05fe0822005c6d3100e0044005853f1b1615f407781ce804f000c0558b3b16420abc18e8ac1084e038c0ed840b16ba48843478fa90f421b4c1a4834f16c2052c6c5402380062cec75680e916b9006620e826d0b46052c01f808d04e10046157840b0f46119a005c7a305e900263798eda800b168c00840038006009c05880088007171c00280270006104400c800b27ba0e2454c85090ace0cac0364019800610440ec800505820ea400c842506160cac01193d90b0622d40fd87950c0e209c414867b0dce1b9410e8ebf0b7a4072011c00500fd006616083a9000601dc34e80270822008c0028a1727b2055c45a8b4b05b220a43bb8ebf1e0a4ccc770901d05be00e409386c924bd002e00281628007008c0028003139e29b40058425003229541948251224217d445885030d9215f42c2868521d629c200cc003000a109401189cf004e0bc416083a90616160c19580190ae1008e01380350c1600b40578169033a0014011830b065601fe28484250822076461d93910bce195c3728827105220cc10e8ebf0fb240748e5856d0c6a19ec1074023806a009c057807f086e10440028023104e20a440687771d7e4ccc7828ee1203a0f8c09386c9077600e40c19071072a468c37183f9169501fe20880af006a05a4002802700fe10949ee830b06562a343138887111a1ddc3fc810b03e101fe00288c9156101de1e38005004e2d249ee8ab306160cac01c8aea805b009c01a860b000a000c057816914da0c2c19585090006001401a802705e230ec00cc6a10375003e205842501490016002800f003200b403b80ad00fe17440df85f080ff01dc1d49317057e023a03bd3170afa160c03f8077011f45c4502407f8afa01dc2aa85df05ba488c1fe84f680ef0a242e8847702a100b600c800f000a00b4056840b0afa)) (q (ReplayFast.packedGroup 6 0xba10dd237045d0026219800883570acc0d540bd843602f2057c0af11a503e621580f8856b10d415a42c588b20b82091c2c702450afe0c8815f0436370215dd1e103d107460ae81d102e10ac60ab819b10ca0572157c141031e0dd40834281850205f2123c2470aba156c6ef42ab9bb2091c2af8e74854f0a9c56a832915e50a9e193832b16350a967948fff061d0a66159869b00ba03ac3cd41e9853209340f482a50c020a62152c733053107a60138147016e07a40ce8103064e02249748d768533009c09e82990256055a14cc027027a0a64107832b0072040a14cc027027a10940f4827924ba448445892690fa21b2434281450eee31e41ec813e8437067410d429381ee08e4067886d0392040a0d1c1a301ed0a3e0a78617027507ce0df81f3029d0a3636380ec839b0edc0e640a783c61724053821485130c348ba4287817244c213dd321266101c603880ac84931f3c12442098b0204c495b9296837f06fc1d283a3027906fe07b83a1020505ae0b5813b028204dc0b7416b837e082406f412b84f6009c20292570f12223475d87cf02560cec0b981028257080421c802701ea0394095820f1b2104ae211812b01ca080421c80f50742364c1dc81ba8257496417c409b813601d4252411d82d60cc4095851b02390a061a18281030a0a0c040800308fe061a141c43900690a060c3827b88160e84217919483a7061c013817d085609ec75d87cf0e4a1ccc00f41b1825e06c202bc5a900ae4ef40e9425385e209ac12d8d7f1aea19541298ed51082416c3df8d73194a35ea13fc0cf0642020213cc277027a100c06f427787fe10240764273828a48ac0a3426fa4ae03f2136c0e501ce061a134c0d3040e35e2133c46924fd097e09e8329028d0236073801e80d70234035421f81a635dc103c207043e0482128c1570ac2037a017c223072200ba0d8cd51036236ba117c027099204f20c4c4b30b0d004e0c485fb002603b420881d90b5a009c0a4813d0ba2052c5e482930eea1de43bf811f1d761ff423884b30a0e16ac97881510936007c76b843500a2053c76180f7025e0da406c855709f9062600980ed082216b42d781490ba2163c0a58bc90eea322c8be81508293009c0eb4013802600d4117800b0bf60ce40a485d50b9a062413880948027175412880130129097624d801e84a3053c2e981690bf60fbc122c027027908fe0a38f53028908e607f80cf052603020c0c407030207aa118c10102fa0e7c00f422fa27a00d210fc0bb016e03a210dc231045e29b2108c4250852007a107c17d064604f2105c14b064602fa104c131027d081e05c80bb01dd032618e80c884072d6405c8a7683af04f40eb80ec83f7033c05c80c083e705041cf810681a319b499480d083e3108c30841ad81ee130c06741a38c2e033a0cfc3770346067c0d68dd28347355c0d18d4a8253109409441e7828e047c436818e83c3108c90b820683b704bc1348c74838f176c22e40ef9f6203ba0c0c77b0ef21e943de8180836347b49474175836205d20cccae915ea4c5c52440c9864203fa022c0e70201004e126917d004e04f40a8842b0186052c97885c301ca1e1c076874903c210749a2930d003e1a84159843300a21f6c18a8f0905ce066400993690089030e126814f004e04f40f380cb01da00cc3ba8ebb018602b48be92f102a1030e126814f004e04f40f380cb01da00cc3ba8ebb03b60324061869d231e054421a822303de16e40e341e7849a08a40ed81e683db10d497f80250a91079e75680ec83b70934013813d03af4c5c0b4402380461bb423241d1804e4c5c0ab41cd83064be4075862e838b190c35f41c1803e233463a4003800648320dfc0032631064600181908377000c8de419b800627aa0c7c0031411062e0018b0e830f000c5574185800628520bfc00312d905de00189b082eb000c2c4417180062b2a0b7c003145d05a60018b6082cb000c5a24163800624520aec003148105660018ac682af000c55c415180062b020a7c0031449052e0018b5c828f000c58c414580062d4a0a0c003143904fe0018b54827b000c5a7413b80062762096c003154504860018b24823f000c590410b80062c9a083c00313f5040e0018af08203000c57340ff80062b6a07ec003152903de0018af881df000c52f40ed800629ea074c0031501037e0018a7281b7000c54240cf80062942060c00315f902fe0018b408103000c535401f80062cea009c013003e02040d240b18b02152a057c0eb050d014602893270866097c35582c500c31a6c99c4051866a028402881e1083a0174030818680a30cd412d805105be0a9c050930880a30cd405082b300ba0ba402880ce80bb1a1434d805d030d02a670381071af102961f0906e80cb01ec8164035801602b42cc8043058e019400580ad22fa00d40524043801602b42cc8065000600d40258b21169e2d740218b610296153403f806b0059010e34790d10939006600580ad22f200648bb4035801602b42cc8065001602b48be804b001602b42cc80430296164428e92dd006902960018b6115822d3c97880a38ae61e0a021c00300862a8c55c8acb06521b4c8904043884a000c051403580061b2401a92d5164100d620286c9008600d438f40a3806a495c75d87cf06ca2c648948b26813f000c5908b5d228a2cea04ac00325b2) (ReplayFast.packedGroup 6 0x81c04981eb0ef61d6c87e83e521ba02bc06c84d2816300fc13f84151f1603ac0a140158ca20052057c0ff24560302053c4ff0289028617682b70772065415a40158a26143c013803b0906008c05080a7002a01ac0bd916307ca0ae40d5936901e23e3c2e981b703ed0056219841d05660052053c023032203d41368d9b03a60c8c01440a18a06144c28780270046064400b917d015a00e4107807704160284191841d07de05942e98f8d077207f41448270814312cc231801e8117022c07680df084a124a045c1e900661dec3fb886d050e052a01dc03b0d6a432a038c103064e051a033d197018100ee28785130a0600ea02ac039002d00ee35080230322019c105821100aa0c8c013803b02f9019e35080230322009c03881bf00ce00e409583a102ad01c63508067080a1b1a033c09500a2005c0a880e51005015604690f2809f0bac052823502b63ecc99a820c803b006c9b4801d05ad006e7ae92910d05005e033807b0142005c195832700360c040278b1102a603bc1688c790efe0ebc44082750e45013e693808a8037028400b832b00f6019c294804f02aa078c00d807100aa0c1c53680bd0746102c36980fb0d0a1a7424e8a7510ea21ec43e850708e21ef43fb836906ba0f6c2664071809e078c0e480a100ce31e43bf88810ef61fdc00b832b00e21a1434e849d050e2d22038c0fb00f5005e050807b00ce14a402780a7002e006c524813118f21de43de8071015e10640cc40af856610d40f1805507f501c620882b3086a0cbc1f18337067e2ba4369829906bd005e03380a715a6005c52491670ef22024050807b00e22ba414f83af015a09d4922407180ce459c3bc8809014201ec86d824300e20a9a00bc0a715a6028403d8067009e054c2e78ae922fa084c0578237015a005c693868f0592124415340a7814201ec0338329014e02c40778153059a2b42058d2990efe22041668ad124ee0ebc13a40a7809e078c0e4807b009e006c05080670a5205540af801b0a52035c14540a180f6019c0278155032202844f9832913da006c21d89c9262e27c2050c07b009e05540c8851106560c9c500869d08760fcc057407b82aa01ec083832b029d01ee013806b00ce013c0df807b01ee0b34081407b804e0cac044813d027209dc076917d016202b2033c04f02aa019c195807b00d6009c0a78139037e04f404480ed025e45f40ec90d718ea076c056877f0ab2030c2d5814a80f7019c195804f086a05540f185db00f6006c0e38a2114ee0154044830705b202f41d181db21ae15f40b3821501b217e45ac85070191015621a83e90e2a015203dc5db00ce0c9c195845d1639019e027815500ce01ac0138107037e040c09c82d30359019e2ed845d02aa176c033804f03c62bd41948ad700360724526886d05b1019e0c88faf13ed015614c8602809f06ec2ed818d00ce02b4050832b03763714191804f148a055407c8c790b0208943bc8add10120154922406781420cac0dd8dc50646013c522815501f2019c0e68c790efe220414f81c280cf065c97f85db086a172c2c5910900ce147403d86670dea06f430180a6814302840dd8dc5009e075c3988105042e2bca082c10515bd02860dd8dc5009e075c0aa80f90bb60c8404480a1166a02e442b877b0eb604440568173031b11740e64173882210d41048167031a0852088d2ff01b2141c08840a1837601c46e281bb009e075c190841102aa03e404485db086a028410a818d02e607320c6c4110b0202c4112839d254a2caa0b9c4f1037502866e2869d037614440aa80f902ce064c0c68209039a194c0d08223014217ba09bc3111ffe12b207cc9ef13e60c8450640c994ee080c20884731791024e0648101064e062a01fc0ef064e033a011d1050007009c011820f000605542d48077037603e4093803501da04dc0b4801f004e00d407681511d9e0edc01f81d501263d5c3c18777043619940a5400381f2049c0aa8027006a008c0dd820f00ee16a419180030102061c09b81651d9e0edc01f81cf03aa059c04982050f061ddc91b8665041503e60aa8023004e03e4191828081f3009c01a8151038203b2011c1f506560eec013803504f2055401180fd0206033c07c92ed0395008e0fa832902aa1094013803504f2008c12f80ef025a223c0b941f5804e00d4076815502a20eec2d4801302924bb43ba887503ea086c17e811f0042052a131d32f253908b600580ac80a7014c26b8f84844f009c01a41d794920c8453141cd85960c8c1958ae282ab43e488281cd00ee06ec02581d70646089c0aa8148844f073403b804b064603b410585270435075e0e6821100ee06ec013820f009609e41e5801f0102223c98b81650b46089c105821b11b21dfc440901d06aa075a113c5a3003e0f2c895872d0dc61a84170870f0606098c11341cda1f207320ebcee1245e1dd4364888324f61c3a0e6c4c1086e44140e6806b056608bc0138035015a16a40c18005045a1b8c0eb832b084a44ac067888f02050b665a5832b15d90b5605b818081e73b9490a815e814f029c07942d3819e04bc083425183d209420b8cfb102e10b46208840f01dd0b3e228832b10e1035605c80e50a0e04443ab87591d761ddc06a91a885972cdc1908af48493057415284231d760922163c87902f90a9692b815c845f3cec152402f886a))) (q (q (ReplayFast.packedGroup 6 0x141c0a2402d8a0e383200ac24d001a009c39986bf0082064410f919f0d3e00fc03881c5025e00cc3bd87790fee11c41da803b06d215f4809400d8b8e144c2878015005e00340168027006a06440df8031007a107470d85030d6a1adc2228ef70f9e1f540558ebb0eb61d7408b80d901121cdc137403d8a26143c00a802f001a00b40138035032206fc01884450faa140c022803d05e2014201ec5130a1e0054017800d005a009c01a803100da06440df85030d6a11143e887d50f3a0114057843701124e0c16780d906260c5412782ad052a0a5c10c8633007a109436386a301c204a4352866f1086210429981dd0d861d82028c027032206fc3ad879d0fee00ec0448115022e036404e92ff015a014405d80b302ee051411580e124ba3abc14a87d10dce096408e84a080a3051c1668eaf02161b2c8904045804e06440df842500a21f3c3ea8ebb0eb609bc0958159202204b2018c513002a019c287800d0a26009c01a8191002a00bc01685030062030405f805b0112039c9124031805e144c013850f001a00d40c881bf002a00b40188089020604041ff8421087a1c643e74031805e144c013850f001a00d40c881bf002a00b428180310422011406c81150eb61f54028c405087901160228d42806300bc28980270a1e003401a8191002a00b428184a30932402c018804581ba0384073804502fe009c0be81bf25fe02b410882f922423abc45887d10d9a1b4416786e70d0e047429a80b509f500c608a8bd51b4636843af92ff015a155c2d5402d8a0603dc0a58027006a0644044802d011a007c08a87190ead00b607b8089004e00d4016815101ca35449408d90805b04e408f807f0059003601883bb0a26143c028800d029602e4076400d8a26143c017805103f6009c00a800d029a0512006c5130a1e00bc02881fb004e09e400a80b901be0e7c006815d054a108c8e6400d8a26143c0178051004e00c400a81fb0172081c0c180df073e12cc0ce82790a06109421e87cf0faa1f6444187fd0eb64d1404080571942375c87684fd022a22c434591210b5644ac03186cd0ac60032028c513005e143c0288095015e144c013850f00a209cc1cf826880a3144c013802f002a143c281805100a601ac07680e901be0204956874b037101ae013806b027a023412b406b804e09e4035875b0226084403987d10eee086c07380be80e7016c21e92ad046101ae3bd87d50436016e0a281b9017d014e2898015005e0144013850300a6044c3ad87d5054603b42cd80de80a7144c2878015005e0144013805700a6052c0a2839f0c2d015e06c827901da037c072839f02ba1cdc350828c80a7140c2898015004e09e45e4877b0eb6045c04187f70566036401884331e5e1ad421981890b5208ec234822f0955014607b80cf0087109413e4031805e144c013850f032206fc13c80150a0600c402181fb0112014407680e90256057436380b127061a8406c873680a306440fd8089004e06c40f44043804e06440df8d7725223c0c0d140318a26143c021402f8a26143c018802f0087005410f40318a26009c289850f005e3e5c00a8031023e052c04f91970ff61d7c3d4918d05e603641568be4806300bc289850f1f2e00dc0c88031002a49743e88ebf047e0e841dc8e6c806f009c02140318a26009c289802f0a1e3e5c04a84250d6e1ad41358015006a10140c884430f9e1f443dd8ebf047e0e841dc8e67194239ac7348677043a193c33d862d10861e3c29986cd06660d741ad876102660b0c02d402f9f2e144c0138031012604e4018802f0a1e015c0c88093002a144c2818e1b0d6a1adc01b804f059a026400f404f814e05f201bce111c2618b470a82c104d6193c33a8843108e3cf44208ed50f1e031420e8191086a487c2d68447009e0b6c6f3806b00b6127c01b8d50809f30f40f282e904aa0584048859f1aa2383c0ba81a71c0e373c14d824b1bf2112c2744031805e143c02b819101260b0413580150a2609ec70d8e111b5e1ad435b816b1c2a384c294864f0c5a19d4421884f1e460e0c01880b1017a07a2018c50f2642005415984370e6e1f4c029803108ea3822017c50f00ae024c00a802f00e6386c35b8051009d01ce02b802f0126005470d81a50d6e16b42e980a50a323e640f7402f8a1e015c0c88093002a01cc24f84a30932025c048802f0d6a02a46e581af1d0500be030826b086a023c35b82eb053a0a8401782bd032a0342047ce851b963a0c743808f1cdd02a635986b505d60a8473640738a1e015c0c880730125026624d814a80e7144c287801500720ee41548221049e167c039887902fa0b340b2405780ae0264025809323360edc0c1933525124d8202bc0990126143c8bc83cb0d323ca402b40938a2600540338e1b0d6a4c9a039c14b05ca007a035ce111c12136433b406781ea09b46c8403b80ce03fa00ac03b0a1e144c0118191090600540498027019210cc069806b002e06fc1598f091e5e1f6c9b48f6d00e6056c054838b0526067c195859f0e120afa069c5130a1e00ec00a80930192009c99380d3040e094a064c023004e0644107820b017b0844058886504b9024e2818f97012502c624d8080812710b40138093016200fc0d4827e8163008c0c8824d04720c9c044812d01aa0482049c02700460644241820104a202c4126812f0812) (ReplayFast.packedGroup 6 0x55c20588790d8e04a403e8186801f003400740118002054401480e521ea01f4401400b801600040cd400b8b8e053c2958185080a0804013842b07be1f3c220844303e64a1401e4009874200040ab400582a200062e3800b00120014000801b23ba0052002c005001206440058039002e01ec15d803e8013000400280090072009c00b807b03e600fc0f380b7051e068c01d804104560602004c009000a0004005802700ee101410884430fa200443bb916703cd004608c803e8017002c00882448017005c01c800b003d00460008005029e00fc0198775110600441fa801e8023053c0978343023e00e40f9807b00fe0b52000c00500020034008869d00120f341ee84350ca6167c1488477010e486404d81791f6617cc90440118d3a005c20e80cb00c20282000c01100120f34002800d0002005c09c83b90042008c00c8e62804721e428380be804300140c8800f041d00660c883a1009d0006000803e80230014008801f01860262008c0c300aa0074029400580120f7421a81830b4602b4011800500220acc11780190dc60094010801d001a046a012c0231d5d0046002800907ba08b401f8011015602e4012822900290096114814a80230844004802707ba08b413c803f004632ec3bd875b0022007c04692ad021e0bbc0a5401180120f74116803f19761ddc3e8802308850016002800907ba08b401f8011016e047c00dc879031500460118cbb0eea1ddc3d587d124ba007c95d811e800b0014004400b8ac20042004c5c7000f009c005813d000e00240a0803b002e00e4163400b8012009c00384350016004c0158017077200e400d80ad032e4bfc3798ff5004a07b4944823304c206d40ff401b801605a4004814f026a1b4c8ae88050ffa1eac003802b002e00e400f93450296030c00d402b82d200fc8be80ad09ee089200dc01f023e01dc95d400b8012001c005816f10da00fc00b887900720592005c009000e1b4c16693172242064401f83290056063a004c009004e00d413c8425007e0764011912124ba49a43e787d1110608743bb8ebf22561cb4360802c8013009c01a8148800f009c00580ad000e074401f800902d204fc436816f004616fa004c03f001204f401d81410046166489081f10a6e383a004d317007d001e0178169027a00d40a7813502a2002c05680130da6001c2238dbd03f20f8c1f0841d062e36ac03f86f307720e4c0048261003e3e440718d88800f00bc018801f006a4cfc09e81690da6053c00580ad0de6001c00d80490112356c8578d4d00fe1074159805d2185001e21983b904b6001c1204031805e04f40b4815101463d5a017c035006d002e017800b006200de01b81570256050201bc03702e20b340cd4037825605bc0c886d31d5a00f48904031827a05a40a8814f231e1e0c4038242805f00fc017813d02d2098c0a8402f84f200fc01b8157027e00ec0178030806f09e401f886d03a24c5c0b7802f804603940f04017805e009c00b402b8ac2053c01588790309006612382aa802f003401b80191d5a15840178017009900de00c8037009610d402385d50b6a3c640228f71088e031c1f18223050a067c2db8701024a0e6c03c8490808b006401b804b086a011c2da8045041a04240638f98808b006401b804b086a011c2da8f1922fa011423d8f4704460cf499a8051095a04dc3b2839a80a31c2438087070219011601b804b086a011c8be84af0e120112023c019008e3dc4028806f0aa5012e00c85d51d5a08dc2b0802f002e00dc7038de7037e0abc03f40378ac200d2017c069003300bc01b804b0b9e006201bc02f0ac200da017c02f004e054c017405780fe3532023c36f008e41a41064053801a3832017cfb1005d0146761820d0b5a07e41b68108805f15840c88017001a3834017800f003901362b08227032217540c78107046e39740a04041808200fa022c6bd00ca12a2021c7771d7e077c066823c808304bc0f4403f8b8e03b443c8081004e037c01f80ef008205741249285019d01062e380ed10f20204219803f01de0acc013827901be00e402a80cf24ba45f41cf87d5045e04a4146875b0dc61a847848f2f04ca036407582c50276022470584ef022900fe01f802701bd00fe2e380ed007e171c076832906860b0492e91dd1d5e1f4407486e31d7e44a406d804100861b247b286850b3e03cc0434043886a010c148909d06320db2021c1ef0b6e0132020c5c701da0ca475786e3077602142e380ed065249743e88ebf2252036c8ee80e905823d943428122807f15dc0ae403d865204b4095818e807707a406f4031804e4c5c0a0402d8cae1a8c80e91cb22ce0ec200ec507029500060068001005a009c05c8023032207a409785071b6a09ec6be40018296009c0a28001004621b40c84001804e05140a58001003a0d8c0c8401d8002052c8cd801590f202fa000c01d002a0004011803101ee07ec0214031802a00040118027077600c40178507029a052a018c0150002008c0068027003a0eec13c8031029605141cf8e628063008c25980b917921dec3ad87f7022e133c0418266803b003400a8001004e008c07680cf01d2037c283839f0776398a00dc0f7025603f2000c0150322009c0df800d003a006c00b8e0722fa02b404586850d7e017c35d870900020194707855b1c1500568828014805f)) (q (ReplayFast.packedGroup 3 0x3dc0098007006a002c0f980890006003c6af870900223ab402c80568023002400080f7004e00d400580890002003400e8d54801f10ac2cf8119001e049c2a9836d036601d40b68ff30159003e0fc8447083a394a001c0090002009c01a81f3000e003408c801d1c3900060138001001e000c00885bf02ad0046013800f006a00fc2128001000600440b1912124d2223c45388b10e5a1b4436686188023009c0078035007e11bc92b400f8002009c005812b001e055a004c0010022009c0048279007e109400a80030796110c3e787d11d76495c70392e302ad0056005812b0561002600880270506002c09580090002) (q (ReplayFast.packedGroup 1 0x14007800b0776001c2d18003007e10ac0008027027a004c00491a90b861e0c021814a801f000c01f842b0002009c09e92630065000e00080270012) (ReplayFast.packedGroup 0 0x6003400285ff000100162d2800080071cc4000c5c70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30451 : (runProg 6 (evenMask 217) (s30451,get4 s30451 0) p30451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h46 h62 h63 h64 h80 h88 h91 h100 h103 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s30451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,Z4955,Z724,Z724⟩,⟨(R u29 Z1502 29),(R Z6186 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2487 u80 80),(R (R (R Z7417 u16 16) u80 80) u116 116),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,Z5160,Z1000,Z1000⟩,⟨Z1756,Z6384,Z1756,Z1756⟩,⟨(R u113 Z2708 113),(R Z7671 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4202,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1172,Z5398,Z1172,Z1172⟩,⟨(R (R u39 Z2003 39) u47 47),Z6586,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R u124 Z3088 124)⟩,⟨⟨Z543,Z4442,Z543,Z543⟩,⟨Z1357,Z5968,Z1357,Z1357⟩,⟨Z2246,(R (R Z6944 u16 16) u80 80),Z2246,Z2246⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5005,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z6252,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4060,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1029,Z5216,Z1029,Z1029⟩,⟨(R u100 Z1859 100),(R Z6449 u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2787⟩,⟨⟨(R u65 Z440 65),Z4260,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1207 8),Z5459,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 Z2116 109),Z6648,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z568,Z4530,Z568,Z568⟩,⟨Z1425,Z6032,Z1425,Z1425⟩,⟨(R u100 Z2283 100),(R Z7109 u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,Z5068,Z928,Z928⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6308 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z282,Z4123,Z282,Z282⟩,⟨Z1095,Z5263,Z1095,Z1095⟩,⟨Z1931,(R Z6488 u88 88),Z1931,Z1931⟩,(R u49 Z2895 49)⟩,⟨⟨Z489,Z4313,Z489,Z489⟩,⟨(R u93 Z1299 93),Z5554,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2161 u46 46),(R (R Z6733 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3327⟩,⟨⟨Z599,Z4673,Z599,Z599⟩,⟨Z1453,Z6088,Z1453,Z1453⟩,⟨(R u109 Z2323 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3845,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z970 91),Z5102,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6332 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7611 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4148,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨Z1139,Z5331,Z1139,Z1139⟩,⟨Z1972,Z6538,Z1972,Z1972⟩,(R Z2997 u126 126)⟩,⟨⟨Z509,Z4377,Z509,Z509⟩,⟨Z1333,Z5733,Z1333,Z1333⟩,⟨Z2203,Z6793,Z2203,Z2203⟩,Z3403⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4924,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),Z6134,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z7344,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3710,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z750 u47 47),Z4961,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1506 29),Z6196,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z158 8),Z3883,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1004,Z5193,Z1004,Z1004⟩,⟨(R u100 Z1799 100),Z6412,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u62 Z2743 62),Z7688,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u8 Z366 8),Z4218,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1190,Z5422,Z1190,Z1190⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6604,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R u124 Z3097 124)⟩,⟨⟨Z547,Z4450,Z547,Z547⟩,⟨(R u91 Z1391 91),(R Z5984 u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z7038 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z5023,Z883,Z883⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6276,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2521 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z4070,Z244,Z244⟩,⟨(R (R Z1040 u88 88) u116 116),Z5226,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6458 u88 88),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u63 (R u39 Z2807 39) 63)⟩,⟨⟨Z460,Z4270,Z460,Z460⟩,⟨(R u8 Z1215 8),Z5494,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2136,(R Z6660 u116 116),Z2136,Z2136⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z575,Z4536,Z575,Z575⟩,⟨(R u91 Z1440 91),(R (R Z6044 u16 16) u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u124 (R u100 Z2288 100) 124),(R (R Z7173 u16 16) u80 80),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z5077,Z932,Z932⟩,⟨Z1645,(R (R Z6313 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u113 Z2557 113),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z4128,Z292,Z292⟩,⟨Z1108,Z5292,Z1108,Z1108⟩,⟨Z1940,Z6504,Z1940,Z1940⟩,Z2946⟩,⟨⟨Z497,Z4325,Z497,Z497⟩,⟨Z1311,Z5599,Z1311,Z1311⟩,⟨Z2183,(R Z6752 u88 88),Z2183,Z2183⟩,Z3335⟩,⟨⟨Z611,Z4905,Z611,Z611⟩,⟨(R u124 Z1458 124),Z6106,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2328 109),(R Z7235 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z985,Z5109,Z985,Z985⟩,⟨Z1712,(R (R Z6341 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R Z7638 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4164,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1143 u88 88),Z5341,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,Z6544,Z1976,Z1976⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨Z513,Z4386,Z513,Z513⟩,⟨Z1342,Z5838,Z1342,Z1342⟩,⟨(R Z2210 u47 47),(R Z6822 u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3424⟩,⟨⟨Z671,Z4931,Z671,Z671⟩,⟨(R u93 Z1488 93),Z6142,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7400 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),Z4972,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6216,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3923,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1008,Z5199,Z1008,Z1008⟩,⟨(R u100 Z1845 100),Z6420,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2757 u56 56),Z7739,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4227,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1196 u88 88),Z5432,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 Z2070 120),Z6616,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨(R u91 Z554 91),Z4518,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1407 91),Z6000,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2272,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2272,Z2272⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z907,Z5042,Z907,Z907⟩,⟨(R u93 Z1582 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z256,Z4080,Z256,Z256⟩,⟨Z1065,Z5236,Z1065,Z1065⟩,⟨Z1871,(R Z6466 u88 88),Z1871,Z1871⟩,(R u120 Z2868 120)⟩,⟨⟨Z472,Z4285,Z472,Z472⟩,⟨(R u29 Z1260 29),Z5515,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2146,Z6676,Z2146,Z2146⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z585,Z4601,Z585,Z585⟩,⟨(R u91 Z1444 91),Z6060,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2315 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z957 u27 27),Z5083,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6318 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4135,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1116,Z5314,Z1116,Z1116⟩,⟨(R Z1948 u46 46),Z6520,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u62 Z2964 62)⟩,⟨⟨Z501,Z4333,Z501,Z501⟩,⟨Z1321,Z5619,Z1321,Z1321⟩,⟨Z2187,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2187,Z2187⟩,Z3352⟩,⟨⟨Z615,Z4910,Z615,Z615⟩,⟨(R u29 Z1470 29),Z6118,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z5120,Z992,Z992⟩,⟨(R Z1734 u36 36),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7652 u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4170,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1148,Z5347,Z1148,Z1148⟩,⟨(R u39 Z1984 39),Z6560,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 (R u91 Z3034 91) 124)⟩,⟨⟨Z525,Z4403,Z525,Z525⟩,⟨Z1348,(R (R Z5894 u16 16) u80 80),Z1348,Z1348⟩,⟨Z2235,(R Z6895 u116 116),Z2235,Z2235⟩,Z3433⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4939,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1493 93),Z6152,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2472,(R (R Z7406 u16 16) u80 80),Z2472,Z2472⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4982,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u100 Z187 100),Z4053,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1015,Z5209,Z1015,Z1015⟩,⟨(R u100 Z1851 100),Z6432,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u120 Z2772 120),(R Z7753 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z406,Z4236,Z406,Z406⟩,⟨Z1200,Z5438,Z1200,Z1200⟩,⟨(R u45 Z2089 45),(R Z6632 u116 116),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u91 Z558 91),Z4526,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1411 91),Z6016,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u124 Z2278 124),(R (R Z7080 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z923,Z5060,Z923,Z923⟩,⟨Z1606,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z262 8),Z4095,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1082 93),Z5242,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),(R Z6476 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩,⟨⟨Z481,Z4293,Z481,Z481⟩,⟨(R u93 Z1286 93),Z5536,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z6696,Z2156,Z2156⟩,Z3318⟩,⟨⟨(R Z590 u16 16),Z4650,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 (R u91 Z1448 91) 124),Z6074,(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨(R u109 Z2319 109),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z962 u27 27),Z5093,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6324 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z4140,Z300,Z300⟩,⟨Z1121,Z5321,Z1121,Z1121⟩,⟨Z1966,Z6533,Z1966,Z1966⟩,(R u124 Z2976 124)⟩,⟨⟨Z505,Z4351,Z505,Z505⟩,⟨Z1328,Z5718,Z1328,Z1328⟩,⟨Z2193,(R (R (R Z6787 u16 16) u80 80) u116 116),Z2193,Z2193⟩,Z3393⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4916,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R Z6124 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R Z7334 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,Z5142,Z996,Z996⟩,⟨(R u100 Z1750 100),Z6358,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),(R Z7660 u88 88),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4195,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1158,Z5368,Z1158,Z1158⟩,⟨(R u39 Z1996 39),Z6572,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3081 124)⟩,⟨⟨(R Z538 u27 27),Z4427,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨Z1353,Z5942,Z1353,Z1353⟩,⟨Z2239,(R (R Z6935 u16 16) u80 80),Z2239,Z2239⟩,Z3454⟩,⟨⟨(R Z719 u80 80),Z4946,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1498 93),(R Z6168 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2482,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2482,Z2482⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z746 u16 16) u47 47),Z4957,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u29 Z1503 29),(R Z6188 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1001,Z5172,Z1001,Z1001⟩,⟨Z1763,(R Z6402 u88 88),Z1763,Z1763⟩,⟨Z2731,(R (R Z7672 u64 64) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z360 8),Z4209,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1173,Z5403,Z1173,Z1173⟩,⟨Z2030,Z6588,Z2030,Z2030⟩,(R u124 Z3090 124)⟩,⟨⟨(R u91 Z544 91),Z4443,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1358,(R (R Z5970 u16 16) u80 80),Z1358,Z1358⟩,⟨Z2249,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2249,Z2249⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5006,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),Z6256,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4064,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1036 u88 88),Z5217,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1862 100),(R Z6452 u88 88),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u63 (R u39 Z2801 39) 63)⟩,⟨⟨(R u65 Z446 65),Z4262,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u8 Z1209 8),Z5475,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2121 109),(R Z6652 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z569,Z4532,Z569,Z569⟩,⟨Z1427,Z6036,Z1427,Z1427⟩,⟨(R u124 Z2284 124),(R Z7111 u88 88),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,Z5073,Z929,Z929⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6309 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z4124,Z283,Z283⟩,⟨Z1102,Z5278,Z1102,Z1102⟩,⟨Z1934,(R (R Z6492 u64 64) u88 88),Z1934,Z1934⟩,(R u49 Z2908 49)⟩,⟨⟨Z491,Z4316,Z491,Z491⟩,⟨Z1307,Z5566,Z1307,Z1307⟩,⟨Z2177,(R Z6736 u88 88),Z2177,Z2177⟩,Z3328⟩,⟨⟨Z605,Z4675,Z605,Z605⟩,⟨(R u124 Z1454 124),Z6092,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2324 109),Z7216,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z5104,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6334 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7635 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4154,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1140,Z5333,Z1140,Z1140⟩,⟨Z1973,Z6540,Z1973,Z1973⟩,Z2999⟩,⟨⟨Z510,Z4378,Z510,Z510⟩,⟨Z1335,Z5738,Z1335,Z1335⟩,⟨Z2204,(R Z6800 u116 116),Z2204,Z2204⟩,Z3413⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4926,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),Z6136,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z7353,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3715,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z767,Z4966,Z767,Z767⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6204,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2499 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3884,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1005,Z5194,Z1005,Z1005⟩,⟨(R u100 Z1800 100),Z6414,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u62 Z2751 62),Z7690,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u8 Z369 8),Z4219,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1192,Z5424,Z1192,Z1192⟩,⟨(R u8 Z2045 8),(R Z6606 u116 116),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨(R u91 Z548 91),Z4451,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1394 91),Z5988,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2269,Z7042,Z2269,Z2269⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z5024,Z894,Z894⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6280,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2522,(R (R Z7451 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z247,Z4071,Z247,Z247⟩,⟨(R (R Z1041 u88 88) u116 116),Z5228,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6460 u88 88),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u120 Z2817 120)⟩,⟨⟨Z462,Z4272,Z462,Z462⟩,⟨(R u8 Z1218 8),Z5510,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2138,(R Z6664 u116 116),Z2138,Z2138⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z579,Z4594,Z579,Z579⟩,⟨(R u91 Z1441 91),Z6048,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R Z7188 u16 16) u80 80),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,Z5079,Z933,Z933⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6314 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z4130,Z293,Z293⟩,⟨Z1111,Z5293,Z1111,Z1111⟩,⟨Z1943,Z6508,Z1943,Z1943⟩,(R u62 Z2952 62)⟩,⟨⟨Z498,Z4326,Z498,Z498⟩,⟨Z1315,Z5601,Z1315,Z1315⟩,⟨Z2184,(R (R Z6764 u16 16) u80 80),Z2184,Z2184⟩,Z3337⟩,⟨⟨(R Z612 u80 80),Z4906,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1459 124),Z6108,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2356 109),(R (R Z7237 u64 64) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3855,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,Z5110,Z989,Z989⟩,⟨Z1729,(R (R Z6342 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u113 Z2617 113),(R Z7639 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z4166,Z340,Z340⟩,⟨(R Z1144 u88 88),Z5343,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1978 39),(R Z6548 u116 116),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u124 Z3028 124)⟩,⟨⟨Z516,Z4395,Z516,Z516⟩,⟨Z1344,Z5874,Z1344,Z1344⟩,⟨(R Z2211 u47 47),(R (R Z6828 u64 64) u88 88),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3427⟩,⟨⟨(R Z692 u16 16),Z4932,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1489 93),Z6144,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2466,(R (R Z7403 u16 16) u80 80),Z2466,Z2466⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),Z4973,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),Z6220,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,Z3930,Z181,Z181⟩,⟨Z1009,Z5202,Z1009,Z1009⟩,⟨(R u100 Z1846 100),Z6424,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u120 Z2763 120),(R Z7747 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4228,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1197 u88 88),Z5434,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6620,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨(R u91 Z555 91),Z4519,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1408 91),Z6004,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u124 Z2274 124),(R (R Z7071 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,Z5057,Z920,Z920⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z6296 u16 16) u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2526 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z259 8),Z4086,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u93 Z1070 93),Z5238,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6468 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u120 Z2869 120)⟩,⟨⟨Z473,Z4286,Z473,Z473⟩,⟨(R u29 Z1261 29),Z5516,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2150,Z6680,Z2150,Z2150⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R Z586 u16 16),Z4602,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1445 91),Z6064,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2316 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3814,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z958 u27 27),Z5088,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6320 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4136,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1117,Z5316,Z1117,Z1117⟩,⟨(R Z1949 u46 46),Z6524,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u62 Z2965 62)⟩,⟨⟨Z502,Z4343,Z502,Z502⟩,⟨Z1322,Z5620,Z1322,Z1322⟩,⟨Z2188,(R (R Z6782 u16 16) u80 80),Z2188,Z2188⟩,Z3357⟩,⟨⟨(R Z616 u80 80),Z4912,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1473 29),Z6120,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z5122,Z993,Z993⟩,⟨(R Z1735 u36 36),Z6350,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2651 u36 36) u56 56),(R Z7653 u88 88),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4171,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1149,Z5364,Z1149,Z1149⟩,⟨(R u39 Z1987 39),Z6564,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 (R u91 Z3035 91) 124)⟩,⟨⟨Z530,Z4404,Z530,Z530⟩,⟨Z1349,Z5902,Z1349,Z1349⟩,⟨Z2236,(R (R Z6932 u16 16) u80 80),Z2236,Z2236⟩,Z3434⟩,⟨⟨Z714,Z4941,Z714,Z714⟩,⟨(R u93 Z1495 93),Z6154,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2473,(R (R Z7408 u16 16) u80 80),Z2473,Z2473⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4985,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),Z6238,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z188 u72 72),Z4054,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1017,Z5211,Z1017,Z1017⟩,⟨(R u100 Z1853 100),Z6436,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u120 Z2773 120),(R Z7775 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4254,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1203,Z5455,Z1203,Z1203⟩,⟨(R u45 Z2096 45),Z6636,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z560,Z4527,Z560,Z560⟩,⟨(R u91 Z1412 91),Z6020,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u100 Z2279 100),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3771,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z925,Z5062,Z925,Z925⟩,⟨Z1611,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1611,Z1611⟩,⟨(R u49 Z2530 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4103,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1083 93),Z5259,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R Z6478 u88 88),Z1924,Z1924⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩,⟨⟨Z483,Z4294,Z483,Z483⟩,⟨(R u93 Z1287 93),Z5537,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2157 u46 46),(R Z6700 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3323⟩,⟨⟨(R Z591 u16 16),Z4654,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 (R u91 Z1449 91) 124),Z6076,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 Z2320 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u91 Z967 91),Z5095,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7572 u88 88) u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z302 8),Z4145,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1127,Z5322,Z1127,Z1127⟩,⟨Z1969,Z6534,Z1969,Z1969⟩,(R u124 Z2986 124)⟩,⟨⟨Z506,Z4352,Z506,Z506⟩,⟨Z1329,Z5719,Z1329,Z1329⟩,⟨Z2197,(R (R Z6790 u16 16) u80 80),Z2197,Z2197⟩,Z3395⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4921,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1478 29),Z6128,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2412 109),(R Z7335 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,Z5143,Z997,Z997⟩,⟨(R u100 Z1751 100),Z6362,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2682 49),(R (R Z7661 u88 88) u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4196,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1161,Z5383,Z1161,Z1161⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6578 u116 116),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u124 Z3082 124)⟩,⟨⟨Z539,Z4428,Z539,Z539⟩,⟨Z1354,Z5946,Z1354,Z1354⟩,⟨Z2240,(R (R Z6936 u16 16) u80 80),Z2240,Z2240⟩,Z3455⟩,⟨⟨(R Z720 u80 80),Z4947,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1499 93),Z6172,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2483 u80 80),(R (R Z7412 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z747 u16 16) u47 47),Z4959,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6192,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2493 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z146 8),Z3881,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1002,Z5173,Z1002,Z1002⟩,⟨Z1765,(R Z6404 u88 88),Z1765,Z1765⟩,⟨Z2734,(R (R (R Z7677 u64 64) u88 88) u116 116),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z363 8),Z4211,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1186,Z5418,Z1186,Z1186⟩,⟨(R u39 Z2032 39),Z6592,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3091 124)⟩,⟨⟨Z545,Z4446,Z545,Z545⟩,⟨Z1359,(R (R Z5972 u16 16) u80 80),Z1359,Z1359⟩,⟨Z2255,Z7009,Z2255,Z2255⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5007,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6268,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2518 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4065,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5222,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6454 u88 88),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u63 (R u39 Z2804 39) 63)⟩,⟨⟨Z455,Z4264,Z455,Z455⟩,⟨Z1212,Z5476,Z1212,Z1212⟩,⟨(R u109 Z2122 109),(R Z6656 u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u63 Z3229 63)⟩,⟨⟨Z573,Z4534,Z573,Z573⟩,⟨Z1430,(R (R Z6041 u16 16) u80 80),Z1430,Z1430⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R Z7117 u64 64) u88 88),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,Z5074,Z930,Z930⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6310 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z4126,Z290,Z290⟩,⟨Z1105,Z5279,Z1105,Z1105⟩,⟨Z1936,Z6496,Z1936,Z1936⟩,(R u113 Z2933 113)⟩,⟨⟨Z492,Z4319,Z492,Z492⟩,⟨Z1309,Z5567,Z1309,Z1309⟩,⟨Z2178,(R Z6747 u64 64),Z2178,Z2178⟩,Z3331⟩,⟨⟨Z606,Z4676,Z606,Z606⟩,⟨(R u124 Z1455 124),(R Z6100 u64 64),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2325 109),(R Z7227 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3850,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),Z5106,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6336 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7636 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4156,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1141,Z5334,Z1141,Z1141⟩,⟨Z1974,Z6541,Z1974,Z1974⟩,(R u63 Z3011 63)⟩,⟨⟨Z511,Z4380,Z511,Z511⟩,⟨Z1336,Z5796,Z1336,Z1336⟩,⟨Z2205,(R Z6812 u116 116),Z2205,Z2205⟩,Z3417⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4928,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),Z6138,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z7398 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z771 u80 80),Z4968,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),Z6208,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2500 49),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z175,Z3885,Z175,Z175⟩,⟨Z1006,Z5195,Z1006,Z1006⟩,⟨(R u100 Z1801 100),Z6416,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u62 Z2752 62),(R Z7706 u116 116),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u8 Z372 8),Z4220,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1193,Z5425,Z1193,Z1193⟩,⟨(R u100 Z2067 100),(R Z6608 u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨(R u91 Z550 91),Z4452,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1395 91),Z5992,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u100 Z2270 100),(R (R Z7068 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,Z5036,Z901,Z901⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6284,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z249 8),Z4078,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1042,Z5229,Z1042,Z1042⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z6462 u88 88),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u120 Z2820 120)⟩,⟨⟨Z463,Z4278,Z463,Z463⟩,⟨(R Z1223 u56 56),Z5512,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2144,(R Z6668 u116 116),Z2144,Z2144⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z580,Z4595,Z580,Z580⟩,⟨(R u91 Z1442 91),Z6052,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2313 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z5081,Z934,Z934⟩,⟨(R Z1654 u88 88),(R (R Z6316 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2575,(R (R Z7481 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z294 u72 72),Z4132,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1112,Z5298,Z1112,Z1112⟩,⟨(R Z1945 u46 46),(R Z6512 u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u62 Z2953 62)⟩,⟨⟨Z499,Z4327,Z499,Z499⟩,⟨Z1316,Z5602,Z1316,Z1316⟩,⟨Z2185,(R (R Z6779 u16 16) u80 80),Z2185,Z2185⟩,Z3339⟩,⟨⟨(R Z613 u80 80),Z4907,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),(R Z7291 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3857,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,Z5116,Z990,Z990⟩,⟨Z1730,(R (R Z6344 u16 16) u80 80),Z1730,Z1730⟩,⟨(R Z2626 u116 116),(R (R Z7642 u64 64) u88 88),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z343,Z4167,Z343,Z343⟩,⟨(R Z1145 u88 88),Z5345,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1980 39),Z6552,(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u124 (R u91 Z3029 91) 124)⟩,⟨⟨Z519,Z4401,Z519,Z519⟩,⟨Z1345,Z5886,Z1345,Z1345⟩,⟨(R Z2212 u47 47),(R Z6862 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3430⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4937,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1490 93),(R Z6146 u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2467,(R (R Z7404 u16 16) u80 80),Z2467,Z2467⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,Z4974,Z776,Z776⟩,⟨(R u93 Z1528 93),Z6224,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4050,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1010,Z5203,Z1010,Z1010⟩,⟨(R u100 Z1848 100),(R Z6426 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u120 Z2764 120),(R Z7748 u116 116),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4233,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1198 u88 88),Z5436,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z6624,Z2083,Z2083⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z556,Z4520,Z556,Z556⟩,⟨(R u91 Z1409 91),(R Z6008 u116 116),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R (R Z7074 u16 16) u80 80),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,Z5058,Z921,Z921⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z6298 u16 16) u80 80),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2527 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z260 8),Z4088,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 Z1076 93),Z5240,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z6470 u88 88) u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2874 120)⟩,⟨⟨Z475,Z4288,Z475,Z475⟩,⟨(R Z1278 u27 27),Z5533,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2151,(R Z6688 u64 64),Z2151,Z2151⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z587 u16 16),Z4603,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z6068,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2317 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z959,Z5089,Z959,Z959⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6321 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z7490,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z298,Z4138,Z298,Z298⟩,⟨Z1118,Z5318,Z1118,Z1118⟩,⟨(R Z1950 u46 46),Z6528,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z2970 u60 60)⟩,⟨⟨Z503,Z4345,Z503,Z503⟩,⟨Z1323,Z5633,Z1323,Z1323⟩,⟨Z2189,(R (R Z6785 u16 16) u80 80),Z2189,Z2189⟩,Z3359⟩,⟨⟨(R Z617 u80 80),Z4914,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1474 29),(R Z6121 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2364 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z994,Z5139,Z994,Z994⟩,⟨(R Z1736 u36 36),(R Z6354 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2652 u36 36) u60 60),(R Z7658 u88 88),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4172,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1154,Z5366,Z1154,Z1154⟩,⟨(R u39 Z1989 39),(R Z6568 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u91 Z3041 91)⟩,⟨⟨(R Z533 u27 27),Z4425,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1350,Z5910,Z1350,Z1350⟩,⟨Z2237,(R (R Z6933 u16 16) u80 80),Z2237,Z2237⟩,Z3451⟩,⟨⟨Z715,Z4943,Z715,Z715⟩,⟨(R u93 Z1496 93),Z6156,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2475,(R (R Z7409 u16 16) u80 80),Z2475,Z2475⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4986,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1534 93),Z6244,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4055,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1018,Z5213,Z1018,Z1018⟩,⟨(R u100 Z1855 100),Z6440,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u120 Z2776 120),(R (R Z7807 u64 64) u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z429,Z4256,Z429,Z429⟩,⟨(R u8 Z1204 8),Z5457,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z2110 109),Z6640,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z565,Z4528,Z565,Z565⟩,⟨Z1413,Z6024,Z1413,Z1413⟩,⟨(R u124 Z2280 124),Z7099,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z5064,Z926,Z926⟩,⟨(R Z1627 u16 16),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2531 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z4104,Z267,Z267⟩,⟨(R u93 Z1088 93),Z5261,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1927,(R Z6480 u88 88),Z1927,Z1927⟩,(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩,⟨⟨Z486,Z4295,Z486,Z486⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5552,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2158 u46 46),(R Z6708 u64 64),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3324⟩,⟨⟨Z593,Z4655,Z593,Z593⟩,⟨Z1451,(R Z6080 u116 116),Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z968,Z5096,Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z4146,(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨Z1128,Z5327,Z1128,Z1128⟩,⟨Z1970,Z6536,Z1970,Z1970⟩,(R u124 Z2987 124)⟩,⟨⟨Z507,Z4369,Z507,Z507⟩,⟨Z1330,Z5720,Z1330,Z1330⟩,⟨Z2198,(R (R Z6791 u16 16) u80 80),Z2198,Z2198⟩,Z3397⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4922,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1480 29),Z6130,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2421 109),(R Z7336 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,Z5158,Z998,Z998⟩,⟨(R u100 Z1753 100),Z6366,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2688 49),(R (R Z7666 u64 64) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z356 8),Z4198,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1167,Z5385,Z1167,Z1167⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6580 u116 116),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u124 Z3084 124)⟩,⟨⟨(R u91 Z541 91),Z4433,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1355,Z5956,Z1355,Z1355⟩,⟨Z2242,(R (R Z6938 u16 16) u80 80),Z2242,Z2242⟩,Z3456⟩,⟨⟨(R Z721 u80 80),Z4952,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1500,Z6178,Z1500,Z1500⟩,⟨(R Z2484 u80 80),(R (R Z7415 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z748 u16 16) u47 47),Z4960,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u29 Z1505 29),Z6194,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z147 8),Z3882,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1003,Z5178,Z1003,Z1003⟩,⟨(R Z1789 u36 36),Z6408,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u62 Z2742 62),(R (R Z7684 u64 64) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u8 Z365 8),Z4212,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1187,Z5420,Z1187,Z1187⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z6600 u64 64),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u91 Z546 91),Z4449,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),Z5980,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z7021 u64 64),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5022,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R Z6272 u116 116),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4068,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5224,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u100 Z1866 100),(R Z6456 u88 88),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u63 Z2805 63)⟩,⟨⟨Z459,Z4269,Z459,Z459⟩,⟨(R u8 Z1213 8),Z5489,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 Z2128 109),(R Z6658 u116 116),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z574,Z4535,Z574,Z574⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z6042 u16 16) u80 80),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u124 Z2287 124),(R Z7151 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3797,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,Z5075,Z931,Z931⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6312 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,Z4127,Z291,Z291⟩,⟨Z1107,Z5280,Z1107,Z1107⟩,⟨Z1937,Z6500,Z1937,Z1937⟩,Z2942⟩,⟨⟨Z496,Z4320,Z496,Z496⟩,⟨Z1310,Z5572,Z1310,Z1310⟩,⟨Z2182,(R (R Z6749 u16 16) u80 80),Z2182,Z2182⟩,Z3333⟩,⟨⟨Z607,Z4904,Z607,Z607⟩,⟨(R u124 Z1457 124),Z6102,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2326 109),(R Z7231 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3852,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z980 91),Z5108,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6340 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7637 u88 88) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4162,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R Z1142 u88 88),Z5335,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,Z6542,Z1975,Z1975⟩,(R u63 Z3016 63)⟩,⟨⟨Z512,Z4385,Z512,Z512⟩,⟨Z1341,Z5802,Z1341,Z1341⟩,⟨Z2209,(R Z6818 u88 88),Z2209,Z2209⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4930,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z6140,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z772 u80 80),Z4970,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6212 u116 116),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2502 49),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3886,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1007,Z5197,Z1007,Z1007⟩,⟨(R Z1817 u103 103),Z6418,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 Z2754 62),Z7734,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4226,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1195 u88 88),Z5426,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6614,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z551,Z4517,Z551,Z551⟩,⟨(R u91 Z1406 91),Z5996,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u124 Z2271 124),(R (R Z7069 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,Z5037,Z906,Z906⟩,⟨(R u93 Z1581 93),Z6288,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z251 8),Z4079,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u29 Z1044 29),Z5230,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z6464 u88 88),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z471,Z4280,Z471,Z471⟩,⟨Z1254,Z5514,Z1254,Z1254⟩,⟨Z2145,(R (R Z6672 u64 64) u116 116),Z2145,Z2145⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z581,Z4596,Z581,Z581⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z6056 u88 88),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2314 109),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,Z5082,Z936,Z936⟩,⟨(R Z1655 u80 80),(R (R Z6317 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u72 72),Z4134,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1114,Z5313,Z1114,Z1114⟩,⟨(R Z1946 u46 46),Z6516,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u62 Z2963 62)⟩,⟨⟨Z500,Z4328,Z500,Z500⟩,⟨Z1317,Z5603,Z1317,Z1317⟩,⟨Z2186,(R (R Z6780 u16 16) u80 80),Z2186,Z2186⟩,Z3351⟩,⟨⟨(R Z614 u80 80),Z4908,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),Z6114,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z5118,Z991,Z991⟩,⟨(R Z1733 u36 36),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R Z7651 u64 64) u88 88),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R Z347 u72 72),Z4168,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1147 u88 88),Z5346,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1983 39),Z6556,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3033 124)⟩,⟨⟨Z521,Z4402,Z521,Z521⟩,⟨Z1347,Z5890,Z1347,Z1347⟩,⟨Z2223,(R (R Z6886 u16 16) u80 80),Z2223,Z2223⟩,Z3432⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4938,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1492 93),(R Z6148 u116 116),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2469,(R (R (R Z7405 u16 16) u80 80) u116 116),Z2469,Z2469⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z830,Z4980,Z830,Z830⟩,⟨(R u93 Z1529 93),(R Z6232 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u100 Z183 100),Z4051,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1014,Z5208,Z1014,Z1014⟩,⟨(R u100 Z1849 100),(R Z6428 u116 116),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2770,Z7750,Z2770,Z2770⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4235,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1199 u88 88),Z5437,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6628 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u91 Z557 91),Z4525,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1410 91),Z6012,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u100 Z2277 100),(R (R Z7078 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z5059,Z922,Z922⟩,⟨(R u93 Z1593 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z261 8),Z4094,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1077 93),Z5241,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R (R Z6472 u88 88) u116 116),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2880 120)⟩,⟨⟨Z478,Z4290,Z478,Z478⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5535,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2152,Z6692,Z2152,Z2152⟩,Z3317⟩,⟨⟨(R Z588 u16 16),Z4604,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1447 91),Z6072,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2318 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z960 u27 27),Z5091,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1659,(R (R Z6322 u16 16) u80 80),Z1659,Z1659⟩,⟨(R u49 Z2586 49),(R Z7501 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z299 u72 72),Z4139,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1119,Z5320,Z1119,Z1119⟩,⟨Z1963,(R Z6532 u64 64),Z1963,Z1963⟩,(R u124 Z2975 124)⟩,⟨⟨Z504,Z4350,Z504,Z504⟩,⟨Z1327,Z5638,Z1327,Z1327⟩,⟨Z2191,(R (R Z6786 u16 16) u80 80),Z2191,Z2191⟩,Z3392⟩,⟨⟨Z618,Z4915,Z618,Z618⟩,⟨(R u29 Z1475 29),(R Z6122 u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2381 u126 126),(R Z7332 u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z995,Z5141,Z995,Z995⟩,⟨(R u100 Z1749 100),(R Z6356 u88 88),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R Z7659 u64 64) u88 88),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4190,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1155,Z5367,Z1155,Z1155⟩,⟨(R u39 Z1993 39),Z6570,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z536 u27 27),Z4426,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1351,Z5914,Z1351,Z1351⟩,⟨Z2238,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2238,Z2238⟩,Z3452⟩,⟨⟨(R Z718 u80 80),Z4945,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1497 93),Z6164,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2478,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2478,Z2478⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5003,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,(R Z6248 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4058,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1023,Z5215,Z1023,Z1023⟩,⟨(R u100 Z1857 100),(R Z6448 u64 64),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z434 65),Z4258,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1206,Z5458,Z1206,Z1206⟩,⟨(R u109 Z2115 109),Z6644,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z567,Z4529,Z567,Z567⟩,⟨Z1424,(R Z6028 u64 64),Z1424,Z1424⟩,⟨(R u124 (R u100 Z2282 100) 124),(R Z7106 u64 64),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z5067,Z927,Z927⟩,⟨(R Z1628 u64 64),(R (R Z6306 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2532 49),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z4122,Z281,Z281⟩,⟨Z1091,Z5262,Z1091,Z1091⟩,⟨Z1930,(R Z6484 u88 88),Z1930,Z1930⟩,(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩,⟨⟨Z488,Z4296,Z488,Z488⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5553,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2159 u46 46),(R (R Z6716 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3325⟩,⟨⟨Z595,Z4656,Z595,Z595⟩,⟨(R u124 Z1452 124),Z6084,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,Z5097,Z969,Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6330 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z7585,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z305 8),Z4147,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1138,Z5329,Z1138,Z1138⟩,⟨Z1971,Z6537,Z1971,Z1971⟩,(R u124 Z2988 124)⟩,⟨⟨Z508,Z4372,Z508,Z508⟩,⟨Z1332,Z5732,Z1332,Z1332⟩,⟨Z2199,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2199,Z2199⟩,Z3399⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4923,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6132,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2435,(R Z7341 u88 88),Z2435,Z2435⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,Z5159,Z999,Z999⟩,⟨Z1755,(R Z6378 u116 116),Z1755,Z1755⟩,⟨(R u49 Z2693 49),(R (R Z7667 u88 88) u116 116),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z357 8),Z4200,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1169,Z5397,Z1169,Z1169⟩,⟨(R (R u39 Z2001 39) u47 47),Z6584,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u124 Z3085 124)⟩,⟨⟨Z542,Z4434,Z542,Z542⟩,⟨Z1356,Z5964,Z1356,Z1356⟩,⟨Z2243,(R (R (R Z6940 u16 16) u80 80) u116 116),Z2243,Z2243⟩,Z3458⟩,⟨⟨Z722,Z4953,Z722,Z722⟩,⟨(R u29 Z1501 29),Z6184,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2486 u80 80),(R (R Z7416 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30451 ok30451)
