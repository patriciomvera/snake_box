import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s21290 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7896125283639350624284) (lf 548869) (lf 548869)) (node (lf 7986405415) (lf 8265105214304626065460) (lf 7986405415) (lf 7986405415)) (node (lf 1153045214564942040) (lf 127550328242184) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326247)) (node (node (lf 3557007381) (lf 9371765731446508404766) (lf 3557007381) (lf 3557007381)) (node (lf 8523358271) (lf 9298239982621621616704) (lf 8523358271) (lf 8523358271)) (node (lf 8855486620552901755048) (lf 8781532965983954173972) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3187075)) (node (node (lf 303139) (lf 963862685006069800) (lf 303139) (lf 303139)) (node (lf 15772262603) (lf 139654889193596) (lf 15772262603) (lf 15772262603)) (lf 1657386792662138960) (lf 1080956280485314600)) (node (node (lf 11068532857727317475340) (lf 98967723868206) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15034163414) (lf 1044926383417786406) (lf 15034163414) (lf 15034163414)) (lf 14093884496544365527102) (lf 6420178592157042720796))) (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (node (lf 434217) (lf 900819986669961270) (lf 434217) (lf 434217)) (node (lf 1089999768121016482) (lf 107757508788232) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3195205)) (node (node (lf 5838725143) (lf 9371864810638310735902) (lf 5838725143) (lf 5838725143)) (node (lf 1581121) (lf 9298239987019668127816) (lf 1581121) (lf 1581121)) (node (lf 62129722466349) (lf 882795692287361060) (lf 62129722466349) (lf 62129722466349)) (lf 711654507528044572)) (node (node (lf 99517413499013) (lf 7895990184446622285868) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306960629957) (lf 127553751547912) (lf 130306960629957) (lf 130306960629957)) (lf 68727329169461) (lf 864790095440904244)) (node (node (lf 11142328850567594852390) (lf 8855337970971087274030) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1827019) (lf 1130534361507938372) (lf 1827019) (lf 1827019)) (lf 1157564759124345056) (lf 92369446043676))) (node (node (node (lf 2617368583) (lf 7895981169550786134046) (lf 2617368583) (lf 2617368583)) (node (lf 1564851) (lf 9298167919530025418806) (lf 1564851) (lf 1564851)) (node (lf 15906676933) (lf 129749619949580) (lf 15906676933) (lf 15906676933)) (lf 3391835)) (node (node (lf 188425) (lf 138549069316126) (lf 188425) (lf 188425)) (node (lf 125358017413317) (lf 9371954907919625748556) (lf 125358017413317) (lf 125358017413317)) (node (lf 130307497500845) (lf 1153049059096592422) (lf 130307497500845) (lf 130307497500845)) (lf 1080949679992627228)) (node (node (lf 8486322024707362447522) (lf 9297978762848117375020) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5839167571) (lf 882786895388696596) (lf 5839167571) (lf 5839167571)) (lf 140204310323415) (lf 1008911880586788928)) (node (node (lf 1581229) (lf 8855446057362144362542) (lf 1581229) (lf 1581229)) (node (lf 6241820701) (lf 1130533263338471512) (lf 6241820701) (lf 6241820701)) (lf 3178761) (lf 8264925057125391384604))) (node (node (node (lf 25840603750411) (lf 9371729702649489375262) (lf 25840603750411) (lf 25840603750411)) (node (lf 8389107765) (lf 963875879145603136) (lf 8389107765) (lf 8389107765)) (node (lf 1958119) (lf 738671705165299726) (lf 1958119) (lf 1958119)) (lf 3211625)) (node (node (lf 85837127663780156267462668) (lf 7379517376979811090472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535120437257) (lf 17046683732) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194343) (lf 140751984590928) (lf 16175194343) (lf 16175194343)) (lf 963857187447791646)) (node (node (lf 15637749927) (lf 8855401020266358947884) (lf 15637749927) (lf 15637749927)) (node (lf 16577667287) (lf 1130537656955863062) (lf 16577667287) (lf 16577667287)) (lf 2056427) (lf 117653516222531)) (node (node (lf 3557187621) (lf 8855301945472603127860) (lf 3557187621) (lf 3557187621)) (node (lf 1843423) (lf 1130534364192292972) (lf 1843423) (lf 1843423)) (lf 3473693) (lf 7896026204447548293148)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298077833243826683932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855784546461073558) (lf 9371909858729212428340) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942147) (lf 882786895388639240) (lf 942147) (lf 942147)) (lf 3506477)) (node (node (lf 46732801187861) (lf 8265006123018195828766) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243487) (lf 9372081002112122585152) (lf 4228243487) (lf 4228243487)) (node (lf 109412288176133265261412394) (lf 8781623037976501747732) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3416479)) (node (node (lf 1351843) (lf 8265105207707556298792) (lf 1351843) (lf 1351843)) (node (lf 1679437) (lf 137998641561608) (lf 1679437) (lf 1679437)) (lf 17248952559) (lf 783720904101576748)) (node (node (lf 15906218155) (lf 8855256906177794457646) (lf 15906218155) (lf 15906218155)) (node (lf 761939) (lf 1130534359494672422) (lf 761939) (lf 761939)) (lf 9445881521099733975230) (lf 711654508668895260))) (node (node (node (lf 4630618117) (lf 9298239962830412316700) (lf 4630618117) (lf 4630618117)) (node (lf 499739) (lf 7896125297933001785398) (lf 499739) (lf 499739)) (node (lf 7047258181) (lf 118753162035208) (lf 7047258181) (lf 7047258181)) (lf 3391821)) (node (node (lf 100615985488019) (lf 1144001175227105310) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581245) (lf 963882476215369804) (lf 1581245) (lf 1581245)) (node (lf 139104396091627) (lf 1071946878650286116) (lf 139104396091627) (lf 139104396091627)) (lf 810737553593761820)) (node (node (lf 8412526040113556504708) (lf 7084360466799689891884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129757137707210) (lf 138004682096648) (lf 129757137707210) (lf 129757137707210)) (lf 138554908754148) (lf 864791194952532022)) (node (node (lf 1071961176664260774) (lf 112161863598126) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2056403) (lf 140754334285892) (lf 2056403) (lf 2056403)) (lf 1157563658807279808) (lf 6715389547731715719196))) (node (node (node (lf 1368199) (lf 9297933719155262193694) (lf 1368199) (lf 1368199)) (node (lf 1466539) (lf 9372026953419035902006) (lf 1466539) (lf 1466539)) (node (lf 15369543845) (lf 140748494503948) (lf 15369543845) (lf 15369543845)) (lf 3318163)) (node (node (lf 729097) (lf 7895981175048344272936) (lf 729097) (lf 729097)) (node (lf 125358017388676) (lf 139651667968076) (lf 125358017388676) (lf 125358017388676)) (node (lf 8855504637150434525356) (lf 972885277557784644) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1144003926019784732)) (node (node (lf 1384489) (lf 8265006130714777223212) (lf 1384489) (lf 1384489)) (node (lf 64327403610181) (lf 1130534358286712852) (lf 64327403610181) (lf 64327403610181)) (lf 1144050111280365782) (lf 12885450816)) (node (node (lf 1974465) (lf 138550143057966) (lf 1974465) (lf 1974465)) (node (lf 15101305037) (lf 1130538760896692312) (lf 15101305037) (lf 15101305037)) (lf 3326217) (lf 7084360458003596869660))) (node (node (node (lf 1215997189164187654) (lf 810734799982854174) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12953559221) (lf 1135012667535818816) (lf 12953559221) (lf 12953559221)) (node (lf 1892519) (lf 140748494503950) (lf 1892519) (lf 1892519)) (lf 3359083)) (node (node (lf 10551960982613777399822) (lf 864783493069537320) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333810761) (lf 9371954913417183887446) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943791) (lf 8707908156658962727000) (lf 16040943791) (lf 16040943791)) (lf 1134993975838007326)) (node (node (lf 3154485291) (lf 8855446056262632734764) (lf 3154485291) (lf 3154485291)) (node (lf 16577650839) (lf 1130494776941264932) (lf 16577650839) (lf 16577650839)) (lf 14020088513050138345532) (lf 138546787287107)) (node (node (lf 7852171285) (lf 900818887158333492) (lf 7852171285) (lf 7852171285)) (node (lf 14967038111) (lf 1108015258960576620) (lf 14967038111) (lf 14967038111)) (lf 3408159) (lf 9371765730346996776988)))) (node (node (node (node (lf 1335429) (lf 10469670940) (lf 1335429) (lf 1335429)) (node (lf 1107989974220062870) (lf 138550545711156) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990885) (lf 747687700647411720) (lf 1990885) (lf 1990885)) (lf 3522875)) (node (node (lf 85771907383428) (lf 9371810767442782191646) (lf 85771907383428) (lf 85771907383428)) (node (lf 17114341567) (lf 1080973869248577608) (lf 17114341567) (lf 17114341567)) (node (lf 16040943787) (lf 738672807629848598) (lf 16040943787) (lf 16040943787)) (lf 3539325)) (node (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 91269867290632) (lf 42336231399437) (lf 42336231399437)) (lf 7986913395) (lf 1080958479508570156)) (node (node (lf 15906349229) (lf 7527136368864564609070) (lf 15906349229) (lf 15906349229)) (node (lf 680011) (lf 140754334040102) (lf 680011) (lf 680011)) (lf 141304359002337) (lf 86871887822876))) (node (node (node (lf 11074183301) (lf 6420223629252828135454) (lf 11074183301) (lf 11074183301)) (node (lf 516123) (lf 1080963973643927606) (lf 516123) (lf 516123)) (node (lf 7852564549) (lf 1062968266563715080) (lf 7852564549) (lf 7852564549)) (lf 3391829)) (node (node (lf 118209782210711) (lf 9298122870339612098590) (lf 118209782210711) (lf 118209782210711)) (node (lf 614467) (lf 1144026463994544204) (lf 614467) (lf 614467)) (node (lf 130307900154029) (lf 1153049058962374692) (lf 130307900154029) (lf 130307900154029)) (lf 900805692213452828)) (node (node (lf 88859811120682653817520134) (lf 8855247897879028072492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15973728458) (lf 17181925384) (lf 15973728458) (lf 15973728458)) (lf 138554908639412) (lf 12214362166)) (node (node (lf 1433769) (lf 11677630510) (lf 1433769) (lf 1433769)) (node (lf 9224371956932425629850) (lf 138004279394384) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227907) (lf 94568469331996))) (node (node (node (lf 111062084173963) (lf 7084333437505344225310) (lf 111062084173963) (lf 111062084173963)) (node (lf 2056347) (lf 8265042170506912530496) (lf 2056347) (lf 2056347)) (node (lf 7047274535) (lf 140750642249740) (lf 7047274535) (lf 7047274535)) (lf 3473761)) (node (node (lf 1286299) (lf 9297933724652820332584) (lf 1286299) (lf 1286299)) (node (lf 15503909065) (lf 14362001492) (lf 15503909065) (lf 15503909065)) (node (lf 1957999) (lf 8707836088069808390212) (lf 1957999) (lf 1957999)) (lf 810734798842003486)) (node (node (lf 2751782921) (lf 7527172396562072010796) (lf 2751782921) (lf 2751782921)) (node (lf 102762089264516544363790356) (lf 1130494776001740822) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1144050110474928310) (lf 13422362691)) (node (node (lf 3691405331) (lf 8855256909476329340980) (lf 3691405331) (lf 3691405331)) (node (lf 16980353181) (lf 140754334449752) (lf 16980353181) (lf 16980353181)) (lf 3162383) (lf 7896017197248293535772))) (node (node (node (lf 10134659219) (lf 9297969747952281223198) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 117660629778496) (lf 16980091061) (lf 16980091061)) (node (lf 13282160193960349040680) (lf 140753326931982) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408241)) (node (node (lf 1581215) (lf 105564391079976) (lf 1581215) (lf 1581215)) (node (lf 14564270277) (lf 138552827412566) (lf 14564270277) (lf 14564270277)) (node (lf 9372026984762366017710) (lf 1153055659521900632) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 810740302842593320)) (node (node (lf 15772000427) (lf 131952938975276) (lf 15772000427) (lf 15772000427)) (node (lf 5973401685) (lf 1062939682415673380) (lf 5973401685) (lf 5973401685)) (lf 141304224653501) (lf 1135024762163740739)) (node (node (lf 846776247694688404) (lf 8855355988668131672116) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1843297) (lf 1130538762373087342) (lf 1843297) (lf 1843297)) (lf 3522847) (lf 8265006121918684200988)))) (node (node (node (node (lf 1204363) (lf 8855401011470265925660) (lf 1204363) (lf 1204363)) (node (lf 4362526761) (lf 7896071254737473241142) (lf 4362526761) (lf 4362526761)) (node (lf 1892515) (lf 140748494503944) (lf 1892515) (lf 1892515)) (lf 3473729)) (node (node (lf 98966516703364) (lf 7896125284738862252062) (lf 98966516703364) (lf 98966516703364)) (node (lf 12819226783) (lf 123158724870216) (lf 12819226783) (lf 12819226783)) (node (lf 68726792478765) (lf 747687703466000420) (lf 68726792478765) (lf 68726792478765)) (lf 3473791)) (node (node (lf 88255274414891845003001860) (lf 9298239969427482083368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551661581) (lf 16844980232) (lf 59928551661581) (lf 59928551661581)) (lf 16309182643) (lf 918829992434565166)) (node (node (lf 25841409253391) (lf 105564793733166) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810635) (lf 1130522266879852612) (lf 1810635) (lf 1810635)) (lf 141304358772929) (lf 6641584557038233780252))) (node (node (node (lf 1006706695) (lf 9297915704756752678942) (lf 1006706695) (lf 1006706695)) (node (lf 1564861) (lf 8265105215404137693238) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 1108015258624950280) (lf 16443580645) (lf 16443580645)) (lf 3424599)) (node (node (lf 963870385950048390) (lf 9298167906335885885470) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681079912863791333380) (lf 9371909871923351961676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104396091565) (lf 1071947978161913894) (lf 139104396091565) (lf 139104396091565)) (lf 963856087936163868)) (node (node (lf 100617059360903) (lf 819749695819005996) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192777) (lf 138004547862540) (lf 62128917192777) (lf 62128917192777)) (lf 13798700558169410289718) (lf 918839888039215168)) (node (node (lf 1974447) (lf 8855401021365870575662) (lf 1974447) (lf 1974447)) (node (lf 8389402717) (lf 17181139024) (lf 8389402717) (lf 8389402717)) (lf 3482023) (lf 7084333436405832597532))) (node (node (node (lf 42334217674757) (lf 8264925058224903012382) (lf 42334217674757) (lf 42334217674757)) (node (lf 4362575901) (lf 8265060184905422045248) (lf 4362575901) (lf 4362575901)) (node (lf 16577798375) (lf 140751984590860) (lf 16577798375) (lf 16577798375)) (lf 3195235)) (node (node (lf 1286173) (lf 9371729708147047514152) (lf 1286173) (lf 1286173)) (node (lf 126458200129670) (lf 1144037459110920276) (lf 126458200129670) (lf 126458200129670)) (node (lf 69826438324271) (lf 9076861041537218084932) (lf 69826438324271) (lf 69826438324271)) (lf 864777994370547742)) (node (node (lf 7046766629) (lf 963864884029325356) (lf 7046766629) (lf 7046766629)) (node (lf 103367511432038939215151126) (lf 1130531059885998102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007723) (lf 1080976071694614604)) (node (node (lf 16308936883) (lf 7527136372163099492404) (lf 16308936883) (lf 16308936883)) (node (lf 8523604055) (lf 1130538761970434152) (lf 8523604055) (lf 8523604055)) (lf 3424537) (lf 9371756723147742019612))) (node (node (node (lf 1220629) (lf 819741999237611550) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 123158187999296) (lf 1564735) (lf 1564735)) (node (lf 13282160193960214593576) (lf 747678907372978196) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3162487)) (node (node (lf 15101075613) (lf 8265060171711282511912) (lf 15101075613) (lf 15101075613)) (node (lf 127557845983428) (lf 138553498501216) (lf 127557845983428) (lf 127557845983428)) (node (lf 62129856913489) (lf 9076897092324469669996) (lf 62129856913489) (lf 62129856913489)) (lf 918826693899681832)) (node (node (lf 1417261) (lf 6715425586424339398702) (lf 1417261) (lf 1417261)) (node (lf 5973385289) (lf 140754334023716) (lf 5973385289) (lf 5973385289)) (lf 9445872513899808129212) (lf 16912449603)) (node (node (lf 9002857884217955877012) (lf 1080962874132299828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1585320401457315920) (lf 81365202731016) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162407) (lf 9371810766343270563868))))) (node (node (node (node (node (lf 90119) (lf 8265060165114212745244) (lf 90119) (lf 90119)) (node (lf 7986405399) (lf 8855401024664405458996) (lf 7986405399) (lf 7986405399)) (node (lf 843877) (lf 129749619933192) (lf 843877) (lf 843877)) (lf 3375405)) (node (node (lf 5704491029) (lf 7527136360068471586846) (lf 5704491029) (lf 5704491029)) (node (lf 4228309039) (lf 9372026958916594040896) (lf 4228309039) (lf 4228309039)) (node (lf 1080992019110232232) (lf 972858889278717972) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3219847)) (node (node (lf 319523) (lf 1008898681950863400) (lf 319523) (lf 319523)) (node (lf 13758980235) (lf 16844423176) (lf 13758980235) (lf 13758980235)) (lf 132507192107241) (lf 11275624488)) (node (node (lf 11068532865973856059404) (lf 9371756733043346669614) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14564376776) (lf 1130531060959739942) (lf 14564376776) (lf 14564376776)) (lf 141304358953199) (lf 6641539521041959993372))) (node (node (node (lf 4630585349) (lf 9298167905236374257692) (lf 4630585349) (lf 4630585349)) (node (lf 532521) (lf 8855337975369133785142) (lf 532521) (lf 532521)) (node (lf 1876069) (lf 972885277557686280) (lf 1876069) (lf 1876069)) (lf 3227973)) (node (node (lf 5838921751) (lf 1080950779504394270) (lf 5838921751) (lf 5838921751)) (node (lf 175926223028284) (lf 9372026963314640552008) (lf 175926223028284) (lf 175926223028284)) (node (lf 68726792429613) (lf 1153029267752779812) (lf 68726792429613) (lf 68726792429613)) (lf 756694358065217564)) (node (node (lf 125906229502117) (lf 8264925065921484406828) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062970472097464516) (lf 138004279394312) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 13724904574675183108148) (lf 98966985932852)) (node (node (lf 11142328850567594852366) (lf 109962840309806) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2056415) (lf 1130538759554515012) (lf 2056415) (lf 2056415)) (lf 1157564759124345024) (lf 9297915703657241051164))) (node (node (node (lf 2617434119) (lf 8264916051025648255006) (lf 2617434119) (lf 2617434119)) (node (lf 1564843) (lf 9371954895824997842998) (lf 1564843) (lf 1564843)) (node (lf 15906676901) (lf 747678904554258444) (lf 15906676901) (lf 15906676901)) (lf 3440987)) (node (node (lf 729111) (lf 139648580960286) (lf 729111) (lf 729111)) (node (lf 112163609419908) (lf 131955086458956) (lf 112163609419908) (lf 112163609419908)) (node (lf 139104127393965) (lf 9076861025044543668262) (lf 139104127393965) (lf 139104127393965)) (lf 10940022812)) (node (node (lf 8486285992611741450374) (lf 7527136367765052981292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309215443) (lf 1130522263658627092) (lf 16309215443) (lf 16309215443)) (lf 140204310323383) (lf 1008911876090257472)) (node (node (lf 1974445) (lf 123156980039726) (lf 1974445) (lf 1974445)) (node (lf 8389369933) (lf 1071975468972752984) (lf 8389369933) (lf 8389369933)) (lf 3211529) (lf 95667980976156))) (node (node (node (lf 25840603750407) (lf 7084360459103108497438) (lf 25840603750407) (lf 25840603750407)) (node (lf 4094009373) (lf 1008911876090396736) (lf 4094009373) (lf 4094009373)) (node (lf 16040911015) (lf 972858889278226446) (lf 16040911015) (lf 16040911015)) (lf 3228009)) (node (node (lf 990895282651873428) (lf 7527091329569755938856) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57730333745221) (lf 1144052852273938516) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114734831) (lf 140753058463824) (lf 17114734831) (lf 17114734831)) (lf 1008895937332641822)) (node (node (lf 15637749925) (lf 117659287601196) (lf 15637749925) (lf 15637749925)) (node (lf 14564384919) (lf 1130538756467507222) (lf 14564384919) (lf 14564384919)) (lf 2072701) (lf 123151745450051)) (node (node (lf 7852171315) (lf 105565196386356) (lf 7852171315) (lf 7852171315)) (node (lf 17114603743) (lf 1130537662727225452) (lf 17114603743) (lf 17114603743)) (lf 3490077) (lf 8264961085922410414108)))) (node (node (node (node (lf 1106053) (lf 9371864809538799108124) (lf 1106053) (lf 1106053)) (node (lf 1107989974220161190) (lf 123157382692916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 106994141370981130044981282) (lf 81369229328392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023)) (node (node (lf 99516339626131) (lf 8855301933377975222302) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341871) (lf 8265060189303468556360) (lf 8523341871) (lf 8523341871)) (node (lf 16040960235) (lf 1153040261795479572) (lf 16040960235) (lf 16040960235)) (lf 3441021)) (node (node (lf 1368227) (lf 117659019165736) (lf 1368227) (lf 1368227)) (node (lf 44535388921925) (lf 137998775795720) (lf 44535388921925) (lf 44535388921925)) (lf 16175177961) (lf 864785697394393132)) (node (node (lf 130303739125925) (lf 100067235512366) (lf 130303739125925) (lf 130303739125925)) (node (lf 761931) (lf 1130537658029604902) (lf 761931) (lf 761931)) (lf 9445881521099197104318) (lf 7895918118056491204636))) (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (node (lf 1007677) (lf 8265060179407863906358) (lf 1007677) (lf 1007677)) (node (lf 7047258149) (lf 127550328799240) (lf 7047258149) (lf 7047258149)) (lf 3457357)) (node (node (lf 118208171532435) (lf 8265105202209998159902) (lf 118208171532435) (lf 118208171532435)) (node (lf 17248559293) (lf 1008918473160163404) (lf 17248559293) (lf 17248559293)) (node (lf 132507057873101) (lf 1107975676206120996) (lf 132507057873101) (lf 132507057873101)) (lf 819740898585133084)) (node (node (lf 1368103) (lf 7527082324569524437036) (lf 1368103) (lf 1368103)) (node (lf 129757137707204) (lf 138005084798984) (lf 129757137707204) (lf 129757137707204)) (lf 1135041812513980596) (lf 1008906383028650038)) (node (node (lf 11745468585) (lf 9298077843139431333934) (lf 11745468585) (lf 11745468585)) (node (lf 1728667) (lf 118753162035227) (lf 1728667) (lf 1728667)) (lf 3162371) (lf 7084324429206577840156))) (node (node (node (lf 4899282953) (lf 9371720695450234617886) (lf 4899282953) (lf 4899282953)) (node (lf 1466523) (lf 138550679928886) (lf 1466523) (lf 1466523)) (node (lf 1892455) (lf 1062940778772611084) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 1261056275651919880) (lf 8264916056523206393896) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1761481) (lf 9372081008709192351820) (lf 1761481) (lf 1761481)) (node (lf 9298240007368015970476) (lf 1044942872669454404) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 1144000075715338268)) (node (node (lf 2751782949) (lf 8855301941074556616748) (lf 2751782949) (lf 2751782949)) (node (lf 64327403610133) (lf 1130537656821645332) (lf 64327403610133) (lf 64327403610133)) (lf 1144050111280365750) (lf 1135012670153392192)) (node (node (lf 1080969475363537064) (lf 139649654702126) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 16980386013) (lf 140751984590875) (lf 16980386013) (lf 16980386013)) (lf 3178765) (lf 7379508363183486566428))) (node (node (node (lf 1215997190170861578) (lf 7896017198347805163550) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 16980123837) (lf 1144019866924777536) (lf 16980123837) (lf 16980123837)) (node (lf 1908841) (lf 17180524558) (lf 1908841) (lf 1908841)) (lf 3244397)) (node (node (lf 14966579351) (lf 7896071247040891846696) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852041) (lf 131955757547606) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718439) (lf 1153049062452035672) (lf 17114718439) (lf 17114718439)) (lf 1144003926154002462)) (node (node (lf 7181033515) (lf 123156845821996) (lf 7181033515) (lf 7181033515)) (node (lf 9076798002144061571222) (lf 1130522264732368932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852565098911132447113276) (lf 139646433132611)) (node (node (lf 64324987297813) (lf 109963242962996) (lf 64324987297813) (lf 64324987297813)) (node (lf 2089183) (lf 1130538762238869612) (lf 2089183) (lf 2089183)) (lf 3440927) (lf 7527136358968959959068)))) (node (node (node (node (lf 1138823) (lf 1134992876326518812) (lf 1138823) (lf 1138823)) (node (lf 9076653868811560468630) (lf 139650057355316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 90165322481672) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 98966516703378) (lf 8855337962174994251806) (lf 98966516703378) (lf 98966516703378)) (node (lf 12819292335) (lf 13422461000) (lf 12819292335) (lf 12819292335)) (node (lf 9224444023324234301610) (lf 972859988790345750) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103)) (node (node (lf 29140078370853) (lf 9298167911833444024360) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928820162629) (lf 137999849668616) (lf 59928820162629) (lf 59928820162629)) (lf 16577896691) (lf 11544059948)) (node (node (lf 130304812884133) (lf 864786791604420654) (lf 130304812884133) (lf 130304812884133)) (node (lf 104576584825608356753915930) (lf 107757508788251) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304359002305) (lf 9297870667660967264284))) (node (node (node (lf 13221666949) (lf 6715371534432717832222) (lf 13221666949) (lf 13221666949)) (node (lf 1007679) (lf 12214501430) (lf 1007679) (lf 1007679)) (node (lf 7852564517) (lf 140751984590856) (lf 7852564517) (lf 7852564517)) (lf 3424597)) (node (node (lf 819742003734659206) (lf 9371909846634584522782) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 680003) (lf 8265105227498765598796) (lf 680003) (lf 680003)) (node (lf 139104396091621) (lf 9076861023945032040484) (lf 139104396091621) (lf 139104396091621)) (lf 918823944650850332)) (node (node (lf 88859811120685952352403462) (lf 98967589650476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750395977) (lf 138001863180300) (lf 53331750395977) (lf 53331750395977)) (lf 2023543) (lf 1135007169977540662)) (node (node (lf 16174669993) (lf 1135002771931168814) (lf 16174669993) (lf 16174669993)) (node (lf 1810525) (lf 129752774836304) (lf 1810525) (lf 1810525)) (lf 3293443) (lf 9297933718055750565916))) (node (node (node (lf 24740957888523) (lf 7527055295275178770462) (lf 24740957888523) (lf 24740957888523)) (node (lf 9224227824150015983770) (lf 109964048269376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449927719) (lf 118753162035212) (lf 7449927719) (lf 7449927719)) (lf 3490145)) (node (node (lf 1302683) (lf 7895990182247599030312) (lf 1302683) (lf 1302683)) (node (lf 14430052487) (lf 1135024762163740756) (lf 14430052487) (lf 14430052487)) (node (lf 62129856929839) (lf 1153040265016705092) (lf 62129856929839) (lf 62129856929839)) (lf 819744752982736926)) (node (node (lf 7046766631) (lf 109962706092076) (lf 7046766631) (lf 7046766631)) (node (lf 102762974726248130400632852) (lf 882787994900324374) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9372058511608756486326) (lf 112161125466188)) (node (node (lf 7717969971) (lf 100067638165556) (lf 7717969971) (lf 7717969971)) (node (lf 6510338135) (lf 1062977065811017832) (lf 6510338135) (lf 6510338135)) (lf 3211535) (lf 8855247889082935050268))) (node (node (node (lf 14161191059) (lf 9371756724247253647390) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 9298122889031309770816) (lf 12684992669) (lf 12684992669)) (node (lf 108807456308923179341512744) (lf 6125057704176870785044) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457393)) (node (node (lf 1843359) (lf 9298023796645367906344) (lf 1843359) (lf 1843359)) (node (lf 15638012101) (lf 139652339056726) (lf 15638012101) (lf 15638012101)) (node (lf 1974385) (lf 1153056759033544792) (lf 1974385) (lf 1974385)) (lf 819747502097350696)) (node (node (lf 11745452171) (lf 138550008840236) (lf 11745452171) (lf 11745452171)) (node (lf 6510288983) (lf 1071946881670430756) (lf 6510288983) (lf 6510288983)) (lf 9445872513900345131228) (lf 15033172035)) (node (node (lf 1098981675319574692) (lf 112162266251316) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12986944728738600517712) (lf 140754334629998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195173) (lf 8855301932278463594524)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (node (lf 532535) (lf 8265006136212335362102) (lf 532535) (lf 532535)) (node (lf 1990891) (lf 1044926379994693640) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 1237015) (lf 8265060166213724373022) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 9298167929425630068808) (lf 17114325167) (lf 17114325167)) (node (lf 62129722662957) (lf 8560036937906308562980) (lf 62129722662957) (lf 62129722662957)) (lf 3506559)) (node (node (lf 99517413531813) (lf 138549740404776) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947140) (lf 118753161601032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9224480056519836713138) (lf 1008901984982138926)) (node (node (lf 34637770711055) (lf 9298023799943902789678) (lf 34637770711055) (lf 34637770711055)) (node (lf 2056413) (lf 1130531062973005892) (lf 2056413) (lf 2056413)) (lf 141304224686305) (lf 7084306414808068325404))) (node (node (node (lf 1543577607) (lf 6420241643651337650206) (lf 1543577607) (lf 1543577607)) (node (lf 1548467) (lf 8855401025763917086774) (lf 1548467) (lf 1548467)) (node (lf 15638241477) (lf 140753326931976) (lf 15638241477) (lf 15638241477)) (lf 3490135)) (node (node (lf 963870386419851398) (lf 9371954882630858309662) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97926681115941660810297348) (lf 8855446073854818779212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507057627309) (lf 140748629082150) (lf 132507057627309) (lf 132507057627309)) (lf 1008895937198424092)) (node (node (lf 127005875364007) (lf 7896026213243641315372) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513262256791060552) (lf 129752774836238) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 140204310421719) (lf 105558753960000)) (node (node (lf 12953428137) (lf 117659421818926) (lf 12953428137) (lf 12953428137)) (node (lf 6510321693) (lf 1044953871208480856) (lf 6510321693) (lf 6510321693)) (lf 3514795) (lf 7527055294175667142684))) (node (node (node (lf 42334217805837) (lf 8855220868584682405918) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389140541) (lf 112163071557696) (lf 8389140541) (lf 8389140541)) (node (lf 1908967) (lf 1071986461069115404) (lf 1908967) (lf 1908967)) (lf 3309923)) (node (node (lf 10478164980977407000588) (lf 7527082322370501181480) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1646665) (lf 16107044948) (lf 1646665) (lf 1646665)) (node (lf 13503584176538450182190) (lf 1153051260133146692) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 918823944785068062)) (node (node (lf 57727112224777) (lf 11543412780) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856315822102) (lf 1062934734277804054) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 2072827) (lf 13690830883)) (node (node (lf 12282388627) (lf 864790090139303988) (lf 12282388627) (lf 12282388627)) (node (lf 6376054815) (lf 140753058881640) (lf 6376054815) (lf 6376054815)) (lf 3375389) (lf 7379517370382741323804))) (node (node (node (lf 1946329107) (lf 8264961087021922041886) (lf 1946329107) (lf 1946329107)) (node (lf 4362592311) (lf 9298167925027583557696) (lf 4362592311) (lf 4362592311)) (node (lf 132506789404873) (lf 7969741118750436147220) (lf 132506789404873) (lf 132506789404873)) (lf 3252619)) (node (node (lf 1843393) (lf 8855355982071061905448) (lf 1843393) (lf 1843393)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 1153056760375722092) (lf 62129722695761) (lf 62129722695761)) (lf 92369916166184)) (node (node (lf 24741897609229) (lf 7527082325669036064814) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510288969) (lf 1130511269750145062) (lf 6510288969) (lf 6510288969)) (lf 9335178535360133824700) (lf 17046683715)) (node (node (lf 1098981675319459988) (lf 12080283700) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1585320401323098192) (lf 91262015340552) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211559) (lf 900805693018800156))))) (node (node (node (node (node (lf 548871) (lf 8855355975473992138780) (lf 548871) (lf 548871)) (node (lf 65424633159703) (lf 117659824472116) (lf 65424633159703) (lf 65424633159703)) (node (lf 827459) (lf 17179967496) (lf 827459) (lf 827459)) (lf 3391789)) (node (node (lf 5704687637) (lf 864777995511398430) (lf 5704687637) (lf 5704687637)) (node (lf 4228309023) (lf 138551351017536) (lf 4228309023) (lf 4228309023)) (node (lf 1080992018976014504) (lf 1071938082557263892) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3375485)) (node (node (lf 352291) (lf 11274977320) (lf 352291) (lf 352291)) (node (lf 1925323) (lf 16844439560) (lf 1925323) (lf 1925323)) (lf 16175194349) (lf 1134999476013858856)) (node (node (lf 11068532865973856010252) (lf 819750795330633774) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15034163400) (lf 1062940781927301158) (lf 15034163400) (lf 15034163400)) (lf 141304358887615) (lf 7084261378811794538524))) (node (node (node (lf 1409392645) (lf 9371954881531346681884) (lf 1409392645) (lf 1409392645)) (node (lf 516157) (lf 109963377180726) (lf 516157) (lf 516157)) (node (lf 7315726437) (lf 1044942872669356040) (lf 7315726437) (lf 7315726437)) (lf 3293509)) (node (node (lf 47832447049751) (lf 10603888670) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581247) (lf 138551887888456) (lf 1581247) (lf 1581247)) (node (lf 68726792233005) (lf 972867685371740196) (lf 68726792233005) (lf 68726792233005)) (lf 774708756574732316)) (node (node (lf 8412490009117514285188) (lf 95669054717996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 120960038027460) (lf 129752774836232) (lf 120960038027460) (lf 120960038027460)) (lf 139104664576181) (lf 12080930868)) (node (node (lf 16040452263) (lf 918829987132964910) (lf 16040452263) (lf 16040452263)) (node (lf 1826971) (lf 140750642249755) (lf 1826971) (lf 1826971)) (lf 9482770506746634698944) (lf 6420241642551826022428))) (node (node (node (lf 11208417415) (lf 8855211861385427648542) (lf 11208417415) (lf 11208417415)) (node (lf 1564827) (lf 131953610063926) (lf 1564827) (lf 1564827)) (node (lf 16443547845) (lf 1071938082556772364) (lf 16443547845) (lf 16443547845)) (lf 3490139)) (node (node (lf 172041) (lf 9372080983420424912926) (lf 172041) (lf 172041)) (node (lf 1026932878649892996) (lf 9298239989218691383372) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9298240007368016167116) (lf 1153051258119880742) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 10469531676)) (node (node (lf 8486322021408760414342) (lf 864785692092792876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134419) (lf 1062934734143586324) (lf 14430134419) (lf 14430134419)) (lf 140204310192311) (lf 1080969474624847936)) (node (node (lf 1581225) (lf 9298167915131978907694) (lf 1581225) (lf 1581225)) (node (lf 6241755165) (lf 1130534362850115672) (lf 6241755165) (lf 6241755165)) (lf 3227913) (lf 9297942725255005323292))) (node (node (node (lf 9961448981879698046982) (lf 7379508364282998194206) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8389107757) (lf 1080969471202066496) (lf 8389107757) (lf 8389107757)) (node (lf 2023655) (lf 1062930883167813646) (lf 2023655) (lf 2023655)) (lf 3309929)) (node (node (lf 1302559) (lf 8264961092519480180776) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 8855446079352376918102) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194287) (lf 1108015258624950352) (lf 16175194287) (lf 16175194287)) (lf 1008893184392585246)) (node (node (lf 127554691580068) (lf 9298122878036193493036) (lf 127554691580068) (lf 127554691580068)) (node (lf 135804250415255) (lf 140754333909014) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050675347516) (lf 1335380)) (node (node (lf 3557072917) (lf 9298023803242437673012) (lf 3557072917) (lf 3557072917)) (node (lf 1827031) (lf 1108015258624950299) (lf 1827031) (lf 1827031)) (lf 3522845) (lf 100066027552796)))) (node (node (node (node (lf 1138821) (lf 963856087936303132) (lf 1138821) (lf 1138821)) (node (lf 1107989974220161174) (lf 131953475846196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892581) (lf 1071938082556772360) (lf 1892581) (lf 1892581)) (lf 3457327)) (node (node (lf 99516339626117) (lf 105563719991326) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523341855) (lf 112163608428616) (lf 8523341855) (lf 8523341855)) (node (lf 15906726091) (lf 8781713109969049321492) (lf 15906726091) (lf 15906726091)) (lf 3473789)) (node (node (lf 1400995) (lf 9298122875837170237480) (lf 1400995) (lf 1400995)) (node (lf 44535388921869) (lf 90170355646472) (lf 44535388921869) (lf 44535388921869)) (lf 17248952557) (lf 918828892922937388)) (node (node (lf 12684992677) (lf 9297978763947629002798) (lf 12684992677) (lf 12684992677)) (node (lf 778323) (lf 1130538757541249062) (lf 778323) (lf 778323)) (lf 9408965512754617893054) (lf 8264852999531353325596))) (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (node (lf 516147) (lf 112162400469046) (lf 516147) (lf 516147)) (node (lf 7315693637) (lf 17180524552) (lf 7315693637) (lf 7315693637)) (lf 3178833)) (node (node (lf 100615985488007) (lf 8855401012569777553438) (lf 100615985488007) (lf 100615985488007)) (node (lf 2105537) (lf 13690896460) (lf 2105537) (lf 2105537)) (node (lf 139104127639757) (lf 1153040262869221412) (lf 139104127639757) (lf 139104127639757)) (lf 864780749122306076)) (node (node (lf 30239724216359) (lf 810742496564248620) (lf 30239724216359) (lf 30239724216359)) (node (lf 1958091) (lf 138005219033096) (lf 1958091) (lf 1958091)) (lf 138554908754100) (lf 1080963973643788342)) (node (node (lf 12953444525) (lf 9371864819434403758126) (lf 12953444525) (lf 12953444525)) (node (lf 2056395) (lf 118755510911056) (lf 2056395) (lf 2056395)) (lf 3195139) (lf 7527046286976412385308))) (node (node (node (lf 9740205152082650513412) (lf 6641611579735509680158) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2056371) (lf 139650191573046) (lf 2056371) (lf 2056371)) (node (lf 7449944167) (lf 140748628738060) (lf 7449944167) (lf 7449944167)) (lf 3408225)) (node (node (lf 237595) (lf 8855211866882985787432) (lf 237595) (lf 237595)) (node (lf 1892553) (lf 1008923970718318676) (lf 1892553) (lf 1892553)) (node (lf 9298226494919463764140) (lf 140750642348100) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 756694358199435294)) (node (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135043605) (lf 1130538756333289492) (lf 64327135043605) (lf 64327135043605)) (lf 1144050111280234678) (lf 1135012667535679552)) (node (node (lf 1466419) (lf 9372080992216517935150) (lf 1466419) (lf 1466419)) (node (lf 16980353229) (lf 140751985139800) (lf 16980353229) (lf 16980353229)) (lf 3195149) (lf 7527082315773431414812))) (node (node (node (lf 1215997190170861574) (lf 8855247890182446678046) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12685058221) (lf 8265105220901695832128) (lf 12685058221) (lf 12685058221)) (node (lf 62129453998121) (lf 140751984590862) (lf 62129453998121) (lf 62129453998121)) (lf 3342703)) (node (node (lf 999903581552459926) (lf 8265006128515753967656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874249) (lf 9298239994716249522262) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 9076861052532334362712) (lf 16040911023) (lf 16040911023)) (lf 774711505823563816)) (node (node (lf 11745468587) (lf 9298167914032467279916) (lf 11745468587) (lf 11745468587)) (node (lf 1777753) (lf 1044925283906158628) (lf 1777753) (lf 1777753)) (lf 141304224719085) (lf 14362632278)) (node (node (lf 134702322573461) (lf 918833285667848244) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826975) (lf 140754334613612) (lf 1826975) (lf 1826975)) (lf 3473695) (lf 864776895999770652)))) (node (node (node (node (lf 1204359) (lf 1144000075715477532) (lf 1204359) (lf 1204359)) (node (lf 4362526773) (lf 9372080995515052818484) (lf 4362526773) (lf 4362526773)) (node (lf 1925351) (lf 1044925280483049480) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 98966046916740) (lf 109961766567966) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819292319) (lf 1135017065582329928) (lf 12819292319) (lf 12819292319)) (node (lf 1941613) (lf 1153040261929697302) (lf 1941613) (lf 1941613)) (lf 3383707)) (node (node (lf 55528357437477) (lf 9371954888128416448552) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 107756703145992) (lf 44535388872717) (lf 44535388872717)) (lf 16443662547) (lf 1144008874291871788)) (node (node (lf 1062952877763674276) (lf 7896071250339426730030) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1827037) (lf 138001863278660) (lf 1827037) (lf 1827037)) (lf 141304358904033) (lf 9371657643955939688476))) (node (node (node (lf 13221798021) (lf 8264898036627138740254) (lf 13221798021) (lf 13221798021)) (node (lf 417835) (lf 1135007169977679926) (lf 417835) (lf 417835)) (node (lf 6778560549) (lf 1062977062656868360) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 963857191810515078) (lf 8855446048566051340318) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1613893) (lf 117661435084876) (lf 1613893) (lf 1613893)) (node (lf 132507057823949) (lf 1153051257985663012) (lf 132507057823949) (lf 132507057823949)) (lf 89620667334684)) (node (node (lf 100617059377319) (lf 9297969755648862617644) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843418185) (lf 16844980236) (lf 62127843418185) (lf 62127843418185)) (lf 69826975260759) (lf 1144014371850010678)) (node (node (lf 1581231) (lf 1144009971320127534) (lf 1581231) (lf 1581231)) (node (lf 6510321749) (lf 138004547862608) (lf 6510321749) (lf 6510321749)) (lf 3416479) (lf 6641611578635998052380))) (node (node (node (lf 24740957888517) (lf 783713202218582046) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362575925) (lf 918839882737614912) (lf 4362575925) (lf 4362575925)) (node (lf 7986798631) (lf 17180524556) (lf 7986798631) (lf 7986798631)) (lf 3514795)) (node (node (lf 1269907) (lf 8264925063722461151272) (lf 1269907) (lf 1269907)) (node (lf 1892567) (lf 1144031961552699476) (lf 1892567) (lf 1892567)) (node (lf 62129856897071) (lf 1153049061109858372) (lf 62129856897071) (lf 62129856897071)) (lf 819741998096760862)) (node (node (lf 57727112241161) (lf 8265060173910305767468) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 137998776270870) (lf 1761367) (lf 1761367)) (lf 1024123) (lf 112155823800387)) (node (node (lf 12282405043) (lf 9297978767246163886132) (lf 12282405043) (lf 12282405043)) (node (lf 8523620447) (lf 1130533264412213352) (lf 8523620447) (lf 8523620447)) (lf 3244303) (lf 98966515908636))) (node (node (node (lf 14161207443) (lf 7084369466302363254814) (lf 14161207443) (lf 14161207443)) (node (lf 16980091053) (lf 9371909865326282195008) (lf 16980091053) (lf 16980091053)) (node (lf 13282128667113555558440) (lf 738671708118220820) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3482023)) (node (node (lf 1581213) (lf 7527172394363048755240) (lf 1581213) (lf 1581213)) (node (lf 15638143177) (lf 131956428636256) (lf 15638143177) (lf 15638143177)) (node (lf 62129856946281) (lf 9076861061328427384936) (lf 62129856946281) (lf 62129856946281)) (lf 864783498371137576)) (node (node (lf 15772016811) (lf 139649520484396) (lf 15772016811) (lf 15772016811)) (node (lf 53332287332425) (lf 1130537657895387172) (lf 53332287332425) (lf 53332287332425)) (lf 9445872513900345131196) (lf 1144037459110920227)) (node (node (lf 1098981675319574676) (lf 9298077846437966217268) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1585320401457348696) (lf 140754334679156) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227941) (lf 105563585773596)))) (node (node (node (node (lf 729663413244969092) (lf 9298122869240100470812) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 450601) (lf 105565330604086) (lf 450601) (lf 450601)) (node (lf 1925283) (lf 1062940778772611080) (lf 1925283) (lf 1925283)) (lf 3522881)) (node (node (lf 2080563219) (lf 112160789856286) (lf 2080563219) (lf 2080563219)) (node (lf 17114325151) (lf 9371954905720602493000) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930637) (lf 8707610890496253411364) (lf 68727060930637) (lf 68727060930637)) (lf 3539327)) (node (node (lf 125905692598437) (lf 139649252048936) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344827939109294114947084) (lf 118757658394632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007157) (lf 1144009973803499566)) (node (node (lf 61026049777679) (lf 9371810776238875213870) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810587) (lf 1062957274601717828) (lf 1810587) (lf 1810587)) (lf 141304224686273) (lf 756690504942682140))) (node (node (node (lf 2617319431) (lf 6641602572536254922782) (lf 2617319431) (lf 2617319431)) (node (lf 1548459) (lf 117659958689846) (lf 1548459) (lf 1548459)) (node (lf 15638241445) (lf 140753461166088) (lf 15638241445) (lf 15638241445)) (lf 3539287)) (node (node (lf 1543675913) (lf 131951999451166) (lf 1543675913) (lf 1543675913)) (node (lf 112713432342661) (lf 123158993305676) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104127590605) (lf 1153040263003439142) (lf 139104127590605) (lf 139104127590605)) (lf 1008892084880957468)) (node (node (lf 127005875298439) (lf 8264961094718503436332) (lf 127005875298439) (lf 127005875298439)) (node (lf 1513271052884082760) (lf 1130493676355878932) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 140204310421687) (lf 963875879145439267)) (node (node (lf 1417385) (lf 9298122879135705120814) (lf 1417385) (lf 1417385)) (node (lf 6241820749) (lf 1130531064315183192) (lf 6241820749) (lf 6241820749)) (lf 3547567) (lf 783712102706954268))) (node (node (node (lf 9887797112474035109892) (lf 95668115193886) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4094074925) (lf 9298077853035035983936) (lf 4094074925) (lf 4094074925)) (node (lf 15638257831) (lf 1108015258624950284) (lf 15638257831) (lf 15638257831)) (lf 3342691)) (node (node (lf 10478164998020038606868) (lf 810740297540993064) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933703852101) (lf 1144046255204073556) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735787) (lf 1044953867785797712) (lf 140203907735787) (lf 140203907735787)) (lf 86867056287774)) (node (node (lf 7046766601) (lf 1135001672419541036) (lf 7046766601) (lf 7046766601)) (node (lf 14564384979) (lf 1130533258909286422) (lf 14564384979) (lf 14564384979)) (lf 2089211) (lf 13690830915)) (node (node (lf 16308953267) (lf 7896071253637961613364) (lf 16308953267) (lf 16308953267)) (node (lf 8523603999) (lf 140754334580840) (lf 8523603999) (lf 8523603999)) (lf 3391773) (lf 7527091322972686172188))) (node (node (node (lf 29139004465171) (lf 100066161770526) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362592303) (lf 9371954901322555981888) (lf 4362592303) (lf 4362592303)) (node (lf 1080992019110461640) (lf 8707610881700160389140) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342711)) (node (node (lf 123158188507292) (lf 112161460944936) (lf 123158188507292) (lf 123158188507292)) (node (lf 7181279307) (lf 9372081019704308629600) (lf 7181279307) (lf 7181279307)) (lf 1657386792662171752) (lf 963862690173468712)) (node (node (lf 59926403915789) (lf 810743596075876398) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709622509769) (lf 137999850012710) (lf 123709622509769) (lf 123709622509769)) (lf 2089087) (lf 1144052852273938499)) (node (node (lf 1499191) (lf 1135006070466052148) (lf 1499191) (lf 1499191)) (node (lf 17248821469) (lf 107756703023112) (lf 17248821469) (lf 17248821469)) (lf 3227943) (lf 109961632350236))))) (node (node (node (node (node (lf 548883) (lf 112160655638556) (lf 548883) (lf 548883)) (node (lf 135801968320663) (lf 9298122882434240004148) (lf 135801968320663) (lf 135801968320663)) (node (lf 843843) (lf 17179983880) (lf 843843) (lf 843843)) (lf 3457325)) (node (node (lf 29139004465157) (lf 7896071241543333707806) (lf 29139004465157) (lf 29139004465157)) (node (lf 8523341879) (lf 139650862661696) (lf 8523341879) (lf 8523341879)) (node (lf 7449976939) (lf 8707836061681529323540) (lf 7449976939) (lf 7449976939)) (lf 3391869)) (node (node (lf 417827) (lf 1134999473396285480) (lf 417827) (lf 417827)) (node (lf 1663115) (lf 85222083428360) (lf 1663115) (lf 1663115)) (lf 16175194345) (lf 1144006675268616232)) (node (node (lf 11611234469) (lf 7896026214343152943150) (lf 11611234469) (lf 11611234469)) (node (lf 778333) (lf 1130533259983028262) (lf 778333) (lf 778333)) (lf 9445881521099734106334) (lf 7526983236581629083676))) (node (node (node (lf 2483134469) (lf 131951865233436) (lf 2483134469) (lf 2483134469)) (node (lf 499755) (lf 918834385179476022) (lf 499755) (lf 499755)) (node (lf 7852597349) (lf 140750642249736) (lf 7852597349) (lf 7852597349)) (lf 3342661)) (node (node (lf 84023517546408279781031942) (lf 1134993975838146590) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17248559295) (lf 139651399532616) (lf 17248559295) (lf 17248559295)) (node (lf 110016382146554406048989228) (lf 1044925280483409956) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 783715955829489692)) (node (node (lf 8412526037914533249156) (lf 9371729710346070769708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 129756131049668) (lf 138004547862536) (lf 129756131049668) (lf 129756131049668)) (lf 139104664461493) (lf 1135006070465912884)) (node (node (lf 16040583343) (lf 8265060175009817395246) (lf 16040583343) (lf 16040583343)) (node (lf 1728715) (lf 140750642700356) (lf 1728715) (lf 1728715)) (lf 1157564758318907584) (lf 6641602571436743295004))) (node (node (node (lf 1237127) (lf 94568603549726) (lf 1237127) (lf 1237127)) (node (lf 2056383) (lf 9298239977124063477814) (lf 2056383) (lf 2056383)) (node (lf 16443547813) (lf 90165322481676) (lf 16443547813) (lf 16443547813)) (lf 3539291)) (node (node (lf 729109) (lf 7527046293573482151976) (lf 729109) (lf 729109)) (node (lf 125357748953220) (lf 138552156323916) (lf 125357748953220) (lf 125357748953220)) (node (lf 9298240007368016167084) (lf 1153052357631524902) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1134992876326379548)) (node (node (lf 8486322024707295297670) (lf 7896071249239915102252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133055269986450) (lf 1130533258775068692) (lf 133055269986450) (lf 133055269986450)) (lf 135805189939383) (lf 12886237248)) (node (node (lf 1974441) (lf 9371954891426951331886) (lf 1974441) (lf 1974441)) (node (lf 8389369885) (lf 1130537661385048152) (lf 8389369885) (lf 8389369885)) (lf 3293449) (lf 9371729701549977747484))) (node (node (node (lf 1215988393071165446) (lf 7527082316872943042590) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8389107741) (lf 12885590080) (lf 8389107741) (lf 8389107741)) (node (lf 16577781927) (lf 90165322481678) (lf 16577781927) (lf 16577781927)) (lf 3342697)) (node (node (lf 10551960982613777399830) (lf 100066832859176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 123159664394326) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718443) (lf 140753326932048) (lf 17114718443) (lf 17114718443)) (lf 10603749406)) (node (node (lf 1400875) (lf 9371909854331165917228) (lf 1400875) (lf 1400875)) (node (lf 14430134423) (lf 747687708499165220) (lf 14430134423) (lf 14430134423)) (lf 14020088513050675216444) (lf 688195)) (node (node (lf 7852171301) (lf 9371810779537410097204) (lf 7852171301) (lf 7852171301)) (node (lf 17114587351) (lf 1108015261108060268) (lf 17114587351) (lf 17114587351)) (lf 3359007) (lf 9297978754052024352796)))) (node (node (node (node (lf 1204357) (lf 1080949679992766492) (lf 1204357) (lf 1204357)) (node (lf 1107986125593821334) (lf 9298239976024551850036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925349) (lf 82468740972552) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 810733704834072708) (lf 9298023791147809767454) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575607) (lf 9298077857433082495048) (lf 12953575607) (lf 12953575607)) (node (lf 15906726059) (lf 9076861015148939018260) (lf 15906726059) (lf 15906726059)) (lf 3506557)) (node (node (lf 1466531) (lf 8855446054063609479208) (lf 1466531) (lf 1466531)) (node (lf 59928551710789) (lf 137999715434504) (lf 59928551710789) (lf 59928551710789)) (lf 17248952553) (lf 1008900885470511148)) (node (node (lf 15906218149) (lf 9371765740242601426990) (lf 15906218149) (lf 15906218149)) (node (lf 778315) (lf 140748629696550) (lf 778315) (lf 778315)) (lf 141304359002353) (lf 8855148809891132719132))) (node (node (node (lf 4630814725) (lf 9372080982320913285148) (lf 4630814725) (lf 4630814725)) (node (lf 516139) (lf 1008906378532257846) (lf 516139) (lf 516139)) (node (lf 7315693605) (lf 1044953867785797640) (lf 7315693605) (lf 7315693605)) (lf 3244369)) (node (node (lf 118208171532423) (lf 117658348077086) (lf 118208171532423) (lf 118208171532423)) (node (lf 565315) (lf 1135019264605585484) (lf 565315) (lf 565315)) (node (lf 139104127639725) (lf 8707908128071660404772) (lf 139104127639725) (lf 139104127639725)) (lf 864776894858919964)) (node (node (lf 88859811084653856798556166) (lf 7896017206044386557996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1958111) (lf 17181138952) (lf 1958111) (lf 1958111)) (lf 134706416615604) (lf 12215148598)) (node (node (lf 1433773) (lf 963865983540953134) (lf 1433773) (lf 1433773)) (node (lf 1663131) (lf 138003205521488) (lf 1663131) (lf 1663131)) (lf 3219847) (lf 7895981168451274506268))) (node (node (node (lf 1006739467) (lf 6715398556030482104350) (lf 1006739467) (lf 1006739467)) (node (lf 1400987) (lf 9372080996614564446262) (lf 1400987) (lf 1400987)) (node (lf 7986815079) (lf 972885277557686284) (lf 7986815079) (lf 7986815079)) (lf 3440993)) (node (node (lf 253979) (lf 94569274638376) (lf 253979) (lf 253979)) (node (lf 1646727) (lf 1080981565829988436) (lf 1646727) (lf 1646727)) (node (lf 9298240007367613317292) (lf 8560262135479863541828) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 783715955963707422)) (node (node (lf 57727112241189) (lf 9371810775139363586092) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762974726248130400632900) (lf 1130493676490096662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1112522164304265398) (lf 1144019869408149568)) (node (node (lf 3691421747) (lf 7527091336166825705524) (lf 3691421747) (lf 3691421747)) (node (lf 14832738461) (lf 140751984877656) (lf 14832738461) (lf 14832738461)) (lf 3244301) (lf 810733700471226396))) (node (node (node (lf 1543675923) (lf 98966650126366) (lf 1543675923) (lf 1543675923)) (node (lf 12685058205) (lf 8855401031261475225664) (lf 12685058205) (lf 12685058205)) (node (lf 13282160193960349040712) (lf 1108015258624950286) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375473)) (node (node (lf 1302685) (lf 8855301938875533361192) (lf 1302685) (lf 1302685)) (node (lf 57730333745161) (lf 9372026971011221946454) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718383) (lf 1153051261475323992) (lf 17114718383) (lf 17114718383)) (lf 783718705078321192)) (node (node (lf 11611234443) (lf 9371954890327439704108) (lf 11611234443) (lf 11611234443)) (node (lf 53332287348821) (lf 1130531060825522212) (lf 53332287348821) (lf 53332287348821)) (lf 141304224719069) (lf 14362001475)) (node (node (lf 134702322458773) (lf 7896125296833490157620) (lf 134702322458773) (lf 134702322458773)) (node (lf 17114587295) (lf 1130537662861443182) (lf 17114587295) (lf 17114587295)) (lf 3490079) (lf 7896071240443822080028)))) (node (node (node (node (lf 1335431) (lf 8265105201110486532124) (lf 1335431) (lf 1335431)) (node (lf 450613) (lf 7527136373262611120182) (lf 450613) (lf 450613)) (node (lf 1990887) (lf 1062939679260966920) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 810733704834072708) (lf 918821191039942686) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17114325175) (lf 8855446071655795523656) (lf 17114325175) (lf 17114325175)) (node (lf 62129722712141) (lf 9076861016248450646038) (lf 62129722712141) (lf 62129722712141)) (lf 3408255)) (node (node (lf 88255274378863047984037892) (lf 131952670539816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162573) (lf 138001863180296) (lf 59928820162573) (lf 59928820162573)) (lf 16577880275) (lf 864786796906020910)) (node (node (lf 1433647) (lf 8265006131814288850990) (lf 1433647) (lf 1433647)) (node (lf 1810643) (lf 972885277557686299) (lf 1810643) (lf 1810643)) (lf 141304358904001) (lf 6420223628153316507676))) (node (node (node (lf 1105927) (lf 92369580261406) (lf 1105927) (lf 1105927)) (node (lf 94905178124558540946620442) (lf 1144014369366638646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15906709733) (lf 140753058463752) (lf 15906709733) (lf 15906709733)) (lf 3408215)) (node (node (lf 963870386419851410) (lf 123155906297886) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 46734412161093) (lf 9298122895628379537484) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104396091597) (lf 1153052357497307172) (lf 139104396091597) (lf 139104396091597)) (lf 85767544659996)) (node (node (lf 127005875314855) (lf 9371756731943835041836) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192781) (lf 129752774836236) (lf 62128917192781) (lf 62128917192781)) (lf 69826975031351) (lf 900825489529700416)) (node (node (lf 16174817455) (lf 8265105211006091182126) (lf 16174817455) (lf 16174817455)) (node (lf 6510321741) (lf 138004682096720) (lf 6510321741) (lf 6510321741)) (lf 3449251) (lf 6715398554930970476572))) (node (node (node (lf 42333143932933) (lf 7895990176750040891422) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362575917) (lf 7896125303430559924288) (lf 4362575917) (lf 4362575917)) (node (lf 16040927463) (lf 1062968266563715084) (lf 16040927463) (lf 16040927463)) (lf 3539297)) (node (node (lf 1269899) (lf 95668786282536) (lf 1269899) (lf 1269899)) (node (lf 1761415) (lf 15033172052) (lf 1761415) (lf 1761415)) (node (lf 69826572574767) (lf 9003074065242245660740) (lf 69826572574767) (lf 69826572574767)) (lf 864780749256523806)) (node (node (lf 2751766537) (lf 112161729380396) (lf 2751766537) (lf 2751766537)) (node (lf 12617996333166656897046) (lf 1130522263792844822) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1040507) (lf 1008918477656555596)) (node (node (lf 12148170899) (lf 9371765743541136310324) (lf 12148170899) (lf 12148170899)) (node (lf 6510338079) (lf 1130537662458789992) (lf 6510338079) (lf 6510338079)) (lf 3326231) (lf 9297969746852769595420))) (node (node (node (lf 7748434236364146507923) (lf 7527091324072197799966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091037) (lf 8855446067257749012544) (lf 16980091037) (lf 16980091037)) (node (lf 13282160193960348811304) (lf 8781388850795878055956) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3178869)) (node (node (lf 1843357) (lf 109962437656616) (lf 1843357) (lf 1843357)) (node (lf 128107668906181) (lf 9298240000213807661152) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856946257) (lf 9076870070726705397868) (lf 62129856946257) (lf 62129856946257)) (lf 900812295390167080)) (node (node (lf 8633859947400709554314) (lf 9372080991117006307372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510288981) (lf 140748495478820) (lf 6510288981) (lf 6510288981)) (lf 9445872513900345000124) (lf 16912769148)) (node (node (lf 1098977826827436180) (lf 963869282075836468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1585320401457348688) (lf 140754334695542) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309861) (lf 9298023790048298139676)))) (node (node (node (node (lf 872488965) (lf 9371909845535072895004) (lf 872488965) (lf 872488965)) (node (lf 532533) (lf 9298023804341949300790) (lf 532533) (lf 532533)) (node (lf 1990819) (lf 140748628738056) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 3691241495) (lf 9298077834343338311710) (lf 3691241495) (lf 3691241495)) (node (lf 9371810785588483047582) (lf 131954818023496) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 68727060930605) (lf 1153012775078117412) (lf 68727060930605) (lf 68727060930605)) (lf 92369916026920)) (node (node (lf 125906229469349) (lf 6715398563727063498796) (lf 125906229469349) (lf 125906229469349)) (node (lf 130305886871749) (lf 138003205521416) (lf 130305886871749) (lf 130305886871749)) (lf 68727329300565) (lf 819754099167117364)) (node (node (lf 11142112669538808283150) (lf 8265042160611307880494) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1827027) (lf 1130533261996294212) (lf 1827027) (lf 1827027)) (lf 141304224555201) (lf 8264898035527627112476))) (node (node (node (lf 1543626759) (lf 7527046288075924013086) (lf 1543626759) (lf 1543626759)) (node (lf 2056381) (lf 123157516910646) (lf 2056381) (lf 2056381)) (node (lf 16443613413) (lf 81365202747404) (lf 16443613413) (lf 16443613413)) (lf 3359067)) (node (node (lf 188437) (lf 9298239963929923944478) (lf 188437) (lf 188437)) (node (lf 125907571875973) (lf 9298167931624653324364) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104127590573) (lf 8707908129171172032550) (lf 139104127590573) (lf 139104127590573)) (lf 1080953531236483100)) (node (node (lf 6715398561535624495238) (lf 100067101294636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 1130494775867523092) (lf 1728595) (lf 1728595)) (lf 135805995245751) (lf 963875884313002048)) (node (node (lf 16174653609) (lf 9371909855430677545006) (lf 16174653609) (lf 16174653609)) (node (lf 8389369941) (lf 1062968269717995608) (lf 8389369941) (lf 8389369941)) (lf 3383707) (lf 7895990175650529263644))) (node (node (node (lf 9887797121270128132100) (lf 9297942726354516951070) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4094074909) (lf 9371864829330008408128) (lf 4094074909) (lf 4094074909)) (node (lf 16577847527) (lf 140753326931980) (lf 16577847527) (lf 16577847527)) (lf 3178857)) (node (node (lf 10478164998020038606860) (lf 98967321215016) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729796874309) (lf 16912449620) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194347) (lf 1062968266563715152) (lf 16175194347) (lf 16175194347)) (lf 963859941058854942)) (node (node (lf 11342766245) (lf 1144008871808499756) (lf 11342766245) (lf 11342766245)) (node (lf 14967054551) (lf 1130534358420930582) (lf 14967054551) (lf 14967054551)) (lf 2056435) (lf 1144026466477916236)) (node (node (lf 1482805) (lf 8265006135112823734324) (lf 1482805) (lf 1482805)) (node (lf 15101321431) (lf 1071986464089030764) (lf 15101321431) (lf 15101321431)) (lf 3440925) (lf 819740899725983772))) (node (node (node (lf 46731190509587) (lf 9297978755151535980574) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362592287) (lf 131954281152576) (lf 4362592287) (lf 4362592287)) (node (lf 1080992019110461608) (lf 8781397857995132813332) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3449251)) (node (node (lf 1335331) (lf 9298077839840896450600) (lf 1335331) (lf 1335331)) (node (lf 1679563) (lf 138554572243056) (lf 1679563) (lf 1679563)) (lf 1657386792662171728) (lf 1008898686447255592)) (node (node (lf 11068532865973856059428) (lf 7896017207143898185774) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 123159866687688) (lf 1130522264866586662) (lf 123159866687688) (lf 123159866687688)) (lf 14093884496544902398014) (lf 6346391615862070296604)) (node (node (lf 3691307031) (lf 1144013269855010868) (lf 3691307031) (lf 3691307031)) (node (lf 17248821465) (lf 5368807432) (lf 17248821465) (lf 17248821465)) (lf 3309863) (lf 918820091528314908))))))
set_option maxRecDepth 524288 in
private def p21290 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x262d880088b5716ac00445b38b66002208bc42f022d35962ae8d8e9aa7156c6a9402b82b200aa6acc55d1ab101de06a80768a37157c28d4177821a05da2c3c55d0b0d16262ae85888b1715742c541438216050a0a0c10b0281038e06880e28253042409441278212049a092c109024904fe085813e8927158424945778ab615da2bac55b0ae915ce2ad857281db034c076457b8ab615ea683c2671a0d051602281449a9b0fac6a6466d88ca19b2698c2971ac9346e2ae8d669a1f01246984cab879a346a098c4510206081c0984ca983be03640494ca787320cc2652c4f508dd32862278207040932461498d0e8c03184c3004c1380e235a400e83cf06060ca2343c2ff0651183e0a98585040f1a1c23a41458216081c0a245c7994e304c0ae8c13194e171c1738ca105de329416d860f00660b1c2068da7192232661b18dbe8c1f183c6094c67869e311e32686318d1218c22e3c5c7194a032460946678a2a0ec403a83468bff01cc1d845c7982636942e342bb855e0aea2e3cc130bfe171c6238c128b8f304c2e385ff8072319a2e3cca70b92171c30986490cce17fc6de8047195232ac22785851b2e32646e0c46905b132a665384650cda365c22684511952370464c4dc5820604c26e1c27104a537060d28147808a042c10381469b7f011c16c4d4d89de35326c8c0471b2119b6023836905b1136e0818453033a121c098866d09b535461ea8d5098eb0bfc1d845d18d021742336c6010c2619b2307c0c518e908de34a860f046d36f66488da78182304a653cca71b4e304a6cfc45b1b3d36ee20a847e9b7309b40fc4db787c210022ebc6130bad36d613881f0994f329c6094d29821634a26d9c45908fd36c617f83308b0b040c2c24d9188b60bd46c84da985e60b1a6cfc43b1b5119e617984808cb31a0c32c840a8cef14e433b86810cf10bde21d82f6994f367c6534daf820600f42c2c4550b0936a6179847c9b3f36a46cf4dad8bba17a25a5c17504a518865a586209b57008c1a44da988b60bd416c8da586c6369217bc03305ee0b1a6a3c1a51a8d36666cc86009b4f011c6d2c0c11921368e20d84f0988f311c0264da1884a11d21a4c2af08620d2415d4d9f819232926cec513088a10826cdc38505960e02102c20503f53666309866708e1365e16d82f108ea10a46504c478042007c62342118c92171a107c20f04820842015c101005507ee08181fa9b2b040c100815302621a1c23b4d9380ca17f62fe85d58cf617526c8c36305b108ee00580b483f71144021813083ef07ec11d81f69a5301246944d8f87d6138c2c34d33853634ca05dc0bb13ca099449440bb84b6095412b8934816f02ec00a80b68a6309fc1eb85988a5b088c4f144cf8a62104429644cb899e103c2654d8d8306362e34686078cea181a6c4c1690345361e14982089b0b01c405a4d83881a103c2784d81888219ca08bc101004e05f408b455180e202522a6c54d082e15420a3c467028d184611b861f0c2135fe22482c89afb04340b7801c8b0b080409841a7834e16142784d7b83aa094a6bcc033012135de2fc85c096971a0c2e146878bf2197a0f2c1e5169519fe1a7868b0c6719fc31945178842157c28b83b08b6b1a1c2da864d07e90ae615782b89aeb0e741d783249ae708044704d718202045a2b2c5550ac914562af85149adf0abc21482df057135b62e785f48a2b14541d8402b83ca10ac01581189ad710a417184749ad301c40484d6787de0a742c545998b320fd26b2c55d07ce15142c44d63819e0a1404f80e69a8309f46a04d6184ca12942b44d5f87ee166615186530caa186a2bcc55d05220f8c2cc858908be09ac1e585791abb122c04c4d5b87c6356a338c3c3093a19c26adc55d0b323566148858a9aaf0d646aac5b70bd50d2e06683f5069603726a9c3cd0af102662ad85770af2144c21f84208127024c00780988b5f00cc16145ad801216bc2d64d5187ee16046a7ccfd0c95176633f85d89a9b0a6c2c64d4b88760b026a4c42b022d351e085845d02c2050a6a2c1dd04a5350e0ea820a9a83096c1514d3f8066025269ec071017116362ae858c9a77112401a82c48be71a0c2f940d783de0252028c0d700a134e61e48d3785fe0c922f3cd370bcd16fe2f385bf0c960fda0a2c467028934de34a864a9a6b18e41fb4d338aba0fac277858a9a63042c23481468b9f19ec2e74d2f8b262b1a335c67b0cd534b62ad85789a571a0c3104d2988d20512693c64b0c6b1a5431a463b8bba1932302c6890c0918e6681864c8c4b195431d45b78b6e18e22fbc6250c9217da692c4751a47188434186608ce7122c26344858ce613fa241c483081a1212349c5bb0d1d19ce34986950cdd16e62dc86729a23098c6884d2199fa1a1268fc213049206a268ec10d021e094a68dc55b04ea130c2bd4d078aaa341a68cc6170bbb1a242ee4d1786820d6268ac1210329344e24f81829a230f1c24f85689a1f0754686c16d04da094a685c0cd078e0372684cd030c2d341e1e385668c3b111416345f98d0217e22dec5bd0c39341634c860d8cea1832305c6950c1519c627f85690ce2340e34486869a031a542f34cff8d3617be32a85ee99fb1a5434945e385461a4c34a86148b7716ec2f143fb819a0eec12c80dc87f3033c1eb827f01cd0e1e1fd838707f1093e249824f0761) (ReplayFast.packedGroup 6 0x224266ac2e105be30da613cccd184e0bb466a4dc384ee15da6dfc34106e20d4a659c3d119650e4660b8caf02aa3272094c44702510c2e1c8830b06a136a623381409b4705a4250805b030533ee0b4812d034132a6654868a99f3135c67bc28d07ba1602547c4a1151d33d62218124890b01e42424ced882e368a672c3c30ad115be0b4856e86bf0d7c1c14cd9846e180c0bf4cd787d635620cfc12d033d18260b486850d1a182c30385b9034205fc0a784fc81c318242dd80e0998705a40c14cb384ee34b2323c3c30c8d32a63198352992f0c1c0284c8f850215fa1acc2610a42159a195c32b06b119961e5827507c6164414b8d2d0b12162c257866498df135c2c04c5d83aa07d261cc3a106512fae22082c697d314cc04d820e97cb34242b4467988c60502332c45f0131189667e85808c3b046c0f945f785aa1082242c51d03e910ee26b843a88ef1a3c30983f2887712142c0438f9b1605fa1a6c08101b90c761c7831c869314dc2bf432b8c4a1a6a17bc09b0a66083215dc43b0cf1084621c843b19ad073e01784330bee0d220cdc52f0a5207546e1419988ee094a080c34d057500de6ed803681af11446b540378202035c61c8c6f007200dc66c8023009a170c2e680d918ba013c02e831519c9040606b8c3918de00e401b8cd9004601342e185f31bce04040188cb3086a36fc08c41019872379c0608d69192d035e01b8cd91bc230e201bcde7006e330c61c8c6f00722f945f480d71bb637a467682f719ea084465980210cca10ac01084510072170c2e085f30bf2040408c832b1b8a073c12e8199033615be11b8603030508466f380330add035e5f58cf51bce00cc06b861d19f2109c01b8cc318720554637804f003e00e416382c308920c2465982110b8619966f2804c842330e400f85cd0be60174654811881af00dc6618c3917d633d42288c6f02aa0b6c01d85c10bf200e46e282110cca00dc6618451187205546f3803303fe325c23a80710856109c65980d719f12fae6f3843b006636a2093c031088e07bc093456f889237e4196c2f1058d00de01b832c88ef12440bb4037806e0694231814908ee050a196c037065a33d46a38477808a377464b432d98de30e41968de5187200e423b8cb30042013223bc037034a118c61c815f028601146f1432d806e0694231832d1966057c23b432d806e371c01b81a51872118c21580210b8617cc08c81df086633e40158c8f1a1e2fac5f3832f065a1a0427882970b12377c267856f07620d7c28a8073068d1a0620d840f0a5d11de02481428077007c01c804c806f11dc01d8c971bde317467b8cfb19ea11346ed8c391bea00dc01e8cc319ca13e43408cd91bee37e66f48cec9bef0d8c1788dc09beb37bc61c8c5d003e376c026403b9bde30e462e801f1bb600ec02684779bde33dc67d8cf5089a376c108866519ca13e423b4df3889200d41634df1803e01326f7ccfb19ea379461c435f86be0d741d84de585da33926eac0330c3910ce0f384329a2710e423e4cfb99f630e467282e105d6336467682f71b223752097c453003e04ba67dccf719f605846618c3918ba007c6ed8d1318dd10ce219811899f7379467d4de9819230e26f2cde91966339416d8c3918ba007c6f28ddb009a170c6958ded05e633626f6c4350d0537a622d8de9087a070c23f4deb83aa08326f4c43d024a00c46f3cc8f018a30e26f2cc39007231ba470c1ff11c1344e229803d025f06740268d77025d33ee6898cfa9bc30b846724ddb9bb633d461c8de11bc7030464b4de1987236446efc0c919d937760608c389bb7057461c4dd985e60b122e5c469028516ae2d585cb00bd375e317833c9bab325c05f8c8e9ba718cc3214dc99b9219826e8c1d5052608326e7c43d0249373622481249b970f946d84dc98be604626e3c50919f50cae2288155025d0c9e193839906551a0634084309b7f077c0494dbd81ca03f26d9c3f50b6219321cfc1d503e105d6233814280db05d4210406b873e0e9c198400380da000c0354da787da03b26d2c37315d5365e1f880fc88af115c21b850308fd365621b847e9b1f0fc41c04d7f862635ba6b3c4391b65358617f83229ab70a5c1294ca18bba0fea237c42509f611ba334c429194110c60148668857710c415d45d587da0a54076400980d217540044d498c5e188a23cc479080611da68fc4410d0d344e28784829a230fbc076469586060142344c2931a3d1a0e18a82b88d03348c33dc42908e519d623082d88ce310dc23e4669862a35ba2fec0690bfa04ba32ec1a508c6050a1a5c3bb0695136e02084da8cb711446ca46558aaa19c2307c4510c1d194e01a8d7e849f1584127464984ca344a0d3c509034d04060808d488c8f15546b045798af2356a06ec0cd01b903a606780e88ad715542b541198202046206fc0cd01bd038606680e081b7033406d40e7819e039a099c103026504be081812e8aff155c2bf461f8aaa34422b3c5550acd15a62aa85688b03155c2c045f18c3e17c22f2c61f0bc9190632a86408c27195432945c98c2617222d9c6490b6518ae33a862a8b631a242d846298d1218a2244c695091118fe34a863e8c5f19ec31745cd8d0617322d5c6810b55122633484888817197420546458cb6102a1c9c6470725190e32183928c7f18fc1c946418c8a0e4a2d8c6410725)) (q (ReplayFast.packedGroup 6 0x181c0c04b4587b62d1272cc4e71cb139861e08e609cc70f0412c8e6181060372725c1111c9538b67168a789cbf020c6df4e5d88c613c272dc3eb0b1616242738dba9cb313ac6f04e1f8a66026c70f4e5784ce342a72ac3411689394e27781a89c3b0a341ee8e1d19ed39460ea82089bb3099c6ec45fd84ce0f1c2fe4e4f99fa0d2271ace35183d393604881f09c9701e40f84e4988b2152a052c3db051a0d240528e1c9c8f1a3c2dd8bba9c8b307c0ab8c9e9c8732540608c329c830f646374d0d8532343268bc3711a2d38fe058820c9c7b0de456b4e2f87ca0a5c2a28e2e9c770f746b14e3987860c5c2b44e37879e1a1a71acc19029e30da6eccd0b1a0e01e46ec48e58446086c4724e3384b6159a718c5450b1938be271858c9c5b088c4884e2b89a236c2714c26d1aee07c2713c5331a9938962718e109c470fac6d84e21896e354a70fc57f1c3b33fc07342f78afe0bdc0734e1b87da13962728db083af043c0eb472b84321caa61cc3951871051627781449c3315840b882529c2f13446e54e15893e05a40bf4e139472342a708c3eb0b1538361e382671c1a0372707c08d01c538363498d069c17181c2f04e098a5207ca703c045028538161b88ad69c0714a40fa4e018116023400e4dff843628fa51ccd19054521ee124823d03e5146e51c80a110f507660ec851a9bf307cc0fa8031024937d62dc86188e1f1c3c2104803893e25520b6c3c3078e200a0a2c29b1b8205b45ce81ab028a06a20ebc1d7003937b61e780e29bb314740fc4dbb8a8636ea6eac301060605da6e6c4650a9d01b668e806d04a5370e0ec825288231044206854e8cd735dc0fc45f58cd617d26e0c3ef053a16326ddc53d084136ae14a825299cb12746724d8789a206826bbc249032935d61f283309aa30f3c6ea4b3b8aae3542239c3e11675114e020845287171144239430b87160c2a097c041025d31be1458c6e97030bfc5c043ab889a0eaa6abc4271bd10d3612f834c81af054c06b461d84da18722acc0271bd912262ac84889a8f098c25a457f87ba15fa1a4c287069134d61f08db09a3f0f845ad468384ce1a0a688c3c90d0d0d661df83588577116c15d410185ca36aa016c02d02010cb6019832c973b0fb45ce4457888a115a67ac0351b9932961e88dc297cf01246e04bdf851a340467e83dd0afe039c299809b06d52f4e1db833707ed12d61e284b497871a445dfc5bd1a8115fe146857e890b099c1e385dd1a0603742428d0697770efc041826701b92ece09a8d8686930f641a44b9d853203b25c2c3d507e92e0668f832496e70fac14e858d0cda0c825b8c5a91a652db604f83f896cf0f4c1dd83f48bab02c42ea4b5b879210025a2cd5701cd2cee198839908012cde1ed80a101cd2c9617f83cd09860ca258ec3f51623353c2bf4b0d850210ea583c3ef053a1622471c4e31a351a0e1e380de8bfb037c2f286910ad1173e0198bea8b7f130c6a940e98b7e03a2190c29d1a210c7e18f83210761115e01982c88757109465241ff83fe04c2122c02f086a35c2108c3a5048a092c1d5851b0ada16220fdc4290571058669a8568816700ac0fd80b30bfa052421b818f0806142c0b084151aea13220b0c4370a1611fa059c5cf0292115c059821102c2055c5b9416182c2002c6a380c91785173e1d284d1075f0ebc1984211829210dc28582110b8b117423f4211829208442fe803102c1100e01a816084232c1c059821083f700ac0fd84030b8a2c820fdc0b30292058401881fb160e08460638b1c83f705740648bba816705241d7839d0422110c0b0818f006a0c940fd80b30b9d07ee2858dbb03f5173e2e78b2102a62c42059c3af042205240b0800b074a02ca108c1490bfa1a0c2e2821116411a0e0a485fd0806084617a82108bfb17f4586814b162117f60ab815116cd100e0ae84028b9f05740a88b808b8b05640ae8b0c88072c840ab8b6c8423142c22e8df483f7142c21b84c882c3063c67a405d80ba173c2e2402b976600ac59b40b38cba0cc2015c02b1675025e0a6804c80572c941d783a5066202cc00f80d501a207ec108814902be058401d8b7117a6170c2158d2b0be604646f6802b03be2e745a28033012d084632e80451bf102ce5c2815103f600ec6bb80b283f70ebc1ce832905b60bb41708bd31a962e72059c04f00722e142298bdf01662d6c081801f075e0e741948245049600ec2e18d2b0be611840ff8dc503f6101c5e985ad0a0e01bc5a2820904222dc40b182bb11c60c545ce4211875e0e741948ded08662e7410880331bb102ce5c2801f007237fc2fe803b0b86170469584030bf237140fe80b28807100c228845517a62f9c33682f30d062e722fec2ed05d62f4c6c88bbe8167035406980470165114e0ce84530bf937fe0a88b849bfb0f740744473884a05542394dfb878e099c2b445cb8092172a6fcc0c116b537de188863e9beb10dc2404def81a2034c07e4d6d9ada017a094c031025137a622784749bcf0ae4310804c9bb70f5c6ed44b580b6037a255c4ab096a10826f2c3bb0699378e05580af003907be1ea8557019a0eec2d8412983de04a2259c4b3095210826f0c5250a4e10826efc3d307aa29d220bc417081a14ba6eec63b07ed37560718dd5064d0e9e1d383a106d5376e07481858bce0fd20c0c185044e06026e3c3d507ae) (q (ReplayFast.packedGroup 6 0x8404b4e1384b6384a789ca3907f53c461b78b669d8f177472b4c8f87aa3b1c6474d4f87ae0fdc6a7857e8297052c60c4c9d993a305c0a58c1c993b055c0a88c9c96230f5458848d189422342787c09f050a06126d6ce571b5a039a786c34d1b5a2cda785c25b093e2f947424f098b7219422b9c4b70b1e15ca2cec26b0b3a3882783c5931a6132a61ac852119513b0e1458b1c82db0ee40b64de584be37920b0c3b902c13aee7618eba9e0b0ed4312c3d50c4a0fd2773c6a30df21bb437a8ee70e0d30be140827d04f6263a611cc2305be30ba781c37315e53c061b989628ea70edc1da87529dff098c06f4efd9cce0fea77dc6470f553be6232855291670f541eb83d311653bde34986469deb09fc59b4045808a3612779c3a3075a0cc22f3c5e707ed3bc6234842085b30dec55342c39aea0b6201ac03505853b1e763869a96232c441fb46258c4a192a33cc3d5191d0906120823903e5050e33c8143052a02b46d34eef9a1e17545f34eed87aa0a046af4eeb87a215ea774c28116753b9e1408d189dcb0b9c6644dab81a636aa771c25901bd3b861db83b514a926961db83b5134939ce12d8e729dbf37cc193407784de38040eb80769dbb191c3e245af9a760b042d7844503ed324e0608c929db710e421e81f29db30ee41da8a689daf096412b87b09dab0ddc4da4ed386ee0dcc5694dcd87760edc1da87fe806b00d46e6476d8eca0dbc3b64ed184e237842bd4b1d87aa2c72767c20111cd3b361e68322824b02440924ecb85120612764c1090216059274cc1d5052e08226e0c27f0545356e1dc83bb076e202210cc4e307d636c410c459787720eec1da8812857f296c4a68d470fe9086610c84e316e6356a10cc4e307e208642cb850f0372070c6e083eb06620c141838177059e366c16582f901fa0c8415f84110172003c16442bf864202a415f82c908263a6215fc011057e36ea6e0cdc101f93b162ee8d4693230a244c84e9d88820b0229ec2970a7a3a726adc3f10432165c07e47b384b2095c12d87b28bcf179c07347a384b21e8a0c2c3d7030a039a64dcdbb0b1930562ae81d51ab5138660a815d02a6138260acc150296055c2704c159936054460a4ebb86f623da704c4450a51373613680330cd529761bb837b152525761dc8e3285f70ee41db8a5c84333aec077826f01a2163c2cb84e307d636c419882fb07320c1418381b90386071c0bb8e091d92380416b8ec51b9a09e475e8219111a0f5c1fa864b1a02039c6b180a11431086610c80cf07ae14c41fa822b04ae096c325863f12ca0d044ae4dcd8b1a370c6e64ec984de038a763c61307ed3b1616b8eb69c1304240878e08897712ec71b4d0984b6342471942198432086c4194e09883e104c7044ec385963ada760c8470c8e230210cc21910f93afe1bb8a669bb70a246ed4ebd87720edc1da8aae9d77138c1f5829701a209bc2ae81d504a63aec1988305038606e40bb4ebb860e3aea03bc0e3003a0e5c03b4ebb89c60fac1984eb983ea144c7014eb786e63a061bb8ad09c073a047014eb586e629c268ccd471a323a12732c05b094239946a348bb850209fc45d44b580b6128425a4e0b85122cda67dc4d719f519ce0e286729a1738547058d0a9d3f340459b8ae69a4331bc6908ce4915734842b446739d3e244228dc8ab0a3502661e88098833310dc33940198032076c0cc4eb387ce162a758c2390aed159606680cf0f1905ee12e817b03ce07842b24ea78542387e7538a0a80e701cc69f4bb381622e7257bc25b0ad1145e23285169577340c6724969852604d414683dd1766387c105480390062afc4b684a115ed200e4b4849d100525a655d89688b7f09d42df4eaf84ea094a0f5c1eb1a153ab614b83eb1d5a139c2c64ead87d610846dd84eb0b193a760ee820a994f0e5465342359d3a1a4c1ac412b846a07340954eab84f60a045214ea599fa3a9467b4ea985fe06941984ea7843e29e2752c4d1035138c614b8e3088b7116c2104ea3879a12dc3434ea186820d42348c58f11c512d66618e0b0969184609a86888257082c09581a08acb184434885649d3f088450541eb83d6341a74ec25f0782022406e4da99b5219e42c64e9b8bba0372009c01302ed14ae21c852a9d33325c00e4e9784ae05fa6fcc2711bf215ea6b4cd6902493a561ee828d01cd37f61468dfc9c7b38f454c4a1b9bfe29e2472c8e5143608744764e9382a6307a55dc4a515753a461f78e8f85fe13bc1984e8d82e61a52455c0a3013e22aa745c173192d362e6c58564824b07c474081249697110c26344ed8ac22d2a274c4e909da1082744c0ad015200726e1c55f1b8535266a485589d0f0da41904e0f879e09bc7074e8584ae0a8a6c3c12b1b0d3a0e28e80791b7d17de19883050bed0bde1ee828d1a0233f417b4e8183e2111c0fa4e7f852a082a2e7c5cf1a6d137e02380b889570bfc19884df095515ae6c5856a9b5707546d54e7d83e6094c088816702fd39561ed83711ca937e60f984431bf139ee6ea82529cf30f3425b857a9cef382c0c14e75888619ca739c281054539c61f480ec9a1334241514e3f83aa38fa737c3ed1b6139b6232854a9cd715146f54e698b26396466b4e678b761a6a60dc289051622ea608c2911ccd13866088159183512ae19884e1084212ac22283229ccf165c7124e658bc2) (ReplayFast.packedGroup 6 0x100c593803102be145c1788bd5040a2c2a01bc0290ca60eb41cd8495065100a6016802900920472014c0370062010c01481ff023e2e6c5c18023085a0c4c01e82b90c4e17240a8804c823f00dc0218029023e2dec0aa8425062e2cca08fc04302ba07fc0218037005213ec0dd8d2b0cc20e2c189832d005a23ec33d844d16a900de2258029006e2e7c18a8b38806f0cb401b8427173d00de018832d006e109c5ea40378086008c0188029089e0be46b78d2b0cc2112c214845b03fe00dc78b8b86806f116c02181ff0212057c2238be31aae00dc08f8b5c88b70574021444f8062010c19681ff005a0eb447a842717aa05545c3846900921974161404380620cb40218427164d112e196842687571184210411d8cba3bca021c043005207fc0168b2316522c5c27d83130756047423743ab9646114458980490cb9010e01481ff16462c5c58184310c4618bc27b844a80530cb40148427176900a65ca8031176210a40ff8029176e116c1d5402980622ec45ca842903fe15842ae8461089e119c27984f1034a2cd45be80430051119e0188bb1089e2e5421481ff08f2116e3308d2b00522cd2227c15d1631112e18b833c884f15842ad8443031e13320b1c2ad0b4500a60148162884b00b419688fc881715842ae81a51cb90cb61d6839b06490b7e1968d3a83ff0b7c0ff803105b62f146f98b9a865b00b41d6839b08060ca216fc1ff05b63c820ffc1ff00622c8c1708bb083ff0b9c16f41bb804635fa0afc5610abe3bc2016c15f0059047e1b2855f0aba119c2a4411d9bae198a06bcb1905d22c7a021cd231e2d00b601880d7005a010c0a485610abe1574084811f1e322e6c15784210846110c223811d17aa2f5c0dd83690a9106ee5c18103048e156c126820b17b211541008daf0a221804525893f0932102a08fc465023d04c60648bbc823f00b40188b83048e09341058bd90402071c3348bd50ab615745228a4b093e24fc5ee81bb0b4500c608480308203289410d8a5281af00b40848b23006310f42b0855f08b500b602181ff005a2c4c58b803100822c12018c4510292157c2ae80310cbe17e42c28dc5165a07f478d4031808e10a4228814901ae2c7c1b18031165a183c23882db16c619d459440318abe15742328548805b07fc0218149021200b45bd803d006236bc2fc865f02020bb45ca410188a2196c6d084f30cd22e7a018c55f0aba2e8c213836908ca19b4211855305b607f4098402d829210a4173802d1a56198423c8f1709e619a45c384fb16f900b60a48043065a040417380310896047c5c5802d167d047e17384290abe157401e813103fa10941b28ef8806310a4173814900860cb40808109006201c4227803d019204c40fe8095023e15841d6825107460e6c26f851706c62f22227c071006215841d6825107460e6c0848b8d0a2e047c04a410185ce10a4123824d0a66113c10584750cc2197c69585f91b5e2e2c0238101005a2dfc59f83631a790cb6223832c889703145a644278ac20eb412883a30736145c5d14425819203145a1432d8abe156c29441ff9e32112c22481490ac20eb412883a3048e0e6c2ae824d02120cb458981030a2e11841058b2d165208045b181ff163e109c26c866914921cb45938425090e3c7c33086590a6a0b5451d44d9837e04a40638b08884f2cb40a4855d1656109c2888a450e62293423881b30cc2262c26c8658865b152c19684490ac20eb412883a30736042428b81ff1616071c3344b0b970e00dc5e0803d05de196a2a5c149065a07fc78c83a3089204241cd8561075a094428b842508962c2c2a580c916fd2c2e0648bc88a9736646d7432d89e619a4102cf19089215841d6825107460e6c084851708c208145f884f5006d081678c8461056a152c5f08b89084a00f430782ef040a0cb40628b488a9713d40648bc1065a03145a341ff85e237ca0b1c3190571010e0b181ff00863c9c0ff80430a962d445858669089e010c0a48daf0bf2197c78f8b5c9617010c0a484f3161611e45e2c2db05da0b9c6f98b949617197c2fc8daf16a1152e0ff80430292152c5858b55971214245c84b0b961600f432d82ed01822d522a5cb0b0cd2152c2128b5d81822d722a5c44f08e2197c2fc8bc505da36bc2a58b88978b2d4401e860e96172d442798669089e00f42c285f90cbe03045af8b5d1b4213ec2a5c2e70a9519a62b0855b0cd1152e2308f19172908165cc8bc508c23c62021c16316462c4c585854b00862d8c2308b288087052410285f90cbe010c228865b08e20b6c2148f2096c715842ad84f309ea2c9c334c18f1695152e0a48f19162e19a416fc2df163107fe0b1824d048e08240a4855f0aba07fc7368b2c83ff2d440ff84651e4507fe01e85610abe15740848f190842108c7928f2703fe154c1b0854a83ff07fc5b1454b8abe0e8c2ae83a90a960daa793c0c116b13c962af855d1e4a2f645cd855305ca0d845de4f258abe157417782e717462e641b0855296a303045a84f2381822d8a790cdf3162d3c7e21284f508e139262af855d1c913c760278452865b11241964f1b88ca0da42a94f198ac2157c08484490841058619b849d02c13c5e2288474894f13dc243817d094d3c5626b8b3a9e2309fc1eb8d5e99370a4c64d4e458106395c31d8f10829739140a8814a8e571bfc3958740812f)))) (q (q (ReplayFast.packedGroup 6 0x358a294c0d30a511aa659b873e8cc3073c30a4573879a15ca310c3b907e917ee1ea85808b6b0ddc0f3458787723422294c55d053a3472284c5090a51113e1e8844e8b0b1d1c2acc21b0e5d13d627a871f043e1ca22a8c58109ee0fda2a7c7250a421d9229dc10b002e006c08780b51cfe02e2295c27f05021baa294c6b501021c8a284c083010a1aa227cc33f06a113d610b821b0e4112a6008801b021e0424726449381a2156c13b8d1c84131064085841f021e082410782970a910e862d38d2c873315146a641a9852606a211ec4a90732162c1ca83a11a5a08f424943998472090c6968399092511e62a08246826b04d46a144698aaa0efc2d8445184fa3462226c4a5074510e61b983f4885708042c4442387a6079a205c5410a7610821d5c37316cd0ea67438d4c8747096c5f282a286a7130c34342039b7e080c59b4323988e0d4a15cc0791d8d093668083f8848f0f9c2c342458b2209c42bb423f87c60f2c2c482010b15081e0508e54840718cc2f5419389d6139c210418b85c210e202ec18b0326094a011c02305c200f46f3403b809e017401d420188be357469641fb89160eaa0f4c25b1b81079e1da83f4839f0f740e741e5892a34420e7c28d19fa16042688d34836733cc1008cbc82f30d041e9835682bf0fac18284e7066104fe2a78c150a910086228803d0856055c010813f1b8a085c6e48f16827f11442158157040d04c61dc83d50b6904661a080d7877e32a2017c02f03660ffc6cd40c182ea083409f402f805e091c085815f088a035c014824d047e07cc06089eb03ca00cc1d48be7074615441b540c1805e091c085815f088a00a4126823f03e6030406b89eb0cda042c0af84450232030c0f38b60823300a410140c180522dac01780d7048e042c11f824d02be11140f981e913d500be06b8247021604c40bc8b9902be00bc33081190cda2d5c0608b1e823300a45b58159085637a45e4402f80522dac0178159085634ac2f9811903d210fc5e08d7f175d05e60bc802901922c3a0bcc2470216057c06b813103660ae4279840b02f22e8427c8b9482f30564211802f039e05e412285f30cc235ac6f4844d16522fc4060866d16bd05e627984230ab605e4191843f09962fbc184844d1a4a07ea191c3ad0736156c191846917c213e45da4469893e2a3a15cc10b02be0564211855b08f2198469585f309ea2a84234802f0572091418484a502f2132c0648b2689eb1424779446981922c5a06bc0d70261091e09880d70262091c235802902ca23da219c68f0b763792123c02902b2054c5b4420381862d3a0f4c1e7178d058e0b181e91256127449841e9894a127c4f8416393ea24d42508a0e826304c40d9850f0ab615740b141e5805207945ba81e9167907960f381e4826300a45b78b2302ae00840988b83007a091c2348bd90b0a17ec2f9843317ae2ec41708203173511a63368f26848f04c45c1802902ca2dbc5918157048e093447a8bd90cda2d6410488e082632c8c7938b2317ce0d8c09844398ab218846f84097807a025a101c55f0ab6382206bc0d705da0bbc5d741b3966206cc336852a83672fdc21c8bdd12022cc429484690216080c0af8d291a1e2f4421f81a503660bbc5f68bf309ea2a7a234c02916f22cc40ab8b9102ca3b3a101c10b0a5210e45ee8901166211a40af8c99088a2d945d4820305ce2892294c43917ba24040148b791662055c11f824d17ea07cc0f389eb13a6237c177820302ca2f4447d8b6488732cc421c80c917a110e648084391c922fda21cc529120200a411f824d087207cc4e9820104062e445b2845d193124064808469166203040648b6519322f42480c247049a082c33682088a5703045b244398abe156c21c452980522de42af855b03be079c2958bf4887310e429448fb88d2326247ac247049a14cc1058d7281b7020c06d4181849208f40f841138226060246ec8df043e23c2024c049008522ae455890306e62402455c37706e2242211dceb51155003e007823a8633237418c8c530626313a18cc3170632332246eccdf18ae0c5466848ab94c60dc4536479d83aa0bda28bc28107aa0ee428b473199421932396c25b0a611a4e1f7865e8d070a3c6f5467b87aa31ba334c28b1e29198e04f82848cbf164c6ac465d84c6398232dc28d166d196671a814d02b63302317c15d02b230622dac5b50ad1189e1df8341010a32a2185c34101060c2c31f4623888e3792307c8ab19ed180613f8e848bf3164c2df45e7851a18922a9ccd5184d12d613184b48a970f34263453584b6339228bc25b0b3114461dd82591e21136655d8616861f0c3c6d944cd854203f224cc37301420612243c2191c4911d6762864c88e318ec730446f8c763792233c2891e19116e04a80e2889f09dc071444b999a0c6462a444983aa0a3c10444478c760e1a216c28b0c4910a61408b1c884f0f2c1f18591080110961e583df08011056623835088070f9c1d8428587ae0a142f3438b9c8e37ea0ddc1bb1cad0cb677b8d4685bf19342ee8bba84a3075424242058bbe18cc1a841ff84ce17746818e390d0506ee3498dfa823f147403c8e0c823b103420a84c880930214040879c808723740418798806f099424f83b90ad100c66968cb3079603f2016c0d901f900a601b8029089200b42b083ad04a20e8c1cd810905be) (q (ReplayFast.packedGroup 6 0x3a9406986cc833b0e7454787070502023c04884c30dda095c151861519fa107420c81a705320a4c0d48dcb0de6029437e4165892603bc07b82930d9a1bfc5b686f28123023c1ce815502ca067412081af037a1bd4377827d03fa125413d8903012109ee38286f50d460f1c1d141fd821a042471b827b032906760b2808f082610740aa84c71a2216a20b2c08f02aa107420981c105560a9c05cc4c707361a1a047c2ad011d024607b85a4811f023c0aa809101ee16a2048c08f073a0554048839d037a12a437a4091812202e405885a5151e1c3a05cc6f50e8206c438d4091811e05541f885a8811f02442c88a8f02ca05541ce84f50e1e072c26280fd064214a41388ec9073a055420c841308fa004400d808f0afa042c00b8d91059602e429d8eb70a1207f42c18c63190e322426d8c7a82cb05541ce84f501222a3c0e58591098a1064085810901a2129c13b80ef1262113c22b81651a260b2c17a8a1b0ea63adc18c86db0e721c3412b88fa8123055404880f70b4d02460aa839d09ea02440ce80f30e1e0ae41d787450d5a1c5c39c84b50e150ebe352858505450ae630a8cfd075e0ae43ac875f0cf61c621d7c7110e2a19ec38442b98c2e177430a8cfd1a8e1afc35386c90cf603cc35d419d873a06c4773409182aa0e7427a809103621bd437c86ed0d4614ac68c409182aa0e7426280fd0796067411c857b0826107c2978011003602420cec41d08320554278839d09ea156c1d78d1d04e2153c20e841902aa13c4008839d0826042c00d8109011e0b242848659033a31e46398c7f085e310a0cec41d083213c40848041033a30346408c45190a062c63b419d8a92067415c4659821230fc630817d0e25153e20e841902aa13c41ce84c50216004400d854f011e14246328c8d1e3a31f22a7c41d083213c40858c4b18b6152415c8c41033b14ac0ce874a875f0f841d744f5898a043408482750329131620e8413021a043c26284c90ab6070412081af037a1c9448086ef0e021bd435180d304fa096427a86cd0b220a8c383861519fa33e21cec54f02aa052420c841308fd05560aa8b050e06070c0dc8659073a1c2436f87188a0f042c5504155960a1c0c08581090cb205543438507194d0e7658287030372042c084865902aa0e7428386e302ae2c0a3a5c7091a321c62367c27d04fe1b3a3a0c70b0d5a016c39c471b8e2e1c2c3a5873902d209942528d8d0c8d1c3e20e84190826107c3a0870f0eae1c6c22886ba960b143c084870302161382581c10b021231a464f86d3033a1c62381c1c70e052aee1e183a29543331465d8c4d02fa0c5c38646e3821604246638cb7029a30f21c7c2650c8e12941c746df8216042436986df029a33140be8c4c8dbf30140be8c3a8da7171c62483171969196608581090a1a142c0aac6591c6a327c0aa8cb083530bfc69a81a91aea1b8c36986df0a6e19e2547c10b021a0a6c72949318aba0a5c68e49038aba240606882731a390e7608581091c6a307c6038507033a30f21cdc39b073a347247dc3190a621ce247ac4e31c45075e67e8d0107ba075c07346a984da30522fac3b90745075e5f4857e81230244354403f8242075a004c03f009e0022253c2771dd510be18b842f022e17d4253411f823e3792470ce891739237e12c85988b9f0b2c2e74777896e0c9a0bcc36f02f10176014805c81b70f0406d450381a63432261c275098508f62c7823c8333140c0cc4765851e350a3a7c02916f105ee0be817a845b099c685412b845a04aa00cc0d5003107ae12f81ea8bef0f942fb40359d3a00d20a1c46302851d1e0c78ede8e7f0a0c67d473784ca385239ac2971cb51cbe1f3865f84d60a44215c5930856197a272c3e509c91cae2c78e20847f164411f4729821a043c2ae829104a51c962ad8eae84f709b413d47239e122f4a254c21f09521bc238ec0271ada35c2352c25704b21a9236bc4350045130e086810909851b0e1ea8ddc8d67096478946a9821e04246da4585850209f438e45498e8a1c5c26b874e8353042c08681a88987130c0ca4241847204340848241032913d637a87010d9a1a8c37f84f50df10ae635386bf09ae1b22120c419057212540d781bd054e09e4209810b0212161414b8549048211fc270469d84b20f1406e424184f2042438086ef0d9a1c1c1ee8c6f0d3a16f41518e7304aa1c14378856d0481156626b8e1c8a9f042c08484e08a931c5c37a87450dae1d3c1ee84d718de1a6434d85b90bde13f4236873705961aa227ac3370a210ae624a81af037a107420c81a7054e09e414a829d07da03bc07983310b4a0bfc2b682b90d4e1c5c27a871a8573042c15c86f50e8a1ca43a787410e720cdc09684d719710ae62a486bf0d921acc35d83370571152639584f584b23c4c03c87210a110ae658683d50e55082630983aa823f177432683aa81630824361877704f61564085810f0212047c11c8e510416151405882b884f71ddc2a786c2816309ec140852b01621cd215cc3c704b20a8c15c8d0884131524079801b002e02d41508723041213d2391c01b002e02d40858e990ab1153e2a785091c191c8608781091b711bae04182028573147430b82b903ed047e087810903e6047c0f845498832107c2a48559021614ec10743e387c61baa38fc2a11b7912a613684a88dd716545ad46b587ae) (ReplayFast.packedGroup 6 0x2f40e780a10db90b2607786e8839f0b2405e86b7039e03bc36e41cf85660f4c1ab863d0be2033c17380e70466073c1db83b91d2a1cec3b587550ed20e461f5801086ff0fac0f542c9817a01a43b142b9889e00cc22b82c90882129a05ec0bd00d20ae437280ef0d7902f61c883d9055e0ed41cd837f017a2c521bfc39107360ed41ec835500d20e941bf80bd16350e961c8839b076a0f641d280bd87ea0abc159864b0c9a18d43188357017a0d421d2c2f116350e7607786d887370ed41ec855705660ac46d94391857201a4159838d0d7a1b2c35083d30846192c31a835701360c821c6c0ef0dcd0d7e0348772857301a415982b1019e0b9c1ed80a1057218f42db85f101ce08cc32183b50d7a03d43a1406981f601a43a441cf8566073a1a3c6610c0101a603480f70ece0d7c1a34359855e0acc1ac85210cfd0d7e1bc8750868f0b0c362432f9ba60d4217ac26f18b90b9e1ed82b91aaa3bd2162c21b0d5501a603480f30dcd0b0e3b382af056608161e08083040a398a0e7c2850c6e0d5a034c2c300d2109c3bd82c305ce167c3a482c50eba03dc0e785db0d8a398c3b342e785860f2c0348db6858b0b2c3b783dd051a155c05082c501ee0f1436242c385961de43b7876707b6033c15982b106e211a416142c5819e0acc15883930be2039a161c637057103e624e8dfa80d30df41b682af05660b0c318876f07b60ae431e85f11dea03e416282e70ef601a417a86af0782020c1a842f587b60ae431e85f104ee056c13c8b3685cf0f6c15c863d0be2196a162c0f906fa1dbc1b683db057218f42f88ef501421cec0348e950ed503e61be82c30ede0db41ed82b90c7a17c477a82c505ce1da439d83c701f21ada173c0cf05660ac423483c10e9a03e436342c587b60ae431e85f1019e0a141198b3685870df416183db0edd0b0e31b836d0ede0ae615980a106ad0aae1348d7a855330dc0a88cc0854f17fc69f428585620acc2d840d786ee0d6406b868f071a09ee30985b484d7085c10d89e284830f2c2bd423f84ee0f4425b8e790eee0ca46a882f1074d08b651c80de84332eec1bb844680230a4413583cd0021080630d86130c2a33f414083d5077215442fa41fd893a2aea0fdc1fb010202143fd41fb8f96020c4f44011802210aa0f5c0110cbd06a6008872e833b004447041938022064a0c5c011081505f600881fa82cb0044100415b802208fa0aac0111935053e0088ed080ef004403b414d8022380204cc011013104be0088e88822f0044756410f802213a2086c0111cb1042e00884aa821300442fb40ff802239a2062c0110e6902e60088dba816300446f14097802212ca048c0111bc1023e008866480ff0044609406d80223672034c0110af1017e0088420803b004400e40238c9616d2010c21911c5006e1c8801b197e053461a401b82b6053c60e4017876e0a12008c41d082605541ce8017003607140de81b10022008402f84c88043042c0848327004201b43ac87390e1a1c6412b827d054618543058023198a01a465a402382d2126c27b81a100fe05f460c8023194501fe6248c050dae3142036c32702121b4c2838069062e0c4c628406998e230ec62f8cdb0082062a008c01b082600440ce82c680bf152c69b402198aa171c6358ccd19ce013c21a817d08961c7200dc017073a055420c84130022006c01082c509021bdc01ecc270aa6338c1738c2c80430e7400b81550e02006c01086f902160b6c01e86ff066e32ec62a8c6b185a025c020804f025e170c2e085f30ba2045c03384ff07ae1c8a01ec39d00361be407980fb01ee1b3437a86a304fe346425486ec80431be420980110212171c62483150592328a00dc39d02aa1c0400b84190826042c08480210b8e327c60c8c69189200f400d870500be0b6c17684811961017e027801f06121a7c07f803b009a170c2e086fb0b9a16b42e8805f00fe08b4034401b8212042c64f85c718d231240278453196e1d3c5bb87010036107c1e686871a6e01b437f83390dee0b2c1a3832f063d01b61e682ff1a3e0bc41af4021873a055403680210dfe03ec07b86f50396130c0584021873a01b4377801702aa1074209808f0d46024401087051a821bd415282a9038202e2010c06d073a055438080170216156c2df83cd039634dc15282a91a3a2e3c5dc8b2f1b3e0ce40108bda81230eec37787010c2a185c67e85dd0cf61c1c04887050b7e072c37682a904c61ca406e80c5165d024668185dd0c3e395c0f58d070dda01e4378851d0e41023e1ce815501ea38dc07786f50396125436784c30bea1c12036c39d02aa1c0400b81af036a34cc37686f50e0e095c14082a30c2a185c6808d03011e1bfc01b806d0e0a0594351408f81e6073c366406d873a06d437a81af0dda095c00b8d330e0e0a04151861b0c26185467e83bb07aa2e142c084d11b961db200bc2ad011e02441e682ff073a0554343806d0dea06c4086806d073a1bd4048808f079a34dc20c841d034e0bfc00b81a880db023c04883cd1a6e0bfc20e8419002e01b408781a703530b0c0cec2f31d91043e03681b10122023c1e6868705fe0554086c55b0ae234741d280d30926107420c833109e2164407e406d8122023c1e686870ae2130c2ad839d02aa1064209810b021a107c08781cb0dda2a3c12b870705020a8c30a819d00da))) (q (ReplayFast.packedGroup 6 0x48c2b68b068a0f141c50e454b81de356a2a4c4a50be9150610d89788a77086c3db453984b212ae1a684aa8a5f09f4742452b9cc6257a294ce63069a25f2291c21b1489148673189b08a2b3bec3fb450984e2149c2ba4365960e0c841b28ce08a0f08740de88f089ff128427f44f9829a113a0becd8302f9075e2e581d689ef135c21644f586f6268a274c62f186d137e1bb8aac80a3014401f81948807157420144dd876e0ed455640af923a245c33488d68157369c05580cb060e02ba26dc3e71c6113161bb880e89870ddc54844c1879e38dc5f58d3685df0ee41db89aa85c70bbc1718c20897f0cdc33444b386ee299216fc2df0b6911161368d1486c30d846b242c19cce19e201ac2c1088a00d2257c3cd029d12ae73089fe89530eec1da87ec892733f47158cf684e7095416140e987ae03a2053c3d104e6043427584a70842029c114426b892609ac50e449b881633c2249c26b043e274a22dc21b1315102e4f18a850a42299a154c4c10962017a058c40b055102be05780b11afa01421a2c397068a116a240c21b043e275a06bc08501ad11d60b8819488af366c05e445386ee2b82225c21f10dd089e11381a0888f14844374095802a002c04a444185ee192a21aceb715cd10be246833082170bfc28a810a845b0964116442b84ae166203ac07509bd108625f84af00bd107e1db8668883b0edc6af40df84be037a20ac66105450f6640c80370f5d0e9e1d383d888270ee41fb86390c8d102e0ae8e928813061c0c68252880f19745694405843e2812004c55f1a890006000800887b3000432243a7800216ca1d2c0010b590e7610d8a3c8737020404189f687270bfc6b083b1056a13e21c6c2970b2a389218dc31b070d0d7e4b1832d156904fe6e1813e86b3280c6f2881885eb0d6432682f486b317741a7cbbb159d0d2e3098377070d0c6e1bb8ad4860b026c299868312fd0bd62da8ace85cf0ddc567415b84ea056a162c2810bc631ba100c2011a810b0e13e8d5e8567000413383c71cae037c672806f004a16aa158cd7d192d0a160ea8968846711d45e941eb8bd21a5c2bf8e950a66026c341404d851e1e72003c25b0ca900060268001000e0b0c3a44069852e1514076400781e21b9c000835f07760f5c0038069009a07ac1fa85550466192c32681851a02177404d82f50e9a02841a68d630ee21c9c399824f8a8a1a0a034c00706be0f5c12780010776033415982b10efa155413383930c820a142f2868f0c9a341c1a5876a800f00041af83bb05ce01a41158259000e07aa034c2e701ca000406c8069060a1334003c35f000e164c162430580020d7c1dd83d707ea19342ee82e701ca093c00080d900d203f42c9830485cf0d7c1eb8001077601a402681eb05ce2f3c1788384860b39843b542f581ca000406c806909990b2613a85bf05823a742228574858b093c3bd404d809a0d7a157c36d0179093e1af83d500020eec15982b10aae03340268db2847b031c1fd42318b1e3ac4712422986860762091c2750a82062c04884bf024619aa0e7c4dd0479059618284af049d000603480010ee503b61f582c481970fa405880ec817b0e9c6ba4001809a0002053c58302c901361bb8766800f0ddc39d4001817a073c1c6835f000203d40038557077207ac1ce83b905660abc1ea83f50c9a18c41a7851d0aae102c03c835903d6086c07786d105ea1b52003c73b07720acc158855707aa36cc11483f50c9a340c2b38231163a10242038405043e086c33b852280030e341af8557017a000420986e1074a07aa000c1cf01ea0e341af81cf00020f542ab8769076a0e6c1644001871a0d7c0e780bd07b2105400083d1000b173c343400180f20f542ab82af05660ac40008005076e0fcc325864d0c7e18a418d8495094e115c5c9400180f20f54000800588161d52000c3b706660f542ab839b0812001c0028001080e0fd4214864f0436088c2ec85390cfa17242eb804d014e032a20ac3d900f20e341af83d508161cea1ecc1cf082a0e341af81cf07aa155c15782b305620f6415c8db3172e2d041b180bf16a5105613b8dec88170abc15983b5082a079a1c6c35f039e0e3420587790ef60f440d487490ece03bc373827f07ae0ed415782b3030a079c3268631017e0d4220cc2971cd508362a2829703aa026c106441381de073a205c0bd0edd0e961da8760871b0d7c1d2838c875f0a742a28e3e858b16242c684e30b5107ae15982b1019e0f5c6d941cf80d21af420e80690d7a07ac1ea855705660ac416281cf01e21aba162c0690d7a07ac1ea840b08261a820e7c1cf0d4107ae05e86b900d21af415982b10d960f9c20c86a1019e0f5c16286af052207ac1d786c70b2616246d98361179d0ebe36580bd0d720f9c16286af03d601a435e84190d420f5c1d741eb80d21af41d983b903d61b1a162c0690d7a1b2c20c86a1017a1ae420f86c1074a1b1c2c78d3105890e961eb83a4883f01a435e841f070e195c2de84190d4201a435e827f07ae0a8c115841d0735107e05e86b900d21af419c82cb0d6110761da86b6883303c43578413817a1ae42ea82c48817155c1cd43d9876a0edc3aa43af8aaa0e6a1d2c0cf05620acc2aa83b90b6219343104359877e0d621cdc2b30562073e0678db2817b02f435b80ef039d0b9e15782b305622e9c5d28db2839f) (q (ReplayFast.packedGroup 6 0xfd432685dd0c9633f400380f107ca10ec20c885d09a2353c5ef8533017910ee16583f1070a0edc15783d507ea192c00380f107ca0a2c76186250a6613440e0843b17be02f61b380bc855f0abc165847906660cdc55144798596116e1f88385000e0ab467044579096351c3ca443b876e0f541fb864d0bba10ac334883b04661e02215c8451a8e1e3a0ecc09103b110663128cf7044a0a2c3c08e6110a90abe1db800707e2164c78382cb070a304452e80f119c20ccc19b8a231e1e224a04cc377136220444ad84b515b5001e165841901320abc0038423113a3af4298825b158d108e1bd8a8c817f02fc398403b8436087c4e7401f803e00ea157c309055d05f6676817c88430dbc21142ab851e0aaa20fc3710c4d04d6149813482f715540bd441b851610ea035c4d706ee3c12003c2af0832001c16583f100d6227454689a915920dec20d441d876a10aa003c007055e0b2c54683391585106e26e80a68833026415785d5060f086c51642af876e001c1998099055e0c1c165889513461064552825b14ba14c220cc89507e201ac5538a5d014d0dae13e827f10b90d9610d8a32861f09f4140827f10c10c1e00382ef866e0ccc1658a9e855f001c19980990596175410d8a2482130ddc78740e787ae1a5c2f4864d0afe33dc74a83f50a66134404d82ae814f0a2c1f88ec30c4a0614268809b014d026604c8a5a815f09c404885768133001c19980778596294a024c33714fd005e7708f0e800f005c03b80990092001c17780af021209fc1eb83f70c963404073809b07e2323c2998ee909a2115a139c49d15ed042617783d707ee087c3258d011ac6193468189ad131e260c4e681d5082638cc493851d0446187446c40af90a6218442f83d5082620ec11181bd1061012603b89a5013201dc10f898100ee26a41398109015e0f5c03b89b106ee0122084c27301320c1c77484d1002e0fc42d38ca50a4a149c084430780ee005c4e54273800e365a057c077000e217204cc99900ef137403b80af07aa0fdc32b85bd044614bc3258d01191e14cc77484d107e20264091ce950136115a04cc0070132211a057c007002e01dc05788c307ae0fdc32b85bd0a5e070c4ba40af91860f5c1fb86570b7a088c2978975037a02ba03bcee100ee0a2400380171b8e0fdc3258d0101ce026c1f88a8716762c4426880a78a66115a024c3f100920b2c1c28bac80930b5c1e880d10ab60f9415c830f07620c1c27c4017802e048c1eb827f0092029c17783f70c963404073809b16da087c4c584191301029e0248ebd002e048c1eb83f70c9634040248b6d014e38bc1eb83f70c9634045b686570b7a029c29781c3127d029e1fb86570b7a0fc42d48d311a82292a024c049135201240918017014e255c12b84dd1e21029e00b81230092086c1eb83e70a22201c5168e31014e137413989f280930dac09183d7076e0fdc3258d01002e2db413f80e70136195c2de80490836151414b821f0c020d9220dce85123d0dae00b812307ae0edc1fb86570b7a14bc13f821f0c9634045b680e70136012449f8545052e0d966f589328093048c00b83b704fe0f5c1fb821f0c9634045b680e701360f9c00383f1009238c42a284eb05960e1452e836b068603f421082b90631012628887e50092274a091c007113a001c42e8017000e048c11c81c3108e091c46042fb86f60ac61658894848f09f42a4423984fa22f4460849d0be9048e00b8007024608e41f8806b89c6073c2c7824700d63aca11cc3e7011a38c426888bd108e14bc6fa84fe8247005c0038223013306f441b408d843621f200bc01707e201a400b807705f60f5c1fb864b1a02358c50e4077800e223200bc999002e38bc53f8077000e005c44683e71c62296c1eb84d117a619442dc84ff129901de0038017111a0a241f38e3109d615141f88ee11d7e061404d82cb070a0dac1a180fd08420ae418c8a5a80d711e411c809901f9005e003888d143a296c04f80168093113c046808b05ae0ac403b40078246175400380ef0a76048c2ea8007009201ac10c841a80d7086c4c6400782460d94003841d01de175412d83b91dda01ac10c895f08a22ac220ec00706ca048c02480ef1ab61ecc7768977159611444174365824601242a5800706ca096c77685d506b90d960e180070092152c09185d5083e19a410d8a4e800f01240918007083902ae10d89d0800f0fc405585a91a360d94268837715b6001c556441f8436291a0fcc1f9092a35da20ec3f1015616a41b2837715bd02ae27182cb16e5012602480aa8837086c4c241658436263a035c21b0fd10126077812304fa01240358165105a1ec440383d504ae10720b2c3bb04b23bb4564845112e901ae2ea83e901de0124091841b083e12e44168807076e3bb4774825509a21f54653806b02ca0b540a7441f905a209c20f880688370eec12c8eed06bb086c5264049809202ae2ea845b0245012609180ef009202aa1a5c21b127d02ae05587b10a5e186c1a5881081570d740418aad08a2256a024c0ef083601e405581bd0446012220dc35d044606f43d0435d84fa1aca187c343067e0b541ae8097175633241878cde8337156c2d38cb3194a10fc264841b091e066a2a7cd47069a24a2091cebf070e03bc09181f78c9a177415f41238baa141a055c29d015604840af8e2903ee) (ReplayFast.packedGroup 6 0xedc30d861307490c461118310874b2e141a8cbd305cd0c460de8e7312190bee07788c082770164003821f080a0edc1b98b850cae16f41c3828105f60c4409d80ef06a2095c12c87a686a30edc195c28107aa1662188c3b7070e0c44077886d066e19a40d7884c86230edc18882590fa60cdc33482230f6a06c43cc431187aa0edc1b982810b310bee1db8373070e0edc5c2864d0bba21bc0e1845b047b03bc3ea422b86a208ac6fb41ef8a6e0caa074c6310bba0dcc1db83410106036c0f7831106a102764908d470f7d016611e805901ea2a1a02cc23d05f6001c1d2805901de0f541db8453066e02741b9838707e621d4727864a813b221c3318a1880b30e9411e82fb000e03bc1db845307520cdc1ea83b7110e1cf41468d4f17a619a40748b3b0a66192c326899509a2340430281af1d2a251c04d809d094218444758dd100b22772229c88b070e29ba1d2c0f504790d6632389bc857f0e942e9423d85f60afc11e8a83066e001c53a837307e2169c182c38119c108f6003882d01e20edc459823d06e60fd432685dd1a8e0c140d7845709320894730895e860b0edc459823d06e60fd432685dd060a218424c82251cc226d2182c3b703fe230a11ec8b3076e2bbc40f823312ce06b411e42bf85f6001c1828359076e0f541b983f50c9a177415f83b714fe0cdc334899886b30f541db8a6f0fde0cdc3348233132a06bc4a3430581e20c141db83870f220edc1ea838708a60edc1c388bd066e19a442e4305876e0c1440c83370cd206d43df430581e20f541db83050a460ddc173833717a619a4119864b1a0226bc45781ad1ac624ea182c0f1036a0f541db8359066e2f4c334864b0c9a215c68085dd1a9e3a541a6830486b30edc45689b905ce0f541fa8ecb1d86193404d85330bba1a0c1ac447988f23392291c8af076e3c3c51d87e1066e19a41198987035a24ea259caed10320cb44b043f7869221f217dc2fb01de001c17d80f514e22a1c1db83a9870e223215fc1af057d0bee0dc82fa870f0a3424c42fb876e001c17d83b7000e0e1c0788ddf1d6a0fd432685dd03860afa1c3c3b7047a0e1c1d5864b1a02196c0e4888c870f072453842fb85f60d7e3e1881b03fe1e42199c0f114e108f611e88c2860f0d7c57842fb81e21fd2126c0f1150d08f64e58af303ff0a2424c404986720e1a003c23d00920c1c12682fb000e0fc419981ff02e50cce11e82fb00920fc40ff85a91a622b24140833312ae2b1c1dc8f0b158508f617d804914b5005e00b8a16817f0eec1eb827f047a0fd405f8184849b012417d824d0baa0d2e1838a5a855f0eec787422f8f0e0d3443341d9900e0d344f940a7814e1eb20cdc4a10335048e2508a808093012409183a9000d01260ff8123000e03bc07885d500920ccc11783370a4501261db81af00920762117c34b06ba0edc1ea83f70c9a17746a3820b84361f920ecca870d860afa0cdc2571a3208bc05e414f852635ea09dce851079048e0a7813b0246023209dc13b02460edc00381d9066e0e640cd41d9800e06e445e419b87ee0f54461413b829e19346818123049a0bec00383f1033605cc09d844a833706bc760414f85f6048c446413b84ee0f4414980d103aa04ec276819b029e025c1a1853f03b1066e0ea82930a8e082a091c2fb076e0f5c0ff812303360fd45e98a45043612ca0cdc12307ae192c6808d630cae16f40cd8601066624fa0cdc12307ae192c6808d6305f62872091c1ff055e0fc400382fb049a07fc0918173035e195c2de864d1a060fc42d48d310aa209fc7398e8512e5048e126812305f607fc0cd405982260164000419b800e0fc40b9c29301a20e640d7819a815f0f44659811d015d048e0ff82fb07e216a469882af0c96048c543413b8ab6034413b829303aa094c0b984ed027604e4048814d18b9154e29d83f482470fc409145519602191c4ba412399fa15fc2998cf709a23404091424d85f6365a11ec23d0bb6030c126454b8c9a17744238d470f2114ae6a3852b129d152646e852d844214b229dc2cb14b914961a68d471269116e1a68d471265114e0d788bd0466211a211c8bf04662122199c1af000d0abe1eb83b707ea0fdc16582ae85f706d400342b3865a099c0b0897083ff06e400340bd9a8e016c73b40a7869a24aa003c0bd135202f405382b30766001c0ff837f05f507fe1dd81ff000d0ace00380f1017a227405e84df017a0ccc5618f0f0566001c05e80a7159234bc6988a2c85670f5c1fa864d1d96376c03180611a06177401b8007017a1d6c15980f5100d0cce05e89a9000e304405e8ac9014f001c05e80a701ea373217dc0f51ab5029e078889d014e0b2c21142ef92f60d343dd41ff81ea202a05ec0bd05de116a05ec45b017a001c19981ff05962a920ffc2fb01e203d40ff8c1108a507fe1db852503fe19341fa83d71822230a292cc1110590bee07a853b01e20bec1998525076e07fc073453b87aa0ccc1db83f50c9a07fc292c2cb0ff914464e486471249138e1bb89b088b70b2c22d44c386f6225223cc26708f1075e14681d688b7297422d446388c6381a23cc2610f0510ee43886230f2502f600381c9017910661bd84c2817b0b2c52e80bc855f0ccc19b84c2817b0b2c1db800701e20abc05e8333066e26840538892817b001c07a82cb07e20e141db82af07aa))))) (q (q (q (ReplayFast.packedGroup 6 0xc4604c8021060b087c50341ab86220a841f88305035e06ac10f87d483570edc1e9837307ea19342ee834d03562602188c2a107e21014182c02101f90b0606986a9024221ea12ac21b13a907de1db83d306e60fd432686310bba192c1158ade81d30a846cb4099916202fc40e405d80ba0164003809901d20b0412a80ef076e0f4c1b981f707e9095614e83b7128e03bc3f78d4700b617842ee862b0c9a121c12a42c1800e016407482c11d6a22341db83d307ea192c31a80a1060a35342998d1714cd0c161db81ff13310b060038a7101d303c402c809900ba001c07482c101ea164c1db837307a60fd432685dd07e20724188842b066e0c12188c3f106e602842c9800f07023252007c269016e003c0ea81c51ad10b0607a805905820edc1b983d307ea1934681864b0c6a0c44050831d026a353218ec3b703fe0dcc1e983f50c9a340c288431186ba0acc21140e98132017402c8c1100b203a42c982690522001c1f88eb707022f341f580ff1c2216242ba84eb09ce04fc264824905f7110c0f940e980b2001c07a8c11115e12cc19b83d712c6104c119881c81330264077809901ea03a417d852d0362237217dc3b7066504d6299835a81d3026407a800714e1026602e8059076e001c04c80f101d20f4c1b983f50c9a17742a783110f9103a609a83b701d21fbc4a385e10bba016c315864d0d220956537833717a6058e250831c81330fc404c80fc826b0edc09a83d306e60fd432685dd1a06153c28a41358fde251c1968a728133017402c8c11026a164c6998059000e02640b183b706bd058e1db837307a60fd432686310bba192c6a3822b069a24b209ac3b7000e0164608809906e60f4c1fa864d1a06177412a8499044a04d44138161105504d6292834d02c637ea04cc1350b2634cc049835107e2026417d435187361f44042880c826b0edc09a84b307ae2f4c32685dd1a060d4407c83d886bb1dfc323879286a3149440e405d80ba07042834181830e0602160cc1100b109561db837307a60fd43268d030bba095419b8479087504d6456878b10d610cc23c88b080bb01642ae83f1026a075402e81ad1922140c06880fc80bb04d41db800703820e7453883d306e60fd4326863101a207541368059052e0edc077835d0582113c03c8dbf0a3a129c02e81f285830edc077835d06e60d44160834107a6001c1f883810b522f2c62c8469061a3382160c2c100b10e760e0800714e20edc1b983d307ea193431885dd0c96299c11587f4826f075414b813686bb22140ff899286b3340c2ee8dd8824315741368dab02de0484097832086a3266c0ff888e826f18740488543026e350a160c297090d04d60d78007026a03d41db82c101de0cce4cc831b83fe2232160c0f514e104d609a81c1076e0f4c1b983f50c9a1774188864b0c620b02188cde50fe904d602c8007066604d217dc38119150b063e489db045703341a08e6101b6020c11542558f1e0d344364135826a09541eb88ae84ab0edc1fa8bd31d6a30446d24135876e19342ee81c101d31fbc1a689dc813b095c12a893680b303a404e8059076e001c57983d306e60fd43258d011dea03bc461411b83aa046c0f88e830c3903a604e882d013a016400380e9026a0edc1e9837307ea19342ee82a10a5506ae1e9837302770fd45df8656826b207c4b384511a8e26fc2ee864d06360cdc0dc8aee81d30d740748af3076e0f4c1b98223105a0fd432685dd03aa09b41fd807903e2046c48e40e9876e03a41e9837307ea19342ee821f0a721f62074c21f1411027602c809d076e0dcc5c286570b7a0a0474280590356027407483b7070e03bc42340e9876e0dcc5c286570b7a0a0474283b706e62e1432687b101d2256a04ec1ab00b2001c1ce813b00b2001c04e8311074a04ec02c8281000e04d41bb8e8512b104d60ea826f05020b0417d829301a213b415083f1026a169c0574311876e0fc4188861b0c2610d45c24311862206e44dd4135876e2e143268d03085214cc1408351026a3a141f9435186b2248217dce8512410b061db852f097e258204ec3b707e20d4416086150c2e186c67e85dd0c2619e404e8b850a66088c17d42c188a60ddc4d7880d07e2088c06382fb0d3a14cc160445385020edc2148b850a6619342ee809d026a114c74287ae88a7351c1f9c22311910d461ea83b70622186c3098b850b6a20342288f00862314bc4b142fb826a22aa15cc96505be25620d5c059076e001c1f882fb06220e741b9838708522e1429b864b19fa0d4415c8a45044619ec077884f035620ca15cc38105710d461ce83b706e610a429b8b850c9a1f940748a3286230bec2ad813b00b20edc003831106e60e1c5c2864b19fa0d441f980d1192203bc45e867b10b90fce1db831106e62e14326864b19fa0a841f9867b06e6156c1f885a707022f3464887c301d226c21f9c3b706e62e14326882701d22b6a1a8c373000e0fc41c0835105730ae425c831886a30edc1b98b850c9a06fc11187a101d22412188c1c3076e114c1f983d506221a6c309835088a72e143258cfd06220fce11183f3035e234a1f9c1ab13750c4633d8aea85f701640e183b7000e0c441b98387170a195c2de83f31ce60bea1f9c3b706e62e1432b85bd05020fcc0de82a304461e8a1f9c3b706e62e1432b85bd1ce50c4618883a587aa) (ReplayFast.packedGroup 6 0x16c3f84105820a041c11b414f93be059c138814e82f3135c30740a78786029a0b1c5771a5a10fc264848b085d05866658cdd05ca30aa09bc259026b0f7416240a784fa113202cc0e9014e01641a540e981ea03c46e680a700b2001c09a80e906e60174787864d112e1e1c2ee81c10cba20fa074c0e9113104d66e68a290fba289c43b805d0106126432682251d3500ee02c8007007604dc55a80ef026a0ee4563413781ea00ee053805900760d2a09ac05d0c96340409b403b81e2356c0038059014e2ad41b98a2d1e1e227200bc0a700b2001c00b80ef01e205e409a803b13b104d608f87dd042a1faa00bc0a700b2001c0b080f5026a0dcc01d801711050586053800700b22ad41b9889d02c2085c5164161939e0abc3e641359452085c4f740a7826a03bc053413582c2042402c8007113a137c55a813509ba02841eb83f50932192c13f863514aa389c68b4135826a340432584dd00b9058607a80a682770a5c2c68d87042504d677a8991166d029e0848059000e029c09a8161100e2ad41d5864d0bba04ec52d855d04e236ac2c98693160e12442a180b901221424221887a82c3029c02c800702c6201c1dd816102f3101452b41638212016400383f10b26137c1c080931916058c3e680850ffd058e040808313d904d605383f1026a03f40848059000e0fc42c981c109be0e040078e42826b029c0848059000e04d440087870f9a087c3f5816307660dfa0b1c7cd043e1fac2c981ff1a661eea09ac059000e0eec0b1817900ba192c3268d010bba0d3409a417994ae02fc44c41638776029c0848059000e164c55a805d0c9a177411781ff1a660bba090cc110211029e02c88071ab6001c02c8109156a0174053816302f22b1c32681210c9a340c4ab861f158505e60b180a700420422090c1d5024209b41ac41639ab6001c02c8ab502c3017432685dd03b1029e0538d96826f296c77a889c826b276477a822e814f03c46ad800700b204d402e864d1a06029c0ea813702c220243c3803703fe1eb40d687ba82c30754134805d0c9a177402c8485113e12641128e61155d04de1348d5b00ba193409b8485100a1e1c0db81ff0f7504de562889f036e07fc4d540a79ab6001c02c813500ba193468185dd045e07fc17781b7026e05841a689f5006e06b4053416180b2201a09bcd5b100e0d344f84135956e200409a80f1113104d61eb813681470dcc1ea82870a6e028c1c48b1c8213137408440a38692028c0f74109800e01640848ab9026a01743258d0102c2297c77a80ef1141058607a8134821304d402c8109070e03bc44e414586e6017432586351d8614cc6f5809b02f104d66e68059100e001c02c8135156a017432685dd0277398c556413785be2aa209ac059026a03c452d413580b204d41dd8806826b042402c8ac9070e2272084c00700b22ad2074c1091551023604680db062a0c34197408d8bb602342ef4099842e286204bc14d01c5023631980cd061501761e9843880b30264077809900ba01641db8007026a023404b83d306e60fd432586571a0216f477a88470a5e088c42e81b1106d025e04b83b712c622bc5758257066e3c4204bc27707a2163c1188d2d1aca144c2328096811b03441db80e907a60dcc1fa864b1a023bd411188370896023414b813681d3088c074413580ba01641db813b07a60dcc1fa864b0c9a34046818ef51d820edc1b983d307ea192c6808ef505420fc409a85a91a6608e442e413b80ba0a8402c800707e205140b085a91a6604ec4b14161800e016402e814512c604ec14d84870809051657888af04b60f5c0b081aa82772bc412389ba826b0dcc1e983f50446192c6808ef5037e20da074c1bd1215026604c80e900ba01641db80070f62206c1e9837307ea192c32b8d010c6a16f477a852f0f221f0c5ce8d4d013604d204cc05d013203a402c800702760eac32685dd1cc6351c4ad413b876e04ec34889631a8e016c2f0862b15d60cdc0b18232827702fc457409981d201741508059076e001c1f8809910360f4c1b983f50c9a195c68185bd028a04ec0dc8b70828b14bc3d8409981320a7418383d3075619342ee8d47076e25cc159848708b502661db809910360f4c1b983f50c9619346808d031dea0d7204cc0bf0132152c1d54099817e0264196884082773b743d240e980ba0164003813b076e07dc1e9822b066e03a4069829d028a09cc3e18145076e0dcc1e983f5058319342ee852084e7088c161821f043609643f287d5026e1e82115c1f7076e0dcc1e983f50c96340477a81c3117a034c14e821f0446086c48b8a0d026e29120fbc1af137609f440d86b301062b420d5c1c315d504de13a81d51c3204da09dc05d00b2001c0d5813b03ee0edc1e9837307ea193431885dd0c960a841f885a91a6609cc3e2822b136509ce1db8aff066e0b0c12c882a83ef20740d789bd04fa1acc0418ad28277001c02c805d03560edc12d81f707a60dcc0b083f50c9619346808d031dea257410d851d04e604ec188814505822622188c1af10b509ce1db83d306e60fd4326864b0c62177412d8161043e1f4c11589f883ef001c02c805d035606bc0fb89b90f7e0cdc10c89ae83ef0edc6a086170bba340c139834f103106ae1db81ab06220f4c1b983f50c96340477a81f70042121c14b821b10fd07de0fb821f0fad)) (q (ReplayFast.packedGroup 6 0x1ec478588268077039401082a107e216a468d84d101de00941dc827d0076256c7858ada804b1ecc13e8973105605a41dd86b3004a0a8a01dc27d01061aca006c03b00a20a841f8800d00b101461388059079a39e406983ed021500ee01d805101de20b2028c05900a609f413683ed05fe36c423081c302e6360c67684f1064e05c4359844500f20b1c16780511c0500ee02981a301de016401d8201077209f41f68db109a218940e184c4807709f401d83d507da36c426885fb0d3609ec40941a380b209f40d1405381de014c02c8e6f0f62134413e852f0c2a33f42fd882c80cf0eec13e81690a5e1acc012c6150c2e182c03d85dd1b123b8c027802500cd014e13e805312ea00ec0d1c103034313447374103877618942fd80c71df9014e1dd827d01ca05a429786b30c2a185c30585dd1dc60094029807b00ce1344737805880cf06840d1810300cd06b61da89b283570ee41da89fc83170eec1da881082ff0eec46f415984ba0a240ac417b8ad605fa0bac27f02cf0f1c785415982d2127c2aa815903c205ec2b7415d879e00120acc55519b2078c6c5817e82270494089413b8276055c0ac8c3482ab19cc70f413b995e057460b4125824a0b8c0b0412585ba0ba41758c248227308c614407180e235e2004c11303820022089c009037a38b2033c041057e019a087ce050869007634a801c80c7167407e400980c6072400440639c5a071c004406180c601841d340bd82d2098c05e40ff98720c9c03685888013002457a40b58e7e341467c40b385fe3b32057c3e5021d02960ea8edb08fe171422c87648033098c6d1400d879a07d2004c00d01e20022009c29901a60fb45ce82ff03b201d2006c96b116e00240068013003202bc07a8a3f104238ec2f485ef0bba1a6c32e80a5042a2b9a057c0f5147e38ec2f485dd01662082009c009036a004a00cc00d15f5004e0048013001a006407a80af03d6177405a865b19fe062a05ac3cd016a19740bb8acc816b05dc40b40af801203d405740b38cba351c55540af8166208200cc009001a271c60d80f5104a12d456083cd0032176c32e8ad88033340459b817715d1004e3398009801229e2002c0051bd900364b58019002600342c983e7002203d469981c5015e02ce0d58abc815f1f8c10e879e801b00641c8801900260034148859304e20fac66b80ff0b12139c2ba84110991006650d8013801a09c40ea801301ea3c1c0e2800f036a3a643418175002b00540058124802700640048889022e053c009899714da1fc41448b370bd2177432e8a628033002452c84a10012004c3f8810704c6351c25a85e1132e181c0d880b311d9004e1f58009001a075414b827101a20f4400984ef036213b40aa85271bf1004e531827101a230540ea855b0026136c08681ad05f6129a009c889132e0a240b383eb052e29b459b82070bda14cc306858d0276139c00c8013016900b61e6855b015d00360068673005900363398009001a0f342ad87f1015f034413b8ded07d60bfc1538324801b00240068673129100360068009015e19cc4ef40af8ce6036452c84a1020e351c25a85e1132e181c0d8811311d90036410800901ea29e2004caf512d60024057800d03dd043e17f8dcb07620d0c08741ef9d5607bc74286170bba398c10d8a2e83eb08440b9c3ed02fa36c2006c00d079a02bc109855b029e0a7403a400d801a02be10980af157a0f340b9819d8baa0fb45ce82ff066202b433a8e8b1a6e0af40ce4173842602bc55e83cd03ea0fb417f8173066107d610983ef015e002455e80d31d4e09c460a80a98ab60f340698dd503aa09c414a8da70baa02a43338d371af207d210acdcb09a233dc56c421380121332108c271074107661b383b080eb0fb403a418b95f639044e1407581a60bfc6d38075076105de6e5817382fa1a1a0a7c3e7079a0bfc6d8815f06522e040c9818b06860844201411787d63a3a05cc4ad097a02e2004c96b0012045c07788b707a209dc07788bb1d0a18546808ded166e053c002851b1d2a2ba20a7c3d104ee37b4002827701de22ec74286151a022cdc67e8ded04ae2ba40a7857f19ee3a5429984d101363a2c3448611027224240a682211401045e057811701de226a08bc009015e2b04140825705420f74300821b058a185451589a71a022cdc0b98ab2801300246ff400d815e086c515400983b208541cc8277042608542a283e707a203442ad8009182a37541d88343022d002610a854509b60f9c13b8213052e0f44068855b001a002408bcb81022d00360688dd509220ec40bb800d0689085613f86011d3e1852109c0af157907de25e84ae83df086c3f140af95ea25ac057819b1042076607788b6815f0a8450d8af512d607640f782a10b4e087c13f830903363a1430a8d01166e02bc0b98820815f0a4c500881704e2075405741ef8542169c13f896b04ae3a1430a8d01166e053c16583851c7a07bc19a8ce083df2a7409a899e829f053c4db40af81a213b405741d995ea1c7c4b5827701a2087c13f84a11d0a185430b8d010c0a2cdc5058c1502ce3a5c0888ae709b6043443d414f95d204d457240b38166156c089814f030506fe1e2822c825704ac11b41b7852e350c6f584630b1906b6273810d0326062c114416f82de325a0d5c4b5138505ae17e84d3092e05ac24441079292) (q (ReplayFast.packedGroup 6 0xe4446040ab84de37b202ecea300b100de008800f001a02ac01b817700ba07fc1dc83b5044606f4483405d8252017432686570c6216f4111826d1a82086c4538839023621fa0bbced9063500de01b80aa82cb29947208a6a82bb222c442813d112102ae0068011001e0574055404585120d540ff80a107122d142998deb008a350a0aec011001e0d5475b828907a607fc0508b37071217ac2db835681570d541e98eb7111a211c452827d0839027e249864a802302ac0e480ab0382004201bcb2500b10046006800f0156004445783d700b2027c0ae82b904d200dc173803707763b4c13181690512033c2aa861f0d0a1a3434782370c0e16ec0e687371c96037201bc3d7006e0bd4576403787760f5c1fa864d0bba340c01b840682bb0f3404f83bb07ae05746d283f51e1e192c51d828f03aa0dfc17b8af282bb0f341bf83bb07e22bcc21a84f6813f03d440d40918c0e0062021cd0301cd00460ae80ab0392003c07a82690022010c1dc80910596106416c84d701ce38741bb837b0ff6094404f8a208123010c1dc80070022372c16584d11b060b540be842d09e212441dc856307e23c3c01783850b4211f46778ce1179a33ac15584fb1491010e008800700860ddc1bd80e905962a52021c00701ea0f5c0748dcb0b2e13441fa842d0c9a20bc0e0804280230a240b2853b000e03d41f280110b2e0f5c1fa81850c9a026c1658d03049e07041eb8f0f01220b7c6fd8939093e28c2048c7df0f52291404887da82cb14ec0b241718b6a2b7a0b2c00701ea0f9400885970512061404d824f03820f5c2cb83f50c9a17747878a35128219743f3415d81560034003815d0b3a03d460888c311821e441ea82df1149057645e814702ba2304452821906720ac20aec0f50f21054627b88c2828f03a4003414582d2067a09fc3bb076a1e2209ec3b509ed04a61dc83b5114d048624f826502f1042e1dd83b5101d03a61e6814f02ed02ae006800f1b2e09bc05580591c1e37b40b780c1829a02e616784c0815702e40558a711d6e0a241eb8ad1076a166412b8962817322bc055c26f02ba001a048c375077200dc19c847681173ae40db405387760ed43de404d8b3a0482007c00f130100161e782770009005e24a8e36801f003400780168093385c2f3400f81ea21743e183bb001e272c27183d71e1e0fd44c5804d0c95003e27180e901ea1f0c1dd885d07ae09a41f88f0f07ea003c4c5864d04a22722007c0f504d20f342c985f90352354c0078381192a028404f898701721a0a012c3b9035900760608448802f003402c8999003a138c42e80171391007600e8999164a02ac138872b1cf212dc1e680d11bda354419481ed02520c0c180804909f212bc14f81c708f604f427088d6803b00744cc8223037a235a00ec01d07e216a4271899910ba00944e58517139100964d8827f07ae0ed40f38f0f0932195c2de80251a6226ea00ec059079a0d4c1f880fd07e20f340298211095a09c42d38577012237b44cc885d07ae022c707801d0b6a26c200ec64b0cae340467e85bd07f23bd435a809b004a007429985470afe26fa00ecdeb041e090c09e801c80a72664029885c81ff0ed4298405380a626c2055c85d017e1f0a029c3b504fe0f5c2da84990cae02ac2de80528157192c32b8d010b7a1ad41fc820d0049014e3008920804b180448f401787721cb2006c0f1002e00344cc401781e2005c00689e280430ed44ed4017802e003407780f1053a0fc402c80211b4e026c75f8d9b00a6009407f80ed0b5214cc0a38cbd021606f461981510155042e085813f07a60eac693835a80a70a74029413f94e6251c5308e470c3d042e3fb87ab0fda1fbc01b8639084103fe3f98a8114de391453240ab8f3623a44758e4511e502a623885b480eb370c1544017801a005c07880ef0fe9019e1dc814480a319ec4134049875a39ea021c5dd1a06010c571865d12ed010e1dd826705be15a44af849f15b9005e084800d049a0a2c1dd80f11cde134475f8624801b003400b80430776003400b804912fe0eac31d8528809317542a0404381de1ed201dc58f0085005e006803b002d010e68d8b0708be0a740e78573096e03fa01dc0ef001a1f54021803b029e0964028403b8092010c00688f50076019c06c827d1a821acc30d820906a1019e13e8a071da60f4c0bf403b8596175406c827d04aa02ac6a086b30c3607ec309803a8087010c024c00d0479010e084827d008609641dd800d07da36c426881031412017431d84aa8087010c1e68ea302ed010e1f480d904fa003415080e507e20b2c6d88eef09a2019c02481c30b4a05cc19381bd0d66010c15d80b0809324b449a893707aa0b7a006c05901de00343e1800d009226ec16083aa80930034024829d05420fc4029c14f1d0e03b2024ce6f059617542688c2f077613d43128164804b0f3413883ef053a15740698db100ea043460a8cab015100360068059004a2c9402c80ef1dae09f4024805110360f4c1b9818b0b31014613e86b30546186c309808307562b42024c14f004b00941368021053a157413e82a101a60fc407785a91a362c1c22f804900a204fc12485870a3a10240f9405181de0ebc105827d0d66020c1b2404984fa20ac359808315bd00ee1bd8048804b008415083f10b52346c268827d01ca03bc01283b90076) (ReplayFast.packedGroup 6 0x20a2035c81900d62032036c38701421564085404d804600b44178011005a1f6402c80df03fe087c40f87f9009a03a2019c4b70eee09dc2278e79012a00cc20b868100fe01b411f4023829a053c008802302ca016475184bb07ca124c30a852f043e24d20b2c03b00b200447518304804700ec02c80f502ca0f5c02c8ea307ca29a4249802282cb3a8c539414f81ea0f5c0088059029e05940b8821f02ee001450741778022016433d869b0c2616d407489fc82e3087c4fb8a03076a055a0b2c0f5029e016409e8005150229a476c815786ee13da09ec3f114de298411d813c829f053c1c3821f01420ed470e84d713f1053e01683871c160ed42f7869b02c90536008814d00b200b40a7821f1412001450a414f80b203d40168a89000a29d20a6c0f5005a053c10f814d13fd053e0168a6b029b0ed40ff412f809a1e4a091c8c501ae22a204fc5b507ca027a08bc9cd01ae26d206fc02d0776048a05fc00f1336035c4c9405181020102016c003017e00b401d80510436281471789d2817f014406f89e2805b045c0288011001a21bc028800f025e004401680df07e216a405f805904fa014410d87d5079e38dc5c08495018a17d44ea402d825e004405f805900a200b43ea412f80a2037c00889e281a31fdc06b87ec80e70ed4210834106de0c8a028c21f00a2016409780df0fea047c0a78a7080a304bc02c83cd01a209dc6f6805903be34dc0398050825f053406f812e829b087c06b8a6701bf037c08bc11700b104761dd81fe81bf037c1c8805881bf004407a80df001a1f54508886f13f60f5c16f40df81be047407a814b81ae204206fc11d01e237942ee864d046a09841dc83f10296041406f88a48297020402088a4823b04740788de50bba193446083d702e1037e1eb855281b3177406f406f842e287a032c21f001900ee1e9837300ca0364001814d0076055c1dc83f50c9a340c0a580f500de218c24c82250816159a037c06501b20dcc1e9815707720fd43268d030c963404001825b1dea01bc434414b8296019406c815707720534001817703fe06e400741779822218a0abc14d007601940018a1082a31e0c16f8868829b01940018a1300ca0364001814d076a27ea0a6c003070e21ba0a5c06501b2000c3ea80bf10dd036602c80d900cb052c03283b901de03d410f888d03fe06e44cc414b8392052a09cc11f0272047c1c387908297019408f841f028b087c3f640dd899e0e0424d403b80b2167401d80dc8273087c3fc4065823e0194026811d81ea20aa032c11d00ca04ba099c21f151104be10f8a8480cb016425b8777094e0ad428e8065024904a610f8a6a824b087c533411d823e0472091c3b51029047610f87f48237005c1d140dd80b20fc406e80fc80cb0dbc03240a584d2029208cc2830289043e1e08e5e820b3adc087410386da0492014c029081100460ef80108113097c1da808900830f5c02083f481d7299c15b8a5281c7129409140dd84ee1caa037c4470acd00e63258d011d2a19342ee83bb04c600e477f805500de340406780018aae0a34082800081b3386c00640cb900e191c3d840b7951229d41b78118815b29ac7508a74814704743384047808e39f2000ce95000237f2033c4e902ae18bc6584065876a10841a08c668007000c0ef81af0021000e00181df0372004200fce631149001e29d8eb68007016403281df00223a34184800307e2019c0da80fd01b209bc7078ded029a04e40d8801f070a29742418ce11866001c1768cea803f0fc416d82d307023adc003cc5918da30cc003801e80cf019400183f100ce0e0475b80b71c85019e0ef80111d1a0fc4001806701fa09bc6f682d70299019e0ef81b5002101960ef8011022e0fc40ef8011036a169a027c40d081e07da023c02903e50116140810280833a6c326400380b2000c0ef8e1b0021001e0588dcf0295000e02c800703be004469981df0022000c5ce403984c60eec06e4003800e000c1aa80e501a6077c008819707e20e0475b8bd118da03ac02080ad19223a3462c8ce1186604bc027803900ca174c6958e6f00260e5c1e6867501460af41934041800e000c1aa80eb1d6e0fc41c080e503be00440cb854d1d52010201bc55b006d001e02c81df00220fc40788e910b4d000e078805903be004470d8059008a001c0ef8011035e019c1f885a90612039406981971d0231b462c8bd119c22e7407580471cde004c0018675072e174c2e882db1a5618b419e80a319de0c9c27d82f319d5028e5e8831f0332334c2188cea80cf01146c7800787e216a40ef8011053203940cb80071ce2175474680cb06c606c41b48d290082297475d82d1057a02c46ca8326808331b462c8cf3197a06cc027804108aa364c099404580b2156c0ef8011006f0f34009c19d002500460088037001e003402240518aba0fac63a404580b20dcc0338289166e07fc2f7869b01460a3c02283b5077609a4071859d072203d4028881481c70ecc07185968147019c0ff83b5077201641aa80b70146167456f40a385122cdc2f7869b03fe0ed41dc80a106e60d541f88381192a2b7c2c98adb1c822b82033c0590236167409480a3051e23044528067118504a6608811b82360dcc07a813f02a222f2051c1291152028c43c41298842192c67e83f71185046e08d80f5114a39143c8411b80b2)))) (q (q (ReplayFast.packedGroup 6 0x27fa008c00f005a001c00681af126e098c1dd8041010627fa007c007000a1f52003c007001e0f54008803a801f00840078013006603c401140338066035c10b802d146d004e010800f00b20034016855b079a085c00988808043008401d83d7019e00340cb83bb04be01041fa808700fa192c326800101b100ee0078005042e1f92010c00f00420eec12f80508043001401682170fd1003e00783d500220082000cd0100010086024803b001e0f54002859700420fd201dc03b009306d400640438092016201dc03b001a01345d98042809b00146cb4043800a206a01dc00f0076010c07880050f21010e002818b070d00ee02c83cd001a0674002802d0272087c254400f808600ec12f83bb001a0204020802301e22ecc10f800e808700ec02c83cd001a097c1dd802d1bca02042ee80410c9a0fd40218bb31185010e02c802d033a22ca01dc02d000a20b2019c02d02650086002804c80230eec23783f4800b0044001800506e60ddc1bd89f7002f0b2c4f4400581ea000c0088005006602ec0d58017065600cc00b8011000603bc0104033835e0032002c02d021203bc00681af002e00440018021050200cc01d83b510d23a1430a80051a023bd44fb403b802e095c1954033805a0424077800d035e0044001883d125a0ed41c38005125d00860168873013a03fc4ff401781ea0044001802113ca00b44f38109001a276c1bb81af0176005a010c0f50022000c010800301ea0044016810901de218c4f38387000a2772011c02d0245004610f80f51d7e008c1308011026212540168e370211008e011803b00de00b4084800304ee39e4021802d021200cc04c403b80a600340168109004600ec2728a72808714740218a6680a7008c008803b01de00b408484b704ee000c19380331bda34fc530888703b6014a011c05d004600b40848099000a01ba02ec0ef004600b4084805d111e0014443405d800600b40848ebf07e2169c008805d01ba3b64024405d802200b41f885a70212000c6528cb30d02105c25e805f03ba299c029c00d05260f5422085b4804703bc0928011076a0ea2008c0f50022035c0168a6a802300b408483cf01ea2a2422780ef00f2371c0028d3714ea0ad41b98a6b076a16d462380ac801f00b453580b713cd003600780f1005a04240118011001e003475180628047003c0788023002200b4084800f07da0034069805302e60174031c21f017d0176016810905fe156c1e683b1067e009405989af132a1efc15a83770409014e008800f001a047c10f87b8809b19342ee8de5043e0342008c00f01e200b4084801105160f54007800d004639bc26885fb0d2e1a6c2ee86131bca16d40a24011801e03c4007800d009a0042021c08500e5004600780f1005a0424007800d01a6004401180df0086379404085df0c66087c5448a6b14ea156c1e6837707d23a8c0b98392808700b4084881f105e009675180e8804703bc0074011805a003c006811f01de01943fc400f805a008c008800f10c20f5402187811bca177432680248087008c008800f01ea087c42840258b6a2152008c02507aa008c008804300a6054406b88a480a7016407a805310d2218c1bb825b002f005c098405381ea035c10f888480870094011801100b2010c09f805300ba21c4434837709ee3a8c436405d87aa379410f85db0bba33f4326867b0b6a228c442859d114d014e09f87830f120ddc10f84f70f0a04bc3c74043804a008c008805901ea010c438886910c60ed41bb84f710da00cc0b2404380b203d40218005043e223a021c043043e221a021c02d00760dcc10f815c804b008c01688c28047008c021802500b20ee41468499001e035c13089af01ce1774681834d0ad2005c3de40258086008c00780250776097c08f8de501021774020837701ce26ba012c02300860a3402e805900c60ed40298025000a26ba031c28d00ba016403187bd0f7e0ddc0244063801e016407a8063000a087c4cd4063801e087c4ca405d801e126410f83b500a603d44c940438046003c0168117004600b40078059164a249c12e80430f8e0eec0408ed50081010e016800f01ea087c4ce40238022008c02183d705be27ec1eb83b904ce0a240408dad01860102021c05d0046004403183b9070e0f5c02c804302961f3c04f87d0808701641dc856301ea38dc25d8495008602ec098856906ee2f0c4ed404387720e1c13080d7043e15a40218a6080c7008c02e801100d60ee403187d302ae1f3a031c3b9070e03d4031825b13c2055c4ed406b81ae09841dc83871022018e02c83b901ea38dc24a85691a062f0c073813c80bb008c02e83d705be00b4570405d80460a24008802d00ba1f6406b881480bb016407a8e37092a01341dc802d0746279a026c02d01ae04a2011c023009a01740358011007601641eb806300da281c04f89fc80db0eec12f8de5010201042ee80e71da501ae1dd8011023a01b403580e70bba0d344fe8157141d01b602c801101d201ae1dd835100d627dc0ab8a0280d70eec12f8de50082176c1bb8cfd19f22b3a02ec04d002201ac016805d00d901ae008811d005a01ac0a3806d942a2b8c1bb808880d700b45048ad51e060222026c023009a01b4035406380b20fc4031406d80b200ec1eb805d1026027c40e406b809a008c144806d00d6051c409859702ae) (q (ReplayFast.packedGroup 6 0x56c1874001802206bc0de802301e60004018803d044600d201fc4fd062e140201ac259007e00d415186170bba398c4834035878e087c0fe88db006a384a01fc27d007d00f601180f7037a1e8401180f70382088c3fa4031838600c201ac07904da34241d1851d03f100c60de81c1006100060e081bd03860004018c0310446245a018c02911dd000600881bd0382000452d822311f90006011803101e603dc0de81af006a00f4000859110ba09fc0fe89c880030004111879680030c3c0668259037e0a8c02b86150c2e1774731869d00f6215400089b4807b070401a81af133100d6011803107fe06340c3818f002203cc07b81c3037a06bc0e0803500862a1424e802b0b46152435480e10079010e12081270ca60c6406380c91812302c18a8bf8806b00d4021805f844620da021c42704461e8409b891c806b088c01e4031804603cc0c681c1031e00c400881bd035e00d401ec8fd11e2246c24e83c306d60e8a01ac02301e606340e0818f0062004407b8223150a299c3fa802d806a296a014c22314fd004601183c901ee070c0de81af038234d469c8d11170206240c78191096205f40c985cb07c2004406a8d79049614f40f8826a8023118400883c9063e0d0c28c8253034e10041788382804706f40e08023005a010c01e81c11bde000c13682cd00be0a74014818900e900a60e08def008600f4167816f0006017c14e8029064203bc1368327032a01c40c0405f807a06bc0de8e6f0286070400481c30b4a05cc19382bb0162017a021c03d000609b40e181af038204943a380fd1cde1184021817308ea13c2021c03d0382000c09280fd00120a74190866d01d900f601181c3037a06bc0e08009005a03bc01e8223011201fc031806504fa05b424e813c807b02cc05f807d017603a401ac49d071500b606b82230109008e00181c101ca03f40b7826d0012070c2d480231c1e03046f64023804600b432981bd00ce017a016c1c3037a0aea011c023005a366c17c402d80460b6c09181c10012070c0de81af08d616a40168035044602cc05f8051008202ec0eb84d7093a19bc27e40358102022403f806300da096c09a402d818a34c421e8437020a0e04656831919c2334c0848c588047000c0e080e501fa00240e181bd024a00d401185a9090600f2011c0b7005a010c011825b0155049670784c0824707040de8130823f034c47841099a92047a075c3dd1a410386111821d1439034e111821b11cd00fe13f8830805300fc01440ab89b207a2054ca7f01d60cd466540a78796091202ec0f300ba0296150804c813b03c4026405d81e202da02cc60d044d0156004809c806f06d401b405384c603840c14037838a0a9415681c10252015401b80f50392000c004805900a602940888cf51cca01741938e751696162c24683950649029602981290012048c24f8089014e04ec64e845d014a0502053c009014e066466b40a780ce022202ac0550392014c24f80090245015602a81c900a5015607a81c1001203c402c81290246049409c82630c3e17f40dd868500aa01ec000406f85fe0f840be8330809b04bc0e38049015a04bc0048117037a023402680d304fe3c2c1df80e6809b012410f80a9027e01e403781b1009901be004811704fa029c7858109078e02ac037413f8012045c02481bd011a127c0dd80ef00dd03e608b806f1776039a068c04501ba034407c80d8827b0e8c03f400380060552004c0030011041e00181068273000c2b241338006200a098c00311c904be0018e2c8253000c491412580062162091c0031389047e001833a823b000c3ba411780062be2089c003157d042e00188228213000c55e41038006290207fc003148503a60018a6281cf000c56b40df800629b206ec0030f190366001889a81af000c44440d3800622da068c003116902fe0018a7a8177000c52c40b780062942059c00314ed02b60018a788153000c505409f800624f204ec00312d902660018842812b000c4aa409380062522046c00312d5022600188d4810f000c4654085800620d2040c00311d901fe001891280fb000c3f8407380062092037c003104101b6001891480d7000c3cf4065800623e2031c003121d017e001891080bb000c4d3405980061f02029c003138101460018996809b000c4e1404980062bd2022c0031171010e0018a9a8083000c53e403b80062b0201cc00315f900de00189c68067000c4b7402d80062a5a011c003151500860018a98802f1654698401381060f041b8834107b6033c04640118abe158402f400f83ae1852006c0cf02b1001e0898103000e05841708cce800f0bb47724005893e12744a14003800600140dc800c800b0014078800f00260f5400882670152001402c80071cde134402289da802700140788007001e00440068005005a279c0098a0917661202009c02d1c8a27fa008c00501e20044002800f00b2001c00989e503420112009c00500b200dc0064011801a001402c8007005a00dc50a4005800e00444368013001e001c00283f1059621a404988650986020c19c8d9b1905004e0078007001a06bc41e826310d60eac32685dd1cc221a2008c013000e00441bb837b002d00460088013001e0eec0214013801e0eec008838707aa001c0068197035e24bc01c85b513ed0046003802d10e6001c016801106ee) (ReplayFast.packedGroup 6 0x185c6818023002234640188ac2802300ec4b8400b801625c2006c009002a000400188f114fe25340d88999001a004400bc1b1002d003600a8a7f002a266400e89e300fa2234000894d003229c400680251509007600a800300022534008ca5b096a004200bc003000200740158026801300540e388f1002a071c04081b90006006403e8001106e233c46b890b002e002448e401f9a2202ec69a401d803a000a00cc01500fa00dc44680190f220004423803903620dac74286170bba007a01cc07d002a017c4464037802a00dc01c8a8500321fd40418a6706822eec05085da807300dc00a80030022000400a894d04c600e45338e610bb6177c68086330cb6043c543851d014d00e600a89e314ce0f042a484670362266201bcef51a02185401c80368077255c29a8972806f00040018601006d00e677a8d010c2a09646e0403781ee1ec2009c013000500d653f894d0942296a019c0b701663342018c957158e059c4034005802a000454280051296127c0718ac28057000c00e80ab1a69009e1e48d111702057c263401387c2004a00ec06f1a21006607b8002802b03ec00140139b621414688400f97fa2ffc1898c030a1630040a985cb17f5002e68c88268013003c2974003814a0004046800100160024015813300920274001801301ce00540898045150a0ef40da81c5006e00fc0b4826903aa016c00c8053008e01e41f5808a802b005401b80ac802b00040058009005604cc07383bf04ca15a4346860700920274001801303aa065c39b8cc30222009c03381c504d200c403b8035002a0a24304801d00ba134426d8d84804f027401380f501ad009e001826f0002002c004802b0266039c1df82650ad21a3430380490e6e044434586330026048407a81d5008201a40f9802703e100ae0e4804c8027004c026402780f214746df80de8027002c07380090002071401b81c9009204cc04e8031051200ac0098055012a021c04f8033025a135c67c80eb00b21a62009c03900260efc090803a802700e4132816900260a2406783bd008e0484323838f0c9201b408e80ff00ea1a1430480270c1605ac11b84d5008500e6081807f016a00e2023c6030c0e33f43468cf90c8e00e2018c04901ea034406c80dd01320244346402b8002023401b80e70002002400581b5038a07240248133099600c41df800304ca15a434686070056019400c80f500d500ae01b816900920efc13285690d1a181c39b8111019e15541448685046e0734148802b04d2182426883eb1b52163400d8d67008d010e08c81d103a60182018c0570205002e018800b0092072405680510002039c00580490392071c0dc804304fa018c15186170bba398c02481c700f50146073800b009207240e381b9008609f41df811a8087022411180508017000400584f30085002e0058001017e039c00483bf0ad21a3c2dd80f880bb1a3c2dd868519fa017430484d71cc201ca02ec08519f201b2005c4f300060f3c00480011c6e2e04263800b091e1a5402e40bf84ce09943d840bb8a0a3602050c3db014218d41ab40b9812e299a010c46d004102de170802081670bac01040b185da0082055c10d014f029c004400b801602e2054c8af15d629c44b18af3068e206c4b1819b1569025e1bc8020811f023c0648c92800f001c17c802081270cd4010408f9852030c607408386e2299a040c0e1023d012e025802080fb03c4079804c80f7088c035405d84de025a010c081151a0084041895300ba225403d8aa700fa294c07b821b0ffa289410f8451044627ac4d1828511ed0206041895300ba225403d8aa700fa02045294083804203dc3fe807b154e017444a83dd00fa294c12c81af13460b140e18a9e80fb03ec010407b8042020c3fe807d0b2201ea03ec08300fa1ff2041c0f7004101f601080fb14a601f403dc07b154901f6150802100fa254c047810080fb0a84010807d153e0e34080407d804201f40418a8d096a02a2041c021010603dc3fe838300f6109c552407b8002254c03d8a9f01260cb454640938042020c1c183e280f7008402e889500f6024a054cd331345020e0108083012703ec52940838542008402e8a93112a00044a98081154e020c55285911a620402041c081154e09fc01083bf1e162a7c1f1859506c1020613f802104ae105203ec0f70ff901ee13f825b054605d430b8d030a6a37ec0f28950803b0754147801c80ef09a41cf4075822a147c251817a80e3166c2124067820e02ea031c25b04ca024a02bc21d00fd010e046849f009100fe07a810a807b00f401f88d111fd00fe24f849d118d00f656188cd094a246201ac07f010e01ac19680648063002408b402d8002072a011c0cb1055004e2ab85550071004607b87f4800307040088031007a00040098a85005a00040e08a668027008c000803d0062004407981c3037a06bc0e0899904ea23c401a8591007e090424a888d14b6299c543855707ba106c009833500ee29c201fc51d007e020c533403f911a296c5338a8705120f1426b8cf904061a5c34c8a710bba16e416580db007e11b4529403591e209d41e585770a3a00d44468a5b14ce29c414483c50dd500d61e583df08020df41648a5b0906294c23680a8800300f401180f3037a06bc0008223106e00d402180d3011e2472021c2590546003c069403584f2))) (q (ReplayFast.packedGroup 4 0x5a012c2230011008e0498cde802f3a74051800680270054009400f802e0054007801380520022007c013002e000c1be8015000200242968149009600a411185af0372296c4a680f7001e016c3fa4017802a13cc00b84f300060df40d884830012000c1be83ff004900360068022804b012c0108c36804713cc00ec015002f00b4008c149001100362798015059600bc00181b10906002402580211642296c1e4800b970202ba004c01900fa0054000800d001206c40408549106e233c485829303aa180430a82f7123a151426d81a51a850026006821f0012006403e80150002000c1b5800b080a2834135893310de26040b480cf04ae180430a8cfd0c1633e45098d310b220a5c2a284db142213442aa812a80170024006821b003201f40008003001626ec4578aeb12c628f412b80111b82185467e8cf915e61644578817501ee206a008c07d003222bc000896315d6005400180f7103602a425a8175018a2ad40278af08017000c03e836b002a00b40008017001603dc008800307c200041e5827102c5002e00a802d002e000c1f0807d06d6000407b83ff1dae0b2c15186150c3233f42dc8011084e0074011800b0126023c04d8367004a2f7c42e402589ae156427f8846804725d468c882c803b22744d48ac319f22b22008ced70546) (q (ReplayFast.packedGroup 3 0xf7c00281b9038e000400584010a1a143c0038cf50b96006c004400b801e000c00283fd00161414239400b801e002c66f8c31059602c40198d4b19d1002e001800501ee06e400a8001004a002c165809680171fb452a8945017a264a002c00f000a0b2c0038011090500161658001003a06c4005800d00260014111803c802700740d880010016003426580130012008402582bb18690036001800107920bfc00f83248017000c00683cb0ab6004c00a8009029200b41658149009600842418b210015003600680250002005401a400d804a005c0068012802f00940078001002e004c0078015059602e401140178596) (ReplayFast.packedGroup 1 0x250032000400a8a708003000c007800500e20034003800f00060014038801500020094542894d094a296a003c00f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21290 : (runProg 6 (evenMask 217) (s21290,get4 s21290 0) p21290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s21290 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5159,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z1369 28),Z5638,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R Z2482 u104 104),(R (R Z6725 u68 68) u70 70),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3506⟩,⟨⟨(R u12 Z471 12),Z5257,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1557 29),Z5748,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2677,Z7253,Z2677,Z2677⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5397 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1905 109),(R (R Z5872 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2865 u24 24) u64 64),Z4298⟩,⟨⟨(R Z1118 u24 24),(R (R Z5518 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6426,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R Z3235 u64 64),Z5059⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5184 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5665 u106 106),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6840 u68 68) u104 104),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3633⟩,⟨⟨(R u12 Z519 12),Z5284,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1606,Z5784,Z1606,Z1606⟩,⟨Z2750,(R Z7523 u104 104),Z2750,Z2750⟩,Z4123⟩,⟨⟨Z926,Z5425,Z926,Z926⟩,⟨Z1967,(R Z6006 u68 68),Z1967,Z1967⟩,Z2965,Z4426⟩,⟨⟨(R Z1170 u24 24),Z5547,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2319 109),Z6556,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3311 u124 124),(R (R Z5085 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5216,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1489 93),Z5700,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2554 113),(R (R Z6896 u70 70) u71 71),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5310 u60 60) u124 124),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R (R Z1759 u97 97) u106 106),Z5810,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨Z2779,(R Z7622 u64 64),Z2779,Z2779⟩,Z4175⟩,⟨⟨Z984,Z5452,Z984,Z984⟩,⟨(R u45 Z2084 45),Z6193,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3042,Z4534⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5577,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u45 Z2336 45),Z6636,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3351,Z5110⟩⟩,⟨⟨⟨Z314,Z5234,Z314,Z314⟩,⟨(R u29 Z1507 29),(R Z5732 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z7039 u71 71),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3794⟩,⟨⟨Z696,Z5353,Z696,Z696⟩,⟨Z1831,(R (R (R Z5851 u60 60) u106 106) u124 124),Z1831,Z1831⟩,⟨(R u103 Z2819 103),(R (R Z7802 u64 64) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4231⟩,⟨⟨(R u88 Z1022 88),Z5495,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u99 Z2223 99),Z6284,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4651 u106 106)⟩,⟨⟨(R u28 Z1309 28),Z5604,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6676,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3455,Z5132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5163,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1407 u92 92),Z5642,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2502 49),(R Z6754 u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3533⟩,⟨⟨Z478,Z5263,Z478,Z478⟩,⟨(R u29 Z1567 29),Z5752,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2705,Z7274,Z2705,Z2705⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5403,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1924,(R Z5964 u68 68),Z1924,Z1924⟩,(R u88 Z2875 88),Z4314⟩,⟨⟨(R u88 Z1125 88),Z5528,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z2298 45),Z6436,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3260,(R Z5066 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5188,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1471 29),Z5674,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2525 49),(R (R Z6856 u68 68) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3672⟩,⟨⟨Z550,(R Z5297 u106 106),Z550,Z550⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5796 u106 106),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2762,(R Z7542 u104 104),Z2762,Z2762⟩,Z4138⟩,⟨⟨Z934,Z5432,Z934,Z934⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z6016 u68 68),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,(R (R Z2993 u106 106) u124 124),Z4470⟩,⟨⟨(R Z1200 u71 71),(R (R Z5556 u60 60) u124 124),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u109 Z2323 109),(R Z6568 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3316 u124 124),Z5090⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5220,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1493 93),Z5704,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2558 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5321,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z5815 u60 60) u124 124),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2783,(R Z7741 u104 104),Z2783,Z2783⟩,Z4186⟩,⟨⟨Z989,Z5459,Z989,Z989⟩,⟨Z2150,Z6220,Z2150,Z2150⟩,(R Z3046 u124 124),(R (R Z4543 u60 60) u124 124)⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),(R (R Z5584 u60 60) u124 124),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u109 Z2357 109),Z6648,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3359,Z5116⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R Z5240 u106 106),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1527 93),(R Z5736 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z7094 u64 64) u71 71),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3801⟩,⟨⟨(R Z748 u16 16),(R Z5366 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1835,Z5856,Z1835,Z1835⟩,⟨(R u103 Z2829 103),Z7818,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4247⟩,⟨⟨(R u29 Z1044 29),Z5499,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z2235 99),Z6352,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R Z3182 u64 64),(R Z4667 u106 106)⟩,⟨⟨(R u28 Z1323 28),(R Z5610 u106 106),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2421 109),Z6683,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3462,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5175 u60 60) u106 106) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1411 u92 92),(R (R Z5650 u60 60) u124 124),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2508 113),(R Z6793 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3596⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5267,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1583 93),(R Z5770 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2720 113),(R Z7312 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3879⟩,⟨⟨Z883,(R (R Z5409 u60 60) u124 124),Z883,Z883⟩,⟨Z1931,(R Z5978 u68 68),Z1931,Z1931⟩,(R u49 Z2895 49),Z4354⟩,⟨⟨(R u88 Z1136 88),Z5533,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u45 Z2306 45),(R Z6448 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3293,(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5194,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1475 29),(R Z5689 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2530 49),(R Z6864 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3708⟩,⟨⟨Z557,Z5301,Z557,Z557⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5801 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2770,(R Z7556 u64 64),Z2770,Z2770⟩,Z4151⟩,⟨⟨Z960,Z5439,Z960,Z960⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R Z6028 u64 64) u68 68),(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,(R (R Z2998 u106 106) u124 124),(R (R Z4503 u60 60) u124 124)⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R (R Z5569 u60 60) u106 106) u124 124),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u109 Z2328 109),(R Z6608 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3321,(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5224,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1498 93),Z5712,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2579 49),(R (R Z7000 u64 64) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3761⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5325,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u99 Z1799 99),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2787,Z7749,Z2787,Z2787⟩,Z4203⟩,⟨⟨(R u28 Z997 28),Z5464,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2158,Z6244,Z2158,Z2158⟩,(R Z3050 u124 124),(R (R Z4579 u60 60) u124 124)⟩,⟨⟨(R u29 Z1266 29),Z5594,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2365 109),(R Z6652 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3382,Z5121⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5245,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1533 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2650 u60 60),(R (R Z7166 u64 64) u71 71),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3827⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5370 u60 60) u124 124),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u99 Z1846 99),(R (R Z5860 u60 60) u124 124),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2835,(R Z7831 u64 64),Z2835,Z2835⟩,Z4262⟩,⟨⟨(R u93 Z1077 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u12 Z2246 12),Z6382,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3199,Z4687⟩,⟨⟨(R Z1354 u92 92),Z5621,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2435,Z6696,Z2435,Z2435⟩,Z3467,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5179,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z1418 28),Z5657,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u113 Z2514 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3617⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5279,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1593 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2743,(R Z7493 u104 104),Z2743,Z2743⟩,Z3884⟩,⟨⟨Z907,Z5413,Z907,Z907⟩,⟨Z1943,(R (R Z6000 u68 68) u104 104),Z1943,Z1943⟩,(R u113 Z2939 113),Z4386⟩,⟨⟨Z1160,(R (R Z5539 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u109 Z2315 109),Z6544,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3300,Z5075⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5206,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1484 93),Z5693,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2550 113),(R Z6876 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3719⟩,⟨⟨(R Z562 u76 76),Z5305,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1735,Z5806,Z1735,Z1735⟩,⟨Z2775,(R Z7608 u104 104),Z2775,Z2775⟩,Z4167⟩,⟨⟨Z979,(R Z5447 u106 106),Z979,Z979⟩,⟨Z2047,(R Z6084 u70 70),Z2047,Z2047⟩,(R Z3023 u60 60),Z4518⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5573,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u45 Z2332 45),(R (R Z6626 u64 64) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3335,Z5104⟩⟩,⟨⟨⟨Z266,Z5230,Z266,Z266⟩,⟨(R u29 Z1503 29),Z5720,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2603 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3767⟩,⟨⟨Z671,Z5339,Z671,Z671⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5846 u106 106),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2802,Z7761,Z2802,Z2802⟩,Z4211⟩,⟨⟨(R u28 Z1004 28),(R Z5488 u106 106),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2212,Z6272,Z2212,Z2212⟩,(R u45 (R u29 Z3125 29) 45),Z4606⟩,⟨⟨(R u93 Z1287 93),Z5599,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2394 45),Z6668,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3434,Z5126⟩⟩,⟨⟨⟨Z459,(R Z5251 u106 106),Z459,Z459⟩,⟨Z1553,(R (R Z5744 u60 60) u124 124),Z1553,Z1553⟩,⟨(R Z2654 u60 60),(R Z7219 u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3850⟩,⟨⟨(R u80 Z819 80),Z5385,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5866 u60 60) u124 124),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2846,Z7846,Z2846,Z2846⟩,Z4278⟩,⟨⟨Z1095,Z5509,Z1095,Z1095⟩,⟨(R u12 Z2257 12),(R Z6400 u64 64),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3208,(R (R Z4723 u60 60) u124 124)⟩,⟨⟨Z1358,(R Z5634 u106 106),Z1358,Z1358⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6714 u68 68) u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3498,Z5147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5160,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u28 Z1370 28),Z5639,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u49 Z2490 49),(R (R Z6726 u68 68) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3527⟩,⟨⟨(R u12 Z472 12),Z5259,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1564 29),Z5749,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2679 u124 124),(R Z7265 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5398 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1906 109),(R (R Z5956 u68 68) u70 70),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2867,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R Z1119 u24 24),Z5520,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6428,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3242,Z5060⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5185,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5668,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨Z2522,(R Z6841 u68 68),Z2522,Z2522⟩,Z3635⟩,⟨⟨(R u12 Z522 12),(R Z5294 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5785,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2752,(R Z7530 u64 64),Z2752,Z2752⟩,Z4126⟩,⟨⟨Z927,Z5426,Z927,Z927⟩,⟨(R Z1971 u104 104),(R Z6008 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2970 u60 60),(R Z4442 u106 106)⟩,⟨⟨(R Z1172 u24 24),(R (R Z5548 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2320 109),Z6564,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3312 u124 124),Z5086⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5217,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1490 93),Z5701,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2555 113),(R Z6904 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3737⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5311 u60 60) u124 124),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z5811 u60 60) u124 124),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2780,Z7625,Z2780,Z2780⟩,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z985,Z5455,Z985,Z985⟩,⟨(R u109 Z2121 109),Z6208,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3043,Z4535⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5578 u60 60) u124 124),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u45 Z2337 45),Z6638,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3352,(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨Z317,Z5236,Z317,Z317⟩,⟨(R u29 Z1508 29),(R Z5733 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2614 113),(R Z7046 u71 71),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3795⟩,⟨⟨(R Z722 u70 70),Z5354,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1832,(R Z5852 u106 106),Z1832,Z1832⟩,⟨(R u103 Z2821 103),(R (R Z7807 u64 64) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z4234⟩,⟨⟨(R u88 Z1028 88),(R (R Z5496 u60 60) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u99 Z2224 99),Z6288,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3158,(R Z4655 u106 106)⟩,⟨⟨(R u28 Z1311 28),(R (R Z5605 u60 60) u124 124),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u109 Z2411 109),Z6680,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3456,Z5133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5164,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1408 u92 92),(R (R Z5644 u60 60) u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2505 49),(R (R Z6756 u68 68) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3536⟩,⟨⟨Z491,Z5264,Z491,Z491⟩,⟨(R u29 Z1568 29),Z5756,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2708 113),(R Z7277 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5405 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1925,(R Z5968 u68 68),Z1925,Z1925⟩,(R u88 Z2879 88),Z4326⟩,⟨⟨Z1128,(R (R Z5529 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u45 Z2299 45),Z6440,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3261,Z5067⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5190 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1472 29),Z5675,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2526 49),(R (R Z6857 u68 68) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3675⟩,⟨⟨Z551,Z5298,Z551,Z551⟩,⟨(R u88 Z1647 88),(R Z5797 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2763,(R Z7544 u104 104),Z2763,Z2763⟩,Z4143⟩,⟨⟨Z936,Z5434,Z936,Z936⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6020 u68 68),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,(R Z2994 u124 124),Z4494⟩,⟨⟨(R u88 Z1228 88),Z5557,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z2324 109),(R Z6601 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317,Z5091⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5221,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1494 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2575,(R Z6966 u70 70),Z2575,Z2575⟩,Z3758⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5322,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5816,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2784,(R Z7742 u104 104),Z2784,Z2784⟩,Z4187⟩,⟨⟨(R u28 Z991 28),Z5460,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2152,Z6224,Z2152,Z2152⟩,(R Z3047 u124 124),Z4546⟩,⟨⟨(R u88 Z1249 88),(R (R Z5585 u60 60) u124 124),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u109 Z2358 109),(R Z6649 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3372,Z5117⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z5241,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1530 93),(R Z5737 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2628,(R (R (R Z7151 u64 64) u71 71) u104 104),Z2628,Z2628⟩,Z3813⟩,⟨⟨(R u80 Z757 80),Z5367,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1836,(R (R Z5857 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u103 Z2830 103),(R Z7822 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4250⟩,⟨⟨(R u29 Z1057 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2238,Z6376,Z2238,Z2238⟩,Z3183,(R Z4671 u106 106)⟩,⟨⟨Z1327,(R (R Z5614 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6684,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3463,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5176 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1412,(R (R Z5651 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u113 Z2510 113),(R (R Z6798 u68 68) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5273,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1590 93),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2731,(R Z7370 u104 104),Z2731,Z2731⟩,Z3880⟩,⟨⟨Z894,Z5410,Z894,Z894⟩,⟨Z1936,(R Z5980 u68 68),Z1936,Z1936⟩,(R u113 Z2921 113),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨Z1139,(R Z5535 u106 106),Z1139,Z1139⟩,⟨(R u45 Z2312 45),(R Z6537 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3294,Z5071⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5196,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1476 29),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2531 49),(R (R Z6868 u64 64) u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3710⟩,⟨⟨(R Z559 u76 76),Z5302,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5802,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2771,Z7559,Z2771,Z2771⟩,Z4154⟩,⟨⟨Z962,(R (R Z5440 u60 60) u124 124),Z962,Z962⟩,⟨Z2041,(R Z6064 u70 70),Z2041,Z2041⟩,Z2999,Z4507⟩,⟨⟨(R u88 Z1234 88),(R Z5570 u106 106),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2329,(R Z6610 u104 104),Z2329,Z2329⟩,Z3325,Z5100⟩⟩,⟨⟨⟨Z255,Z5226,Z255,Z255⟩,⟨(R u93 Z1499 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2588 49),(R (R Z7009 u70 70) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3762⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5334,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u99 Z1800 99),(R Z5841 u106 106),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2791,(R Z7753 u64 64),Z2791,Z2791⟩,Z4206⟩,⟨⟨(R u28 Z998 28),(R (R Z5470 u60 60) u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2159,Z6253,Z2159,Z2159⟩,Z3051,(R Z4594 u106 106)⟩,⟨⟨(R u29 Z1267 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2383 45),Z6654,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3384,Z5123⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5246,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1534 93),Z5741,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2651,Z7202,Z2651,Z2651⟩,Z3829⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5371,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u99 Z1847 99),(R (R Z5861 u60 60) u124 124),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2840,(R Z7832 u64 64),Z2840,Z2840⟩,Z4266⟩,⟨⟨(R u93 Z1082 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u12 Z2249 12),Z6386,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3205,(R (R Z4699 u60 60) u124 124)⟩,⟨⟨(R Z1355 u92 92),(R (R Z5622 u60 60) u124 124),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2456 u64 64),(R Z6700 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3489,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5180 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5658,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u113 Z2515 113),(R Z6812 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3618⟩,⟨⟨Z512,Z5280,Z512,Z512⟩,⟨(R u93 Z1594 93),Z5781,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2747,Z7495,Z2747,Z2747⟩,Z3885⟩,⟨⟨Z920,(R (R Z5415 u60 60) u124 124),Z920,Z920⟩,⟨Z1945,(R Z6001 u68 68),Z1945,Z1945⟩,Z2942,Z4402⟩,⟨⟨Z1165,Z5540,Z1165,Z1165⟩,⟨(R u109 Z2316 109),Z6548,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3304,Z5077⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5208,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1485 93),Z5694,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2551 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3722⟩,⟨⟨(R Z563 u76 76),Z5306,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1736,Z5807,Z1736,Z1736⟩,⟨Z2776,(R (R Z7611 u64 64) u104 104),Z2776,Z2776⟩,Z4170⟩,⟨⟨Z980,Z5448,Z980,Z980⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6150 u71 71),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3037,(R Z4527 u106 106)⟩,⟨⟨(R u88 Z1238 88),(R (R Z5574 u60 60) u124 124),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u45 Z2333 45),Z6630,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3337,Z5106⟩⟩,⟨⟨⟨Z267,Z5231,Z267,Z267⟩,⟨(R u29 Z1504 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7027 u70 70),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3773⟩,⟨⟨(R Z693 u16 16),Z5343,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1818,(R (R (R Z5847 u60 60) u106 106) u124 124),Z1818,Z1818⟩,⟨(R Z2813 u39 39),(R Z7762 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z4218⟩,⟨⟨Z1005,(R (R (R Z5491 u60 60) u106 106) u124 124),Z1005,Z1005⟩,⟨(R Z2214 u35 35),Z6274,(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4609 u60 60) u124 124)⟩,⟨⟨(R u93 Z1292 93),(R Z5601 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2395 45),(R Z6670 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3451,Z5128⟩⟩,⟨⟨⟨(R u12 Z460 12),Z5253,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1554 29),Z5745,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2660,Z7220,Z2660,Z2660⟩,Z3854⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5386,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1871,(R (R Z5867 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2852,(R Z7848 u64 64),Z2852,Z2852⟩,(R Z4286 u106 106)⟩,⟨⟨Z1101,Z5512,Z1101,Z1101⟩,⟨(R u12 Z2260 12),Z6412,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3209,(R (R Z4727 u60 60) u124 124)⟩,⟨⟨(R Z1359 u92 92),(R (R (R Z5635 u60 60) u106 106) u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6718 u68 68) u70 70),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3500,(R Z5150 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5161,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1380,(R (R Z5640 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u49 Z2493 49),(R (R (R Z6730 u64 64) u68 68) u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3528⟩,⟨⟨(R u12 Z475 12),(R Z5261 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1565 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2680 u124 124),(R Z7268 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5960 u68 68) u71 71),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u88 Z2870 88),Z4306⟩,⟨⟨(R Z1121 u24 24),(R Z5525 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6430,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3246,Z5062⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5186,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1468 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2523 49),(R Z6842 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3639⟩,⟨⟨Z531,(R (R (R Z5295 u60 60) u106 106) u124 124),Z531,Z531⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5786 u60 60) u124 124),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2754,(R Z7539 u104 104),Z2754,Z2754⟩,Z4130⟩,⟨⟨Z932,(R (R Z5428 u60 60) u124 124),Z932,Z932⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6010 u68 68),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z2979,(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R u88 Z1181 88),(R Z5552 u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2321 109),(R Z6565 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3314,Z5088⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5218,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1491 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2556 113),(R Z6913 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3739⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5312,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R Z1761 u97 97),Z5812,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2781,(R Z7626 u64 64),Z2781,Z2781⟩,(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z986,(R Z5457 u106 106),Z986,Z986⟩,⟨(R u109 Z2122 109),Z6214,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3044,Z4538⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5579,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u45 Z2338 45),Z6640,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3353,Z5113⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5237,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1509 29),(R Z5734 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7048 u71 71),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3799⟩,⟨⟨Z724,Z5358,Z724,Z724⟩,⟨Z1833,Z5853,Z1833,Z1833⟩,⟨(R u103 Z2823 103),(R Z7810 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4235⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5497,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2225,(R Z6292 u64 64),Z2225,Z2225⟩,(R Z3180 u64 64),(R (R (R Z4662 u60 60) u106 106) u124 124)⟩,⟨⟨(R u28 Z1321 28),Z5606,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6681,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3458,(R (R Z5135 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5172 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1409 u92 92),(R (R Z5647 u60 60) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2506 113),(R Z6760 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩,⟨⟨Z502,(R (R Z5265 u60 60) u124 124),Z502,Z502⟩,⟨(R u29 Z1569 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2713 113),Z7283,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3877⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5406,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1928,(R Z5974 u68 68),Z1928,Z1928⟩,(R u88 Z2881 88),Z4334⟩,⟨⟨(R u88 Z1132 88),Z5530,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 Z2302 45),Z6444,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3263,Z5068⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5191 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1473 29),(R (R Z5677 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3689⟩,⟨⟨Z555,Z5299,Z555,Z555⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2768,(R Z7551 u64 64),Z2768,Z2768⟩,Z4146⟩,⟨⟨Z941,(R Z5436 u106 106),Z941,Z941⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6024 u68 68),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,(R (R Z2995 u106 106) u124 124),Z4499⟩,⟨⟨(R u88 Z1229 88),Z5558,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z2325 109),(R Z6603 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3319,Z5093⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5222,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1495 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2576 49),(R (R Z6970 u64 64) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3759⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5323,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5838 u106 106),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2785,(R (R Z7747 u64 64) u104 104),Z2785,Z2785⟩,Z4190⟩,⟨⟨Z992,(R (R Z5461 u60 60) u124 124),Z992,Z992⟩,⟨Z2156,Z6228,Z2156,Z2156⟩,(R Z3048 u124 124),Z4547⟩,⟨⟨Z1254,Z5586,Z1254,Z1254⟩,⟨(R u109 Z2363 109),(R Z6650 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3373,Z5118⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),Z5243,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1531 93),Z5738,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2647,(R (R Z7157 u64 64) u71 71),Z2647,Z2647⟩,Z3825⟩,⟨⟨(R Z776 u71 71),Z5368,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1837,Z5858,Z1837,Z1837⟩,⟨(R u103 Z2832 103),Z7825,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4254⟩,⟨⟨(R u93 Z1070 93),Z5501,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,Z3195,(R (R Z4682 u60 60) u124 124)⟩,⟨⟨Z1343,(R Z5618 u106 106),Z1343,Z1343⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6688 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3464,(R Z5141 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5177 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1414 28),Z5652,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2511 113),(R Z6800 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5274 u60 60) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1591 93),(R Z5772 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2734,(R Z7382 u64 64),Z2734,Z2734⟩,Z3881⟩,⟨⟨Z896,Z5411,Z896,Z896⟩,⟨Z1937,(R Z5989 u68 68),Z1937,Z1937⟩,(R u113 Z2927 113),Z4366⟩,⟨⟨(R Z1146 u70 70),Z5536,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z2313 109),(R Z6540 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3298,Z5072⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5203,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1477 29),(R Z5691 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2532 49),(R Z6869 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3716⟩,⟨⟨(R Z560 u76 76),Z5303,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1712,(R (R Z5804 u60 60) u124 124),Z1712,Z1712⟩,⟨Z2772,(R Z7560 u64 64),Z2772,Z2772⟩,(R Z4162 u106 106)⟩,⟨⟨Z967,Z5441,Z967,Z967⟩,⟨Z2042,(R (R Z6072 u70 70) u104 104),Z2042,Z2042⟩,Z3011,Z4510⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z5571 u106 106),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u45 Z2330 45),(R Z6612 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3331,Z5102⟩⟩,⟨⟨⟨Z264,(R Z5228 u106 106),Z264,Z264⟩,⟨(R u29 Z1501 29),(R Z5718 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2590 49),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3763⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5335,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5842 u106 106),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2794,(R Z7758 u64 64),Z2794,Z2794⟩,Z4207⟩,⟨⟨Z999,Z5476,Z999,Z999⟩,⟨Z2189,(R Z6264 u104 104),Z2189,Z2189⟩,(R u45 (R u29 Z3115 29) 45),(R Z4595 u106 106)⟩,⟨⟨(R u93 Z1281 93),Z5596,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2385 45),Z6656,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3385,(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5247,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1535 93),Z5742,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2652 u60 60),(R Z7207 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3830⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5373,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u99 Z1852 99),(R (R Z5863 u60 60) u124 124),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2841,Z7835,Z2841,Z2841⟩,Z4270⟩,⟨⟨(R u93 Z1083 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2253,Z6392,Z2253,Z2253⟩,Z3206,Z4705⟩,⟨⟨(R Z1356 u92 92),Z5623,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6708 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3491,(R (R Z5145 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5181,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5660 u60 60) u124 124),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u113 Z2517 113),(R Z6813 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3619⟩,⟨⟨(R u12 Z513 12),(R (R Z5282 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1595 93),Z5782,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2748,Z7496,Z2748,Z2748⟩,Z3886⟩,⟨⟨Z922,(R (R Z5416 u60 60) u124 124),Z922,Z922⟩,⟨Z1948,(R Z6002 u68 68),Z1948,Z1948⟩,Z2946,Z4418⟩,⟨⟨Z1167,Z5541,Z1167,Z1167⟩,⟨(R u109 Z2317 109),Z6550,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3305,(R Z5081 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5209,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1486 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2552 113),(R (R Z6880 u64 64) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3724⟩,⟨⟨(R u12 Z567 12),(R (R Z5307 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1751,(R (R Z5808 u60 60) u124 124),Z1751,Z1751⟩,⟨Z2777,(R Z7617 u64 64),Z2777,Z2777⟩,Z4171⟩,⟨⟨Z982,Z5449,Z982,Z982⟩,⟨(R (R Z2053 u8 8) u39 39),Z6180,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3038,Z4529⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z5575,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u45 Z2334 45),Z6632,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3339,(R Z5108 u106 106)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5232 u60 60) u124 124),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1505 29),Z5723,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2605 113),(R Z7029 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3774⟩,⟨⟨(R Z694 u16 16),(R Z5345 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1829,(R Z5849 u106 106),Z1829,Z1829⟩,⟨Z2815,(R Z7797 u104 104),Z2815,Z2815⟩,(R Z4227 u106 106)⟩,⟨⟨(R u28 Z1009 28),(R Z5492 u106 106),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u99 Z2217 99),Z6276,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4611 u60 60) u124 124)⟩,⟨⟨(R u93 Z1293 93),Z5602,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2398 45),(R Z6672 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3452,Z5129⟩⟩,⟨⟨⟨Z465,(R (R Z5255 u60 60) u124 124),Z465,Z465⟩,⟨(R u29 Z1555 29),Z5746,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2675 u124 124),Z7222,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3857⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5387 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u45 Z1879 45),Z5868,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R (R Z2862 u24 24) u64 64),Z4290⟩,⟨⟨Z1114,(R Z5514 u106 106),Z1114,Z1114⟩,⟨Z2273,(R Z6420 u104 104),Z2273,Z2273⟩,Z3211,Z4731⟩,⟨⟨Z1360,(R Z5636 u106 106),Z1360,Z1360⟩,⟨(R u80 Z2477 80),(R (R Z6721 u68 68) u70 70),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3501,(R (R Z5154 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5162 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1406,Z5641,Z1406,Z1406⟩,⟨(R u49 Z2497 49),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3531⟩,⟨⟨Z476,Z5262,Z476,Z476⟩,⟨(R u29 Z1566 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2682 49),Z7273,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5401 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5962 u68 68),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u88 Z2873 88),Z4310⟩,⟨⟨(R u88 Z1122 88),Z5526,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u45 Z2297 45),Z6432,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3258,Z5064⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5187 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1470 29),(R Z5673 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2524 49),(R (R Z6847 u64 64) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3641⟩,⟨⟨Z538,(R Z5296 u106 106),Z538,Z538⟩,⟨(R u88 Z1641 88),(R (R Z5787 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2757,(R Z7540 u104 104),Z2757,Z2757⟩,Z4134⟩,⟨⟨Z933,Z5430,Z933,Z933⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6012 u68 68),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,Z2990,Z4463⟩,⟨⟨(R u88 Z1183 88),Z5554,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z2322 109),(R Z6567 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3315 u124 124),Z5089⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z5219 u60 60) u124 124),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1492 93),Z5703,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2557 113),(R (R Z6951 u70 70) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3741⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5318,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z5814 u60 60) u124 124),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2782,(R Z7629 u64 64),Z2782,Z2782⟩,Z4183⟩,⟨⟨Z988,Z5458,Z988,Z988⟩,⟨(R (R Z2133 u97 97) u106 106),Z6216,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3045,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z5580,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u45 Z2339 45),Z6644,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3357,Z5114⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z5238,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1510 29),(R (R (R Z5735 u60 60) u106 106) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2616 113),(R (R Z7087 u71 71) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3800⟩,⟨⟨(R Z747 u16 16),(R (R Z5360 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1834,(R (R Z5854 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u103 Z2827 103),(R (R Z7811 u64 64) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z1042,Z5498,Z1042,Z1042⟩,⟨(R u99 Z2230 99),Z6350,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R Z3181 u64 64),(R (R (R Z4663 u60 60) u106 106) u124 124)⟩,⟨⟨(R u28 Z1322 28),Z5607,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2420 109),Z6682,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3460,Z5136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5174 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1410 u92 92),Z5648,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2507 113),(R (R Z6771 u68 68) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨(R Z506 u76 76),Z5266,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1580 93),Z5759,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2714 113),Z7285,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3878⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5408,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1930,(R Z5976 u68 68),Z1930,Z1930⟩,(R u88 Z2884 88),Z4350⟩,⟨⟨(R u88 Z1134 88),Z5531,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 Z2303 45),(R Z6446 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3292,Z5069⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5192,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1474 29),(R Z5688 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2529 49),(R Z6863 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3691⟩,⟨⟨Z556,(R (R Z5300 u60 60) u124 124),Z556,Z556⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5800 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2769,Z7552,Z2769,Z2769⟩,Z4147⟩,⟨⟨Z959,Z5437,Z959,Z959⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z6026 u64 64) u68 68),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,(R (R Z2996 u106 106) u124 124),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z5566 u106 106),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u109 Z2326 109),(R Z6604 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3320,Z5096⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5223,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1496 93),Z5707,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2577 49),(R Z6994 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3760⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5324 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5839 u106 106),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2786,Z7748,Z2786,Z2786⟩,Z4198⟩,⟨⟨Z993,Z5463,Z993,Z993⟩,⟨Z2157,Z6240,Z2157,Z2157⟩,(R Z3049 u124 124),Z4550⟩,⟨⟨(R u29 Z1255 29),Z5589,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2364 109),(R Z6651 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3375,(R Z5120 u106 106)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5244 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1532 93),Z5739,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2649 u60 60),(R Z7165 u71 71),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3826⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5369,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1838,Z5859,Z1838,Z1838⟩,⟨(R u103 Z2833 103),(R Z7826 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4258⟩,⟨⟨(R u93 Z1076 93),Z5502,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2243,Z6380,Z2243,Z2243⟩,Z3196,(R (R Z4683 u60 60) u124 124)⟩,⟨⟨Z1353,Z5619,Z1353,Z1353⟩,⟨(R u109 Z2424 109),Z6692,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3465,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5654,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u113 Z2512 113),(R Z6801 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩,⟨⟨(R Z510 u106 106),(R Z5278 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1592 93),Z5779,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2737,Z7390,Z2737,Z2737⟩,Z3882⟩,⟨⟨Z906,(R (R Z5412 u60 60) u124 124),Z906,Z906⟩,⟨Z1940,(R Z5992 u68 68),Z1940,Z1940⟩,(R u113 Z2933 113),Z4378⟩,⟨⟨Z1148,Z5537,Z1148,Z1148⟩,⟨(R u109 Z2314 109),Z6541,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3299,Z5074⟩⟩,⟨⟨⟨Z88,(R (R Z5205 u60 60) u124 124),Z88,Z88⟩,⟨(R u29 Z1483 29),(R Z5692 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2549 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3718⟩,⟨⟨(R Z561 u76 76),(R (R Z5304 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1723,Z5805,Z1723,Z1723⟩,⟨Z2774,(R Z7563 u64 64),Z2774,Z2774⟩,(R Z4163 u106 106)⟩,⟨⟨Z971,Z5442,Z971,Z971⟩,⟨Z2044,(R Z6082 u70 70),Z2044,Z2044⟩,Z3018,Z4514⟩,⟨⟨(R u88 Z1236 88),Z5572,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u45 Z2331 45),(R Z6616 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3333,Z5103⟩⟩,⟨⟨⟨Z265,Z5229,Z265,Z265⟩,⟨(R u29 Z1502 29),Z5719,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2602 113),(R Z7017 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3764⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5337 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2796,Z7760,Z2796,Z2796⟩,Z4210⟩,⟨⟨(R u28 Z1003 28),(R (R Z5478 u60 60) u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z2211 u35 35),Z6268,(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R u45 (R u29 Z3121 29) 45),Z4602⟩,⟨⟨(R u93 Z1286 93),Z5597,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2386 45),Z6664,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3430,Z5125⟩⟩,⟨⟨⟨Z455,Z5249,Z455,Z455⟩,⟨(R u93 Z1536 93),Z5743,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2653 u60 60),Z7211,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3842⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5379 u60 60) u124 124),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1858,Z5864,Z1858,Z1858⟩,⟨Z2843,Z7844,Z2843,Z2843⟩,Z4274⟩,⟨⟨Z1091,Z5508,Z1091,Z1091⟩,⟨(R u12 Z2255 12),(R Z6398 u64 64),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3207,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R Z1357 u92 92),(R Z5632 u106 106),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6712 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3495,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5182,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5661,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u113 Z2519 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩,⟨⟨(R u12 Z518 12),Z5283,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1604,(R (R Z5783 u60 60) u124 124),Z1604,Z1604⟩,⟨Z2749,(R Z7500 u64 64),Z2749,Z2749⟩,Z3911⟩,⟨⟨Z924,Z5419,Z924,Z924⟩,⟨Z1956,(R Z6004 u68 68),Z1956,Z1956⟩,Z2963,Z4422⟩,⟨⟨(R Z1169 u24 24),Z5546,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2318 109),Z6552,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3306,Z5083⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5213,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1488 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2553 113),(R (R Z6884 u70 70) u71 71),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5308,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1754,Z5809,Z1754,Z1754⟩,⟨Z2778,Z7618,Z2778,Z2778⟩,Z4174⟩,⟨⟨Z983,(R (R Z5451 u60 60) u124 124),Z983,Z983⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,Z3041,Z4530⟩,⟨⟨(R u88 Z1240 88),Z5576,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 Z2335 45),Z6634,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3341,Z5109⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5233,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1506 29),Z5724,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2612 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3793⟩,⟨⟨(R Z695 u16 16),(R (R Z5349 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1830,(R (R (R Z5850 u60 60) u106 106) u124 124),Z1830,Z1830⟩,⟨(R u103 Z2816 103),(R Z7798 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z4230⟩,⟨⟨(R u88 Z1016 88),(R Z5493 u106 106),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u99 Z2220 99),Z6280,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u109 (R u93 Z3150 93) 109),Z4618⟩,⟨⟨Z1307,Z5603,Z1307,Z1307⟩,⟨(R u109 Z2409 109),Z6674,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3454,(R Z5131 u106 106)⟩⟩,⟨⟨⟨Z466,Z5256,Z466,Z466⟩,⟨(R u29 Z1556 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2676 u124 124),Z7223,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3861⟩,⟨⟨Z830,Z5388,Z830,Z830⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5869 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z2864 u24 24) u64 64),Z4294⟩,⟨⟨(R Z1117 u24 24),Z5515,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6424,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R Z3234 u64 64),Z5058⟩,⟨⟨(R u28 Z1368 28),(R Z5637 u106 106),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u80 Z2480 80),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3505,(R Z5158 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21290 ok21290)
