import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s39625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 6493920523659648335884) (lf 57349)) (node (lf 12416589961) (lf 12215148598) (lf 12416589961) (lf 12416589961)) (node (lf 1630279) (lf 8265060173910305767468) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1062934734143586324) (lf 15906676933) (lf 15906676933))) (node (node (lf 13356032135) (lf 3408225) (lf 1153040261795479572) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 1144052852273938499) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758931085) (lf 9371846808334429126708) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091565) (lf 1062940781927301158) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 95668450738192) (lf 1153055656166457382) (lf 1543675923)) (node (lf 1098979476296319140) (lf 1080981565829988368) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 9371954907919625748556) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 1130533262130511942) (lf 16577880243) (lf 16577880243))) (node (node (lf 14966579351) (lf 10940039198) (lf 1153051260267364422) (lf 14966579351)) (node (lf 4362575901) (lf 1080987063388209180) (lf 4362575901) (lf 4362575901)) (node (lf 8523603999) (lf 1130494775330652172) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 6493920521460625080328) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1204363) (lf 3244337) (lf 1153018271025725452) (lf 1204363)) (node (lf 15772000427) (lf 963880277192015939) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 7527082325669036064814) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 891797948437413910) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3178861) (lf 1153022669743390742) (lf 11476787339)) (node (lf 11216124835161333678096) (lf 810734797835190288) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1071978770662473870) (lf 138550545711156) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826438291503) (lf 1130531061630828592) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080563207) (lf 131952334995472) (lf 9002902917461288992816) (lf 2080563207)) (node (lf 135802102669463) (lf 963857187447488540) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 139653010145376) (lf 6510288969) (lf 6510288969)) (node (lf 69826975260759) (lf 140751985139800) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351843) (lf 900814494413422636) (lf 1153052362329145452) (lf 1351843)) (node (lf 4228243487) (lf 95668115193886) (lf 4228243487) (lf 4228243487)) (node (lf 193520556802136) (lf 1130534357749841932) (lf 193520556802136) (lf 193520556802136)) (node (lf 1157563658807279808) (lf 8707601867903835865096) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 1153012773601722382) (lf 4630814725)) (node (lf 97318390292645) (lf 1135019267223158860) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906183) (lf 7896107279136445759534) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621353597059760200) (lf 792723704772952100) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552835717) (lf 3162487) (lf 9002803831672416895012) (lf 112711552835717)) (node (lf 7717969971) (lf 1135001672419213328) (lf 7717969971) (lf 7717969971)) (node (lf 1728659) (lf 8855446061760190873654) (lf 1728659) (lf 1728659)) (node (lf 17114718439) (lf 1044936279022436408) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870386419851398) (lf 107214061027356) (lf 8560181064089500958776) (lf 963870386419851398)) (node (lf 4362543159) (lf 963865983540641820) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 747682759421771784) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 1130537662727225452) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526040113556504708) (lf 1144008871808360492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 139648580960286) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 1130500273023090702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 1153018270757289992) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 1153056754067488782) (lf 4764803079)) (node (lf 61026184060967) (lf 15033983072) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679563) (lf 138550143057966) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 1098968479434702884) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 3408255) (lf 6789194543922755797030) (lf 10671480971)) (node (lf 64325255864357) (lf 1144013269854748688) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269854691524) (lf 112163608428616) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17248952559) (lf 1062957274601717828) (lf 17248952559) (lf 17248952559))) (node (node (lf 1269787) (lf 139648916504604) (lf 1153049061109858372) (lf 1269787)) (node (lf 1007679) (lf 12214255644) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 1071941932593037320) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719069) (lf 6493884492663606050824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11879637157) (lf 819754099167117364) (lf 11879637157) (lf 11879637157)) (node (lf 680003) (lf 9297969755648862617644) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 140754333843470) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 9002902895471056437256) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 7305649320498383061004) (lf 155659)) (node (lf 828759099600830600) (lf 1144014371850010678) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027736542807803314182) (lf 9371864818334892130348) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 1130537656821645332) (lf 15369543845) (lf 15369543845))) (node (node (lf 4899086345) (lf 3514795) (lf 1153052356423565332) (lf 4899086345)) (node (lf 26941189365777) (lf 95660598853648) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854107422429315212) (lf 9298077846437966217268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1130537658029604902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 100066497314832) (lf 9076626843361478115376) (lf 12013723795)) (node (lf 1499191) (lf 15033171984) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 138552156323916) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329415221) (lf 1107994370387132486) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15101075615) (lf 1134993975838007326) (lf 1153049062452035672) (lf 15101075615)) (node (lf 8389107765) (lf 1135039055815114780) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 828747552983023628) (lf 1827031) (lf 1827031)) (node (lf 141304359002305) (lf 8707529810309797806088) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597587) (lf 3506485) (lf 8707754992490189996044) (lf 1597587)) (node (lf 8633859947400709554314) (lf 13423108168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 98967723868206) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 1044920335768289302) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740152582155) (lf 3162479) (lf 1153049058022850582) (lf 24740152582155)) (node (lf 132503030849709) (lf 963857187447488528) (lf 132503030849709) (lf 132503030849709)) (node (lf 1843401) (lf 8265042165009354391606) (lf 1843401) (lf 1843401)) (node (lf 13503584176538450182190) (lf 1130534360165761072) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 30238650327059) (lf 548880) (lf 8781695110963702595632) (lf 30238650327059)) (node (lf 105015642742935) (lf 810742494416699420) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 139654889193596) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 1130533264412213352) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 963864889196724268) (lf 1153055660998295662) (lf 1351717)) (node (lf 12953575599) (lf 100066161770526) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 140747891376140) (lf 17248821469) (lf 17248821469)) (node (lf 3219847) (lf 6494001586253917896712) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 7231952417295469838350) (lf 13221568645)) (node (lf 130303739125901) (lf 1144026463994478659) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012101) (lf 9371846805035894243374) (lf 15638012101) (lf 15638012101)) (node (lf 15638257865) (lf 882795697320525860) (lf 15638257865) (lf 15638257865))) (node (node (lf 112161729912970) (lf 3342711) (lf 8560118002699601379364) (lf 112161729912970)) (node (lf 16308936883) (lf 918829986595848208) (lf 16308936883) (lf 16308936883)) (node (lf 14564352149) (lf 9298239977124063477814) (lf 14564352149) (lf 14564352149)) (node (lf 1974385) (lf 1071957876786708536) (lf 1974385) (lf 1974385))) (node (node (lf 5972877333) (lf 112155286855708) (lf 1153049060304551992) (lf 5972877333)) (node (lf 12416639157) (lf 1135002771930857500) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 828747552714588168) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 1130538762238869612) (lf 1040507) (lf 1040507))) (node (node (lf 10847144907794593103878) (lf 864786796906020910) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187618913452080) (lf 7895990184446622285868) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876163) (lf 891797947900542990) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 8560117987306438590472) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 1153003977911222292) (lf 2617434119)) (node (lf 61026049777679) (lf 16107724912) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 7896026217641687826484) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 140754334023716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 109962102112323) (lf 7231952430489609371686) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 1135007169977434128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269451923604) (lf 131954818023496) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17248952557) (lf 1098986071620747332) (lf 17248952557) (lf 17248952557))) (node (node (lf 1269907) (lf 878296495940796446) (lf 1153052359644790852) (lf 1269907)) (node (lf 1564843) (lf 13422362652) (lf 1564843) (lf 1564843)) (node (lf 1843421) (lf 1107970729612066824) (lf 1843421) (lf 1843421)) (node (lf 1153060609606975708) (lf 6051171642093026263048) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416589991) (lf 963869287243235380) (lf 12416589991) (lf 12416589991)) (node (lf 1728707) (lf 7896026213243641315372) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 747682760227078164) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 8707836055084459556872) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 6789194529629104635916) (lf 1138821)) (node (lf 1044936280432230536) (lf 1080969474624847936) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13490512007) (lf 123156845821996) (lf 13490512007) (lf 13490512007)) (node (lf 7986815079) (lf 1130493676490096662) (lf 7986815079) (lf 7986815079))) (node (node (lf 109960357789828) (lf 3260771) (lf 6789194535126662774806) (lf 109960357789828)) (node (lf 62125695688721) (lf 112155286536208) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827015) (lf 117659824472116) (lf 1827015) (lf 1827015)) (node (lf 8855504637150434525356) (lf 1130504673351368752) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29139004465171) (lf 109955994902544) (lf 8707746005082144538672) (lf 29139004465171)) (node (lf 65424767508519) (lf 1144046255204073488) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 131955757547606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576181) (lf 1044953871208480856) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15033958558) (lf 1144021518340046878) (lf 1153052360986968152) (lf 15033958558)) (node (lf 1564735) (lf 6420241643651337650206) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 1130512367516958732) (lf 1826975) (lf 1826975)) (node (lf 141304224686305) (lf 6789077433839769534472) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 9076861010750892507148) (lf 1409359877)) (node (lf 26941055082509) (lf 1144024269602144328) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101460469257547055112) (lf 8264961095818015064110) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781959) (lf 1071941933532561430) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3309935) (lf 6494001601647080685604) (lf 24740957921293)) (node (lf 12953460909) (lf 810742494416699408) (lf 12953460909) (lf 12953460909)) (node (lf 16174915785) (lf 8855355989767643299894) (lf 16174915785) (lf 16174915785)) (node (lf 140203907735783) (lf 1130538758212337712) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171532435) (lf 138551552344080) (lf 1153052358302613552) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 1008900880973791260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 698136016694919176) (lf 761939) (lf 761939)) (node (lf 135805995245751) (lf 1130537662458789992) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10773348927598900822020) (lf 1080958479508570156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292319) (lf 8855355976573503766558) (lf 12819292319) (lf 12819292319)) (node (lf 2105569) (lf 1130484879860072462) (lf 2105569) (lf 2105569)) (node (lf 3350935) (lf 1153012773199069192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 7969885230639977381902) (lf 11074183301)) (node (lf 792728653582860428) (lf 14362894422) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128106595131529) (lf 9298077843139431333934) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 972867689868099620) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 25839664226311) (lf 3375485) (lf 8707755005684329529380) (lf 25839664226311)) (node (lf 8929043885775664726162) (lf 1135002771930857488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482329) (lf 109964048269376) (lf 16443482329) (lf 16443482329)) (node (lf 62129722695729) (lf 140749837656120) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3825377289) (lf 131948912074780) (lf 1153052358839484472) (lf 3825377289)) (node (lf 516157) (lf 1008905279020367900) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 891797947497889800) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 1108016360619688046) (lf 2056427) (lf 2056427))) (node (node (lf 11745419399) (lf 1008901984982138926) (lf 11745419399) (lf 11745419399)) (node (lf 12953526449) (lf 9297942734051098345516) (lf 12953526449) (lf 12953526449)) (node (lf 1892547) (lf 1044920335231418382) (lf 1892547) (lf 1892547)) (node (lf 3211535) (lf 8560172030501967134728) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 7305703368091958116372) (lf 10134560903)) (node (lf 97318524477583) (lf 1144046255204073539) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249052438445024641036) (lf 9297978767246163886132) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091627) (lf 882796796832153638) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175854093) (lf 13086457872) (lf 7969885243834116915238) (lf 26939175854093)) (node (lf 99517816152213) (lf 1144019866924613648) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 139651399532616) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145137) (lf 140750642962500) (lf 16175145137) (lf 16175145137))) (node (node (lf 10478164998020038606868) (lf 900809546275553310) (lf 8707836089169320017990) (lf 10478164998020038606868)) (node (lf 1466523) (lf 1080976068271767580) (lf 1466523) (lf 1466523)) (node (lf 2072797) (lf 698136016963354636) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529118) (lf 7969633025762309292040) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15637880999) (lf 13087703092) (lf 15637880999) (lf 15637880999)) (node (lf 11953940561512599404548) (lf 105564659515436) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564549) (lf 1130504671472320532) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 1153049057083326472) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 8560081960708442816524) (lf 1138823)) (node (lf 3020251147) (lf 1135012670153392192) (lf 3020251147) (lf 3020251147)) (node (lf 8486466154191170060422) (lf 138550008840236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1130500273559961622) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885804043) (lf 3228009) (lf 1153018271696814102) (lf 2885804043)) (node (lf 62126769446929) (lf 138546786828304) (lf 62126769446929) (lf 62126769446929)) (node (lf 1958031) (lf 9371954894725486215220) (lf 1958031) (lf 1958031)) (node (lf 1957999) (lf 1130512369932877872) (lf 1957999) (lf 1957999))) (node (node (lf 98966046916740) (lf 112155286855696) (lf 1153029268558086192) (lf 98966046916740)) (node (lf 93694038668630720082395158) (lf 783713199668314140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 131956428636256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 1071975468972752984) (lf 16980549813) (lf 16980549813))) (node (node (lf 303139) (lf 878297596391964716) (lf 9003074085033454960744) (lf 303139)) (node (lf 8523358271) (lf 9297933719155262193694) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 1130531059214909452) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1157564759124345056) (lf 6125057697579801018376) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 6789068429939049660430) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 1080976073842098252) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 7527136368864564609070) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 140747891458070) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3457393) (lf 7305703376888051138596) (lf 42334217805837)) (node (lf 1080969475564880044) (lf 963864884028997648) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728595) (lf 8855401025763917086774) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 1130511270958104632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 819742003734659206) (lf 107212987154460) (lf 7969876246530466807864) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 819750793317302300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 698140414741495816) (lf 1007711) (lf 1007711)) (node (lf 135805189939383) (lf 140754334580840) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12148056197) (lf 1135001675037114412) (lf 12148056197) (lf 12148056197)) (node (lf 17114325151) (lf 9371909846634584522782) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 1130493675953225742) (lf 827459) (lf 827459)) (node (lf 3514795) (lf 8560081958509419560968) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3260743) (lf 9076861011850404134926) (lf 1105927)) (node (lf 1062946280693858444) (lf 1080987066810892384) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 128107668906121) (lf 123156980039726) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 1062939682415673380) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961448974183116652550) (lf 3506557) (lf 8707908128071660404772) (lf 9961448974183116652550)) (node (lf 29140480991253) (lf 900818886352863248) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449493) (lf 123158187999296) (lf 16443449493) (lf 16443449493)) (node (lf 141303419363565) (lf 972885282054144068) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1261038683465875464) (lf 1597468) (lf 1153030369411907652) (lf 1261038683465875464)) (node (lf 1007677) (lf 1144013269854748700) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 1044920334828765192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675216444) (lf 1130538762775740532) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15503515783) (lf 13087653934) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231119024) (lf 7896017206044386557996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925283) (lf 1130534357884059662) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 7969885227341442498568) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 7969822183543728963604) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 17046986878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980293) (lf 7896107282434980642868) (lf 13758980293) (lf 13758980293)) (node (lf 130307900154029) (lf 972868789379727398) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1224988445433233416) (lf 94568939094032) (lf 8781713119864653971494) (lf 1224988445433233416)) (node (lf 134702591025317) (lf 1008918473160097808) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 9371909871923351961676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913395) (lf 1130522267014070342) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399830) (lf 963857187447791646) (lf 1153040265150922822) (lf 10551960982613777399830)) (node (lf 2056347) (lf 1008923970718318620) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 698140415009931276) (lf 8523620447) (lf 8523620447)) (node (lf 115457101795695841518534718) (lf 1152999579059339272) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637815461) (lf 900819991971561526) (lf 15637815461) (lf 15637815461)) (node (lf 125907571875973) (lf 109962706092076) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 1130512368053829652) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 9003083039456151584776) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 6789068428839538032652) (lf 90117)) (node (lf 15637881009) (lf 12214362166) (lf 15637881009) (lf 15637881009)) (node (lf 56630687899719) (lf 8855355984270085161004) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676901) (lf 1130533258775068692) (lf 15906676901) (lf 15906676901))) (node (node (lf 7305658333200028598407) (lf 3440993) (lf 8707908119275567382548) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 1144052856904466556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480269) (lf 8265060178308352278580) (lf 15906480269) (lf 15906480269)) (node (lf 132507057627309) (lf 1130533259983028262) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 107214061027344) (lf 7231952435987167510576) (lf 10134659219)) (node (lf 1098979476296319124) (lf 14362001424) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415255) (lf 131955086458956) (lf 135804250415255) (lf 135804250415255)) (node (lf 16309182643) (lf 1071965573368102982) (lf 16309182643) (lf 16309182643))) (node (node (lf 12819095695) (lf 10603749406) (lf 1153052359779008582) (lf 12819095695)) (node (lf 8389140541) (lf 15033171996) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 792710503452598284) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 6789068426640514777096) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335435) (lf 3195187) (lf 7969822179145682452492) (lf 1335435)) (node (lf 11745452171) (lf 963880284506996808) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 7896017207143898185774) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1130512368188047382) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 1153029266813255702) (lf 7453250302387237781643)) (node (lf 11216124835161333661712) (lf 819741997224149008) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1679561) (lf 139650057355316) (lf 1679561) (lf 1679561)) (node (lf 13503521126143666995246) (lf 1062946279485440048) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3691241495) (lf 131948912074768) (lf 9076689893756261417008) (lf 3691241495)) (node (lf 100617327796375) (lf 1080950779503951900) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054346977352) (lf 138554572243056) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 69826975260727) (lf 140751984877656) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1368227) (lf 900827139401121836) (lf 9076897092324469669996) (lf 1368227)) (node (lf 8523341871) (lf 7527082316872943042590) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 1098963530625744908) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 8781388844198808289288) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 7231916388498450808846) (lf 9463472261)) (node (lf 97318390292621) (lf 1135019264605519939) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 8855337970971087274030) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621357445551800392) (lf 1130500274499485732) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 94567463469188) (lf 3252619) (lf 9076590807967389319204) (lf 94567463469188)) (node (lf 92487031301390908245950482) (lf 1144008871808172048) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 123157516910646) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 1130531062167699512) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551422750854) (lf 105564055535644) (lf 1153030368606601272) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 1008901980485435420) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 1130494775062216712) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 1108015258624950299) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1368103) (lf 1144021519279570988) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 6641611587432091074604) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1130504671069667342) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 7231952413996934955016) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3342667) (lf 6493929535256949604372) (lf 1543626759)) (node (lf 61026184060943) (lf 1135030262339436640) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 139649654702126) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 1130537657895387172) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3441023) (lf 7231916401692590342182) (lf 11745222795)) (node (lf 64325255864341) (lf 900819985864507408) (lf 64325255864341) (lf 64325255864341)) (node (lf 990910679371776148) (lf 9298077857433082495048) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16175194289) (lf 1130533261996294212) (lf 16175194289) (lf 16175194289))) (node (node (lf 237595) (lf 139646432993308) (lf 9003074065242245660740) (lf 237595)) (node (lf 417835) (lf 1135007169977434140) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1130534357481406472) (lf 8389369933) (lf 8389369933)) (node (lf 141304224653533) (lf 8707493781512778776584) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12416508069) (lf 864790095440904244) (lf 12416508069) (lf 12416508069)) (node (lf 1614019) (lf 9371756731943835041836) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1130485979774369812) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 9076689871766028861448) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286731) (lf 3326247) (lf 9002749775282748817420) (lf 286731)) (node (lf 1044936280432230564) (lf 1144014369366499382) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 98531217821732469624815622) (lf 117659287601196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1130538756333289492) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9740205138888510980100) (lf 3539297) (lf 6493992586751244533782) (lf 9740205138888510980100)) (node (lf 62125695688749) (lf 98959536390160) (lf 62125695688749) (lf 62125695688749)) (node (lf 1663175) (lf 9371864822732938641460) (lf 1663175) (lf 1663175)) (node (lf 139104127393965) (lf 1130538757541249062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 105564055535632) (lf 1153022671488221232) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1135030259721961488) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976533143) (lf 139651667968076) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329300533) (lf 1130538759688732742) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1573022) (lf 1135014319085289502) (lf 9003074076237361938520) (lf 1573022)) (node (lf 4094009373) (lf 16912449564) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 1130504670935449612) (lf 17114587351) (lf 17114587351)) (node (lf 141304358904033) (lf 8781316786604770230280) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 1153030365653811212) (lf 7158066364012550996100)) (node (lf 1417261) (lf 13423370312) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 7379517380278345973806) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 1130531059885998102) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888523) (lf 3211631) (lf 9003074039953478221846) (lf 24740957888523)) (node (lf 12953460911) (lf 10603446288) (lf 12953460911) (lf 12953460911)) (node (lf 1974473) (lf 8855337975369133785142) (lf 1974473) (lf 1974473)) (node (lf 140203907735787) (lf 1098975076504469552) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47830836371475) (lf 1597456) (lf 9076861030542101807152) (lf 47830836371475)) (node (lf 135802505322663) (lf 819749693805658140) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272265) (lf 85221278965768) (lf 15101272265) (lf 15101272265)) (node (lf 13798700558169410289718) (lf 1071984265065775208) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10773132750418740527108) (lf 963877534184423468) (lf 1153056760509939822) (lf 10773132750418740527108)) (node (lf 12953575583) (lf 7896107270340352737310) (lf 12953575583) (lf 12953575583)) (node (lf 17248821465) (lf 140746884603916) (lf 17248821465) (lf 17248821465)) (node (lf 3227907) (lf 7305658325498614562824) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 7969822180245194080270) (lf 10000375941)) (node (lf 97318390243469) (lf 1080981569252753494) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 7896125293534955274286) (lf 13490495625) (lf 13490495625)) (node (lf 16175145189) (lf 1130511269615927332) (lf 16175145189) (lf 16175145189))) (node (node (lf 918828891447050372) (lf 3449251) (lf 1153022670682914852) (lf 918828891447050372)) (node (lf 12282388627) (lf 963865983540641808) (lf 12282388627) (lf 12282388627)) (node (lf 16443400389) (lf 9372026953419035902006) (lf 16443400389) (lf 16443400389)) (node (lf 62129856946281) (lf 1130534360702631992) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825393673) (lf 112163272884252) (lf 9003074058645175894072) (lf 3825393673)) (node (lf 12953526455) (lf 1144009971319816220) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 1130504670667014152) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 140753327317100) (lf 2072827) (lf 2072827))) (node (node (lf 10847144912192639614982) (lf 900827139535339566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575609) (lf 8264925065921484406828) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 1130512367651176462) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 1153022668803866632) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3539277) (lf 6493992585651732906004) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 1135039058432458864) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 8264961099116549947444) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 792724804284579878) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745353871) (lf 1335363) (lf 7969822193439333613606) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 900825483422728208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854576788) (lf 9298239987019668127816) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141303419347121) (lf 1130537660042870852) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269899) (lf 783715955963707422) (lf 1153055658179723332) (lf 1269899)) (node (lf 1564827) (lf 1135017065582231580) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 1130538755527983112) (lf 15101305037) (lf 15101305037)) (node (lf 1153060609606910172) (lf 6124958618387998687240) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 11879637129) (lf 1008905283517022260) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 100067101294636) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1130494775867523092) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 8781623031379431981064) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 7231916387398939181068) (lf 1204357)) (node (lf 1044936280432214152) (lf 12886237248) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 127008023060679) (lf 9298167914032467279916) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 747682760361295894) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3342691) (lf 7231916392896497319958) (lf 1138699)) (node (lf 35737416605713) (lf 123151744991248) (lf 35737416605713) (lf 35737416605713)) (node (lf 1958087) (lf 8855446060660679245876) (lf 1958087) (lf 1958087)) (node (lf 9298240007368015970476) (lf 882802294390292528) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3557007381) (lf 109962102112272) (lf 8781532981377116962864) (lf 3557007381)) (node (lf 65424767508503) (lf 16912449552) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 9372026971011221946454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662517) (lf 1130531064315183192) (lf 16443662517) (lf 16443662517))) (node (node (lf 15033958558) (lf 783720896249823267) (lf 1153055659521900632) (lf 15033958558)) (node (lf 4362592311) (lf 7527046288075924013086) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 972862741059141644) (lf 17114587295) (lf 17114587295)) (node (lf 141304224686273) (lf 7305586267904576503816) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 1153051256375050252) (lf 2483101701)) (node (lf 59926672416805) (lf 963882476215304259) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 8855256906177794457646) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 1130534358420930582) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3342703) (lf 1153012775078117412) (lf 42333143965709)) (node (lf 16174686381) (lf 819749693805658128) (lf 16174686381) (lf 16174686381)) (node (lf 16175079629) (lf 112162400469046) (lf 16175079629) (lf 16175079629)) (node (lf 16175194343) (lf 140749300785200) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615985488007) (lf 139648916504592) (lf 1153055656837546032) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 11543085084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1130481580922486792) (lf 761931) (lf 761931)) (node (lf 140204310323415) (lf 1108013062084804712) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12148121765) (lf 1080971124496269356) (lf 12148121765) (lf 12148121765)) (node (lf 17114325175) (lf 112160789856286) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 698140415144149006) (lf 843877) (lf 843877)) (node (lf 3416479) (lf 7231916385199915925512) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 1153030365788028942) (lf 13221666949)) (node (lf 1062946280693907620) (lf 1135024764781297750) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15638143177) (lf 9371864819434403758126) (lf 15638143177) (lf 15638143177)) (node (lf 1925227) (lf 1130522264732368932) (lf 1925227) (lf 1925227))) (node (node (lf 25840603766799) (lf 3391869) (lf 9002902910864219226148) (lf 25840603766799)) (node (lf 1482805) (lf 1144009971319816208) (lf 1482805) (lf 1482805)) (node (lf 14832836757) (lf 7896125303430559924288) (lf 14832836757) (lf 14832836757)) (node (lf 1657386792662171696) (lf 140754334187576) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5972860937) (lf 131954482479132) (lf 7969885260326791331908) (lf 5972860937)) (node (lf 499763) (lf 1080962874132037660) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 1130512367248523272) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 1130538762373087342) (lf 2072701) (lf 2072701))) (node (node (lf 15503581351) (lf 1080959579020197934) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 9371729710346070769708) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892515) (lf 1130531059349127182) (lf 1892515) (lf 1892515)) (node (lf 3244303) (lf 8707745983091911983112) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 9002803822876323872788) (lf 11208302727)) (node (lf 131403519221927) (lf 16912769148) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124496039062568972) (lf 7527136372163099492404) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057873069) (lf 1130511269750145062) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854089) (lf 89620801110032) (lf 1153030367398641702) (lf 26939175854089)) (node (lf 134702322573477) (lf 918844280247222288) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 8265105227498765598796) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248952497) (lf 140750642700356) (lf 17248952497) (lf 17248952497))) (node (node (lf 10478164998020038606860) (lf 900827138461597726) (lf 8781623065464292442182) (lf 10478164998020038606860)) (node (lf 2056371) (lf 13690830876) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 1130481581190922252) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 8707502788712033533960) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15637733513) (lf 1144013269854871604) (lf 15637733513) (lf 15637733513)) (node (lf 13758963909) (lf 7527172396562072010796) (lf 13758963909) (lf 13758963909)) (node (lf 7852564517) (lf 882790749048438804) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 9003074032256896827400) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 8707655913298387664908) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1144019869408149568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 139649520484396) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1130504671606538262) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3260777) (lf 7231952421693516349462) (lf 9597722763)) (node (lf 11215908654132681342992) (lf 139646432673808) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13624729743) (lf 131953475846196) (lf 13624729743) (lf 13624729743)) (node (lf 69826572574823) (lf 972874286937866288) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237015) (lf 112163272884240) (lf 8560181059691454447664) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 810734797835190300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 9298240000213807661152) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 1130534362850115672) (lf 16443547829) (lf 16443547829))) (node (node (lf 319523) (lf 810742501865848876) (lf 9076861061328427384936) (lf 319523)) (node (lf 4228309039) (lf 6715398556030482104350) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 1062934733606715404) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1157564759124345024) (lf 6493992579054663139336) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 1153003977508569102) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 13691543628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270279) (lf 7896071250339426730030) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960349040712) (lf 140754333909014) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 7969786163542802956324) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1008900880973791248) (lf 1466419) (lf 1466419)) (node (lf 12470512451469747699730) (lf 117659958689846) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194287) (lf 891813891691561016) (lf 16175194287) (lf 16175194287))) (node (node (lf 963857191810515078) (lf 94568939094044) (lf 8560172056890246201400) (lf 963857191810515078)) (node (lf 1515577) (lf 864786790262095900) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 1130485978969063432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 1071986464089030764) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15369412773) (lf 1135014320024813612) (lf 15369412773) (lf 15369412773)) (node (lf 1581121) (lf 131951999451166) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 747682759824424974) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 8707655911099364409352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1153051256509267982) (lf 1006706695)) (node (lf 1433647) (lf 1080987068958376032) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 9298167915131978907694) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 1130533259848810532) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448981879765196810) (lf 3539325) (lf 9076861023945032040484) (lf 9961448981879765196810)) (node (lf 64324987412517) (lf 1080962874132037648) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482309) (lf 131954281152576) (lf 16443482309) (lf 16443482309)) (node (lf 16175194349) (lf 1130522266879852612) (lf 16175194349) (lf 16175194349))) (node (node (lf 1261056275651919880) (lf 138549404860444) (lf 8560262135479863541828) (lf 1261056275651919880)) (node (lf 516147) (lf 918834384642424860) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1130531058946473992) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 140753864188020) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100617059360903) (lf 1135002774548742190) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 8264952087519248678956) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1130537656418992142) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 8560181037701221892104) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 8560117993903508357140) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 17046683715) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980237) (lf 8265042163909842763828) (lf 13758980237) (lf 13758980237)) (node (lf 139104396091621) (lf 1130522264866586662) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1225005488064806924) (lf 94562496643088) (lf 9076861025044543668262) (lf 1225005488064806924)) (node (lf 134702591025301) (lf 1080976068271767568) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 8855446073854818779212) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896691) (lf 1044943975603830854) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399822) (lf 1080953531370700830) (lf 1153049061244076102) (lf 10551960982613777399822)) (node (lf 1126004372394033306) (lf 1080981565829988380) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6510338079) (lf 738675560435449868) (lf 6510338079) (lf 6510338079)) (node (lf 141304358953199) (lf 5534689829625983565832) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416491657) (lf 900827140072210486) (lf 12416491657) (lf 12416491657)) (node (lf 15369609413) (lf 9298059827641410191404) (lf 15369609413) (lf 15369609413)) (node (lf 15638241477) (lf 1130522263658627092) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 1153052355618258952) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 1153002877862707212) (lf 90119)) (node (lf 15637815433) (lf 13087719478) (lf 15637815433) (lf 15637815433)) (node (lf 12027736550504451858498) (lf 112161729380396) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547845) (lf 1071941933398343700) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122313) (lf 3473761) (lf 1153049057888632852) (lf 1122313)) (node (lf 1450033) (lf 86863432089616) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 8855355988668131672116) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 1071947981182058534) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 98966985670672) (lf 7305739412282139934768) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1135024762163740688) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164807) (lf 9298239989218691383372) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 1130534361642156102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966579343) (lf 13087522846) (lf 1153055658313941062) (lf 14966579343)) (node (lf 4094074925) (lf 1144037459110920220) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 792718755963994124) (lf 1843423) (lf 1843423)) (node (lf 141304359002353) (lf 7305577260705321746440) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1597579) (lf 3375413) (lf 8707745985290935238668) (lf 1597579)) (node (lf 15772016811) (lf 1080973869248479267) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 8264952088618760306734) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 972862741730230294) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3244397) (lf 1153030366324899862) (lf 1155085)) (node (lf 11879702701) (lf 900806791724777488) (lf 11879702701) (lf 11879702701)) (node (lf 1843405) (lf 7527136373262611120182) (lf 1843405) (lf 1843405)) (node (lf 13503584177088541573166) (lf 1130533260654116912) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 5838725143) (lf 131954482479120) (lf 1153030368069730352) (lf 5838725143)) (node (lf 135801968418983) (lf 10603446300) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 139654083887216) (lf 15101272279) (lf 15101272279)) (node (lf 69826975162455) (lf 140754334449752) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1400995) (lf 918828892922937388) (lf 1153055660864077932) (lf 1400995)) (node (lf 8523341855) (lf 9297969747952281223198) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 1130537656284774412) (lf 15101305049) (lf 15101305049)) (node (lf 3187075) (lf 9002749773083725561864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 8560081961807954444302) (lf 10000343173)) (node (lf 95119232770189) (lf 1135019269370642508) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 109962840309806) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551784008) (lf 828752501791981604) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 112159649513604) (lf 3277175) (lf 1153018272636338212) (lf 112159649513604)) (node (lf 12282405043) (lf 819750793317302288) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 9371954895824997842998) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 1062950677531951160) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675913) (lf 109962102112284) (lf 8560262128882793775160) (lf 1543675913)) (node (lf 1405158271937331252) (lf 1080959575597105180) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810587) (lf 792718755695558664) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 1108015261108060268) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10846928735012479320070) (lf 810743601377476654) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1441187619047702576) (lf 7379481350381815316524) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 882790748645785614) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 7305739390291907379208) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 6789077440436839301140) (lf 2617368583)) (node (lf 25841409253391) (lf 1135030264486920288) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 7379517383576880857140) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478765) (lf 1130538757407031332) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911367) (lf 3506559) (lf 9076590809066900946982) (lf 96217938911367)) (node (lf 64324987297813) (lf 1080963973643681808) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854691476) (lf 117661166649416) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141303419347177) (lf 1071964473856475204) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 253979) (lf 139651063988252) (lf 9076861041537218084932) (lf 253979)) (node (lf 94905178124558540946620442) (lf 918839882200645660) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 1098963530357309448) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131228) (lf 1152998479547695112) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11208532105) (lf 918833285130780707) (lf 11208532105) (lf 11208532105)) (node (lf 1630403) (lf 7379517379178834346028) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 738675560972320788) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 1153030365385375752) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 1153011673955860492) (lf 77978150488493595035746308)) (node (lf 1044931881714614408) (lf 918839888039215168) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12027736550504384708614) (lf 9371909854331165917228) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 140754333892628) (lf 1892455) (lf 1892455))) (node (node (lf 13490004103) (lf 3162467) (lf 6494001593950499291158) (lf 13490004103)) (node (lf 35737416622097) (lf 100059182235664) (lf 35737416622097) (lf 35737416622097)) (node (lf 1958091) (lf 8265105214304626065460) (lf 1958091) (lf 1958091)) (node (lf 9298240007368016167116) (lf 140754334040102) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 105557613084688) (lf 7305793455477668479024) (lf 1220629)) (node (lf 31339772796951) (lf 16107044880) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 9372081008709192351820) (lf 135804116066455) (lf 135804116066455)) (node (lf 1675403390463279156) (lf 140750777180230) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1835166) (lf 1144003926154002462) (lf 9076861052532334362712) (lf 1835166)) (node (lf 8389107757) (lf 17046683676) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 882790748511567884) (lf 14967038111) (lf 14967038111)) (node (lf 141304358904001) (lf 1153002877594271752) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1089541) (lf 3424567) (lf 8707836057283482812428) (lf 1089541)) (node (lf 26941055131685) (lf 1135017070347386952) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 7527091332868290822190) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1062934734277804054) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 3244399) (lf 9076861016248450646038) (lf 42333143932939)) (node (lf 16174686383) (lf 1134993975837704208) (lf 16174686383) (lf 16174686383)) (node (lf 1974497) (lf 109963377180726) (lf 1974497) (lf 1974497)) (node (lf 16175194347) (lf 1130537658700693552) (lf 16175194347) (lf 16175194347))) (node (node (lf 47832447049751) (lf 138549404860432) (lf 1153051258790969392) (lf 47832447049751)) (node (lf 135801968320663) (lf 900814488306286620) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 698134917183275016) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421719) (lf 1130534363923857512) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10773348927599370608674) (lf 1008900885470511148) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114341567) (lf 109961766567966) (lf 17114341567) (lf 17114341567)) (node (lf 1843417) (lf 140754333827084) (lf 1843417) (lf 1843417)) (node (lf 3293443) (lf 7969741112153366380552) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 1153022669206519822) (lf 11074117765)) (node (lf 130304007577765) (lf 14362632278) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 8265060175009817395246) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 891802896575283236) (lf 15638241481) (lf 15638241481))) (node (node (lf 112161729912964) (lf 3187075) (lf 1153029267752779812) (lf 112161729912964)) (node (lf 16308953267) (lf 1080959575597105168) (lf 16308953267) (lf 16308953267)) (node (lf 14161584277) (lf 138550679928886) (lf 14161584277) (lf 14161584277)) (node (lf 62129856946225) (lf 1130537659237564472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5972877321) (lf 123156241842204) (lf 9076861034940148318264) (lf 5972877321)) (node (lf 12953526453) (lf 819754091852234780) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 882790748243132424) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 140754334613612) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952352403462) (lf 918829992434565166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575601) (lf 8855220876281263800364) (lf 12953575601) (lf 12953575601)) (node (lf 1925351) (lf 972862741193359374) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 6789149498030877360148) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 1135039055815114819) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 8855256909476329340980) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1130500274633703462) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 10938974224) (lf 1153022670817132582) (lf 783713206178758790)) (node (lf 93091568025196665124454420) (lf 963875879145439248) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 9372026963314640552008) (lf 1761367) (lf 1761367)) (node (lf 16175177905) (lf 1107993270875504708) (lf 16175177905) (lf 16175177905))) (node (node (lf 10478020865789331144716) (lf 819744752982736926) (lf 1153056757691367492) (lf 10478020865789331144716)) (node (lf 2056383) (lf 963882476215304220) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 140747891343368) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 6493893499862860808200) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15637815463) (lf 1008913530995081268) (lf 15637815463) (lf 15637815463)) (node (lf 97926681079912863791333380) (lf 9297978762848117375020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 792718756500865044) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 9002983960264349253640) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 7305703363693911605260) (lf 1335429)) (node (lf 1400875) (lf 12885450816) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 131952938975276) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 1130494776001740822) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3178857) (lf 7969786155846221561878) (lf 1006739467)) (node (lf 62126769446957) (lf 131948911755280) (lf 62126769446957) (lf 62126769446957)) (node (lf 1630351) (lf 123157382692916) (lf 1630351) (lf 1630351)) (node (lf 9298226494919463764140) (lf 1130511270421233712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925139) (lf 109964249595920) (lf 9002893910262034235440) (lf 12147925139)) (node (lf 65424633258023) (lf 17046683664) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076770979996205891734) (lf 138552827412566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 1062968269717995608) (lf 16980549861) (lf 16980549861))) (node (node (lf 1835200) (lf 783720904101576748) (lf 1153056759033544792) (lf 1835200)) (node (lf 4362592303) (lf 8855211861385427648542) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130522263121756172) (lf 1843297) (lf 1843297)) (node (lf 141304224555201) (lf 7969669054559328321544) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 1153052355886694412) (lf 4630585349)) (node (lf 59926672416781) (lf 1008918477656555596) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125765) (lf 100067235512366) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 1130537656955863062) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 3375473) (lf 6789194542823244169252) (lf 42334217707533)) (node (lf 132504104607917) (lf 900814488306286608) (lf 132504104607917) (lf 132504104607917)) (node (lf 16175079625) (lf 9298077847537477845046) (lf 16175079625) (lf 16175079625)) (node (lf 132507192058031) (lf 140754334122032) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532423) (lf 139646432993296) (lf 1153056756349190192) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 1135001672419213340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 698139315229851656) (lf 1007709) (lf 1007709)) (node (lf 140204310323383) (lf 1130538761970434152) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11611185285) (lf 11544059948) (lf 11611185285) (lf 11611185285)) (node (lf 12819226783) (lf 9298077834343338311710) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 1130485979371716622) (lf 876645) (lf 876645)) (node (lf 3449251) (lf 7305703361494888349704) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 1153040261392826382) (lf 13221798021)) (node (lf 1062946280693907596) (lf 1144031961552699459) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564270217) (lf 117659421818926) (lf 14564270217) (lf 14564270217)) (node (lf 7449976939) (lf 1044925283906158628) (lf 7449976939) (lf 7449976939))) (node (node (lf 81604190059559036492267526) (lf 3416479) (lf 1153030367264423972) (lf 81604190059559036492267526)) (node (lf 31339638579237) (lf 819754091852234768) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443449541) (lf 112163071557696) (lf 16443449541) (lf 16443449541)) (node (lf 1657386792527921200) (lf 891820488761327684) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 5973155861) (lf 1335324) (lf 8560181070686570725444) (lf 5973155861)) (node (lf 499755) (lf 12080021532) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 972862740790706184) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 140753461534830) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282290311) (lf 1080971124630487086) (lf 12282290311) (lf 12282290311)) (node (lf 17248559289) (lf 7379508371979579588652) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 1062934733740933134) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 9002893888271801679880) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 1153018271562596372) (lf 13355786375)) (node (lf 131403384971407) (lf 16912449603) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601153036) (lf 8855301945472603127860) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639757) (lf 891803996086911014) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175837705) (lf 86865915133968) (lf 1153040263003439142) (lf 26939175837705)) (node (lf 134702322573461) (lf 963880277192015888) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 8855401037858544992332) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464107210014896) (lf 140754334285892) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1302559) (lf 918823944785068062) (lf 9002983994349209714758) (lf 1302559)) (node (lf 1400987) (lf 1135019264605519900) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 698139315498287116) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 8781289765007005958152) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416589989) (lf 1144021519816441908) (lf 12416589989) (lf 12416589989)) (node (lf 125907840344261) (lf 7896107278036934131756) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1130511268542185492) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 9076861008551869251592) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 9002803818478277361676) (lf 1335431)) (node (lf 11745468587) (lf 1144019866924638272) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 9372080991117006307372) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 882790749182656534) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3309929) (lf 7969822184643240591382) (lf 11476770955)) (node (lf 11216124835161333678124) (lf 774706000279355408) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14966907023) (lf 9298239976024551850036) (lf 14966907023) (lf 14966907023)) (node (lf 69826572574767) (lf 1130522265537675312) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080563219) (lf 117653516083216) (lf 8707755012281399296048) (lf 2080563219)) (node (lf 101717107859607) (lf 819741997224149020) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 9372026976508780085344) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980596) (lf 1130537661385048152) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 352291) (lf 810742495423397932) (lf 1153055660595642472) (lf 352291)) (node (lf 4228309023) (lf 7527055295275178770462) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818524) (lf 1130533258238197772) (lf 193520556818524) (lf 193520556818524)) (node (lf 1157564759124213952) (lf 7305649318299359805448) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 6789140487533087719438) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 13690830915) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 105564793733166) (lf 15638012103) (lf 15638012103)) (node (lf 1621357445551800420) (lf 747687708499165220) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 8560081973902582349860) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1080958476085461008) (lf 3691421747) (lf 3691421747)) (node (lf 1761491) (lf 9298122883533751631926) (lf 1761491) (lf 1761491)) (node (lf 17114718443) (lf 1130512370469748792) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870386419851410) (lf 107213926793244) (lf 1153029269094957112) (lf 963870386419851410)) (node (lf 35737953558581) (lf 900815587817930780) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 738675560167014408) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 1130534364192292972) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99517413499013) (lf 1144008871808172067) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356228145) (lf 9298239963929923944478) (lf 35738356228145) (lf 35738356228145)) (node (lf 843843) (lf 1130494775464869902) (lf 843843) (lf 843843)) (node (lf 3383707) (lf 8781442887394336833544) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1153052356020912142) (lf 1543577607)) (node (lf 61026184060971) (lf 15033720928) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663051) (lf 9371954891426951331886) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1071946881670430756) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879765196806) (lf 3359103) (lf 1153051257985663012) (lf 9961448981879765196806)) (node (lf 33538930286629) (lf 12080021520) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832672917) (lf 138551351017536) (lf 14832672917) (lf 14832672917)) (node (lf 141303419363561) (lf 1044942876092203076) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1261056277933637652) (lf 138546787147804) (lf 9002983993249698086980) (lf 1261056277933637652)) (node (lf 516139) (lf 963870381587218460) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 1062934733338279944) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 140754334679156) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005875364007) (lf 1135014320159031342) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 8855247897879028072492) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1130538755930636302) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 8707754990291166740488) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 8781478922788425629716) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 17047249022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832738501) (lf 109963242962996) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823917) (lf 1044926383417786406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225005488064806920) (lf 107213926793232) (lf 1153051258119880742) (lf 1225005488064806920)) (node (lf 134702322458773) (lf 13690830864) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 123158993305676) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662515) (lf 1130531063107223622) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546511) (lf 1080950779504255006) (lf 9003074066341757288518) (lf 10671546511)) (node (lf 4362575925) (lf 14362001436) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 1130493675819008012) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 6051198663690790535176) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15637880997) (lf 963877534855512118) (lf 15637880997) (lf 15637880997)) (node (lf 13758931077) (lf 9371846803936382615596) (lf 13758931077) (lf 13758931077)) (node (lf 15638241445) (lf 1044920335634071572) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 1153055654153191432) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548871) (lf 3260711) (lf 8707538819708075819020) (lf 548871)) (node (lf 15637880969) (lf 1135007172595253302) (lf 15637880969) (lf 15637880969)) (node (lf 12027664485213765386246) (lf 9298077842039919706156) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547813) (lf 1130534358286712852) (lf 16443547813) (lf 16443547813))) (node (node (lf 4899020807) (lf 3490145) (lf 9076861015148939018260) (lf 4899020807)) (node (lf 35737416622125) (lf 94560953008144) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 112162266251316) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 1130534359494672422) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 107214463729680) (lf 7969822198936891752496) (lf 14161191059)) (node (lf 1098979476296204436) (lf 1080987063388209168) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 118211661586583) (lf 9372026965513663807564) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1130537660177088582) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 1134996726899245086) (lf 1153056757825585222) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 16107044892) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 1130500272888872972) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002337) (lf 7969660047360073564168) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335443) (lf 3424565) (lf 8560181039900245147660) (lf 1335443)) (node (lf 15771984011) (lf 1080973874818842696) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 8855247898978539700270) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1130522263792844822) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559947) (lf 3309933) (lf 1153040261929697302) (lf 15944059559947)) (node (lf 106114751783085) (lf 918821190502694928) (lf 106114751783085) (lf 106114751783085)) (node (lf 1974477) (lf 105565330604086) (lf 1974477) (lf 1974477)) (node (lf 13503584177088541540398) (lf 1071953478740197424) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 5838921751) (lf 1335312) (lf 1153040263674527792) (lf 5838921751)) (node (lf 135801968418967) (lf 783720896249823260) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384969) (lf 9372081028500401651824) (lf 14564384969) (lf 14564384969)) (node (lf 69826975162423) (lf 1062977065811017832) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1466531) (lf 918841537910636588) (lf 1153056760375722092) (lf 1466531)) (node (lf 12953575607) (lf 7527091324072197799966) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 1107970729880502284) (lf 1843421) (lf 1843421)) (node (lf 3195139) (lf 1153011673687425032) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 1153018271159943182) (lf 11074084997)) (node (lf 130303739125925) (lf 1144026466477916236) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564270277) (lf 9298059828740921819182) (lf 14564270277) (lf 14564270277)) (node (lf 16175145191) (lf 1130504672546062372) (lf 16175145191) (lf 16175145191))) (node (node (lf 918828891447050372) (lf 3309943) (lf 7969822192339821985828) (lf 918828891447050372)) (node (lf 12148170899) (lf 900815587817930768) (lf 12148170899) (lf 12148170899)) (node (lf 16443449555) (lf 131953610063926) (lf 16443449555) (lf 16443449555)) (node (lf 9372026984762366017710) (lf 1130533261190987832) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825393685) (lf 109964249595932) (lf 1153040264211398712) (lf 3825393685)) (node (lf 106115288719541) (lf 11677319196) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 1130500272620437512) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 1108015258960576620) (lf 1024123) (lf 1024123))) (node (node (lf 10847144912193109418018) (lf 819750800632234030) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1441187619047669808) (lf 7527055302971760164908) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 1130511268139532302) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 7969822176946659196936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 7969669061156398088212) (lf 4764852231)) (node (lf 61026049810447) (lf 16107044931) (lf 61026049810447) (lf 61026049810447)) (node (lf 1925323) (lf 7527091336166825705524) (lf 1925323) (lf 1925323)) (node (lf 68727060930637) (lf 140748495478820) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480967) (lf 3539327) (lf 1153018272770555942) (lf 10671480967)) (node (lf 93089501971846011145191444) (lf 12214255632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098997070428668052) (lf 123158724870216) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16175177961) (lf 1130534361507938372) (lf 16175177961) (lf 16175177961))) (node (node (lf 1302683) (lf 774708756708950046) (lf 1153051260133146692) (lf 1302683)) (node (lf 1564851) (lf 12885426204) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 1130537656016338952) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975724) (lf 5460875831733246869512) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15637733541) (lf 918841538447507508) (lf 15637733541) (lf 15637733541)) (node (lf 1663171) (lf 7527091331768779194412) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1130493676355878932) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 8560262102494514708488) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 1153012773467504652) (lf 1106053)) (node (lf 1044936279761125512) (lf 1008911880586788928) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14430052551) (lf 8855446056262632734764) (lf 14430052551) (lf 14430052551)) (node (lf 7449944167) (lf 738675561106538518) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004101) (lf 3195235) (lf 7305658333195195957270) (lf 13490004101)) (node (lf 62126769446959) (lf 109955994845200) (lf 62126769446959) (lf 62126769446959)) (node (lf 1663119) (lf 8855401024664405458996) (lf 1663119) (lf 1663119)) (node (lf 9298240007368016167084) (lf 828759098861748272) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1946329107) (lf 107215269134352) (lf 8560172052492199690288) (lf 1946329107)) (node (lf 31339772698647) (lf 1135039055815114768) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 123159664394326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549875) (lf 140754334302278) (lf 16980549875) (lf 16980549875))) (node (node (lf 15033958558) (lf 1144001175226966046) (lf 1153051261475323992) (lf 15033958558)) (node (lf 8389107741) (lf 1144052852273938460) (lf 8389107741) (lf 8389107741)) (node (lf 2089183) (lf 891797947766325260) (lf 2089183) (lf 2089183)) (node (lf 141304358772929) (lf 6124994647185017716744) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 872488965) (lf 3277113) (lf 1153040261258608652) (lf 872488965)) (node (lf 24741897609229) (lf 1144024264971190339) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 7896026214343152943150) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 1130533258909286422) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 3285391) (lf 1153052356557783062) (lf 15944059559941)) (node (lf 132504104607919) (lf 783720896249823248) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101173961) (lf 8265060179407863906358) (lf 15101173961) (lf 15101173961)) (node (lf 132507192090799) (lf 1107982275759226928) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488019) (lf 138546787147792) (lf 9076870037741356564528) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 918828887084204060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 1130480481410842632) (lf 778333) (lf 778333)) (node (lf 140204310421687) (lf 1099005862830047336) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10773348923200854310916) (lf 1008913530458210348) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 7896125284738862252062) (lf 12819292335) (lf 12819292335)) (node (lf 17248821465) (lf 698139315632504846) (lf 17248821465) (lf 17248821465)) (node (lf 3326211) (lf 9002758780282980319240) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 1153029266276384782) (lf 13221601413)) (node (lf 130303739076749) (lf 14362001475) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 112161863598126) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145161) (lf 1130512369127571492) (lf 16175145161) (lf 16175145161))) (node (node (lf 1171471) (lf 3219847) (lf 7969885242734605287460) (lf 1171471)) (node (lf 16308920467) (lf 11677319184) (lf 16308920467) (lf 16308920467)) (node (lf 16443400341) (lf 139650191573046) (lf 16443400341) (lf 16443400341)) (node (lf 62129856913457) (lf 1130538758749208632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5973155863) (lf 131952334995484) (lf 1153051259327840312) (lf 5973155863)) (node (lf 105565532897460) (lf 918833285130780700) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 1130511267736879112) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 1130537662861443182) (lf 2056435) (lf 2056435))) (node (node (lf 12282355879) (lf 918841538044854318) (lf 12282355879) (lf 12282355879)) (node (lf 17248559295) (lf 95669054717996) (lf 17248559295) (lf 17248559295)) (node (lf 1990887) (lf 1130522263255973902) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 7969876220142187741192) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 6789194534027151147028) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 1135039060579942512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153092) (lf 100067638165556) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016382146554406048989228) (lf 1130504672680280102) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9346855575561) (lf 4496523280) (lf 1153029267886997542) (lf 9346855575561)) (node (lf 101716973740181) (lf 12885426192) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 138551887888456) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248952553) (lf 1130538759554515012) (lf 17248952553) (lf 17248952553))) (node (node (lf 10478164980977407000588) (lf 864780749256523806) (lf 8560262136579375169606) (lf 10478164980977407000588)) (node (lf 1466539) (lf 1008918473160097820) (lf 1466539) (lf 1466539)) (node (lf 1810637) (lf 140754333794312) (lf 1810637) (lf 1810637)) (node (lf 2089087) (lf 7305550239107557474312) (lf 2089087) (lf 2089087))) (node (node (lf 12416508041) (lf 12080930868) (lf 12416508041) (lf 12416508041)) (node (lf 11953940559313576148996) (lf 7527136367765052981292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 1130500273425743892) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 1153040260990173192) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 7969786150348663422988) (lf 1597573)) (node (lf 3154485291) (lf 13087801408) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 9372026947921477763116) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 792718756635082774) (lf 7986864231) (lf 7986864231))) (node (node (lf 5033271307) (lf 3211625) (lf 9076590800270807924758) (lf 5033271307)) (node (lf 62125695672337) (lf 229392) (lf 62125695672337) (lf 62125695672337)) (node (lf 1958111) (lf 9298167918430513791028) (lf 1958111) (lf 1958111)) (node (lf 9298240007367613317292) (lf 891809493645049904) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12147925125) (lf 112161125400592) (lf 9076680886557006659632) (lf 12147925125)) (node (lf 65424633159703) (lf 1144052852273938448) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 139652339056726) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461493) (lf 1130533263338471512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1335331) (lf 783720897659125804) (lf 8781713156148537688168) (lf 1335331)) (node (lf 4362592287) (lf 94568603549726) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 1044920335097200652) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303419248833) (lf 1153003977105915912) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 6493920524759159963662) (lf 1409392645)) (node (lf 59926403915789) (lf 1080976071694614604) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 9297978763947629002798) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1130538756467507222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932933) (lf 3408241) (lf 7231916400593078714404) (lf 42333143932933)) (node (lf 16174817457) (lf 918828887084204048) (lf 16174817457) (lf 16174817457)) (node (lf 131956429390024) (lf 9371864823832450269238) (lf 131956429390024) (lf 131956429390024)) (node (lf 17114734831) (lf 882806692436803640) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782210711) (lf 89620801110044) (lf 7305793459875714990136) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 1144008871808172060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 1130484879457419272) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 140753058881640) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15369347237) (lf 13087637548) (lf 15369347237) (lf 15369347237)) (node (lf 17114325167) (lf 117658348077086) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 738675560569667598) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 7969786148149640167432) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 8707908115977032499214) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 1144031966183538774) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15638012041) (lf 8855446057362144362542) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 1130531060825522212) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961376916589078724614) (lf 3473789) (lf 1153040262869221412) (lf 9961376916589078724614)) (node (lf 64325255864371) (lf 864790088797028368) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564237461) (lf 117660629778496) (lf 14564237461) (lf 14564237461)) (node (lf 132507192107241) (lf 1130512371275055172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5973155849) (lf 548892) (lf 9002902928456405270596) (lf 5973155849)) (node (lf 499739) (lf 1135006070465789980) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 1130522262853320712) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347516) (lf 140754334629998) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15503646887) (lf 11678277678) (lf 15503646887) (lf 15503646887)) (node (lf 17248559281) (lf 7527082324569524437036) (lf 17248559281) (lf 17248559281)) (node (lf 1925315) (lf 1071941932995690510) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 1153029265873731592) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 7231952420594004721684) (lf 10134610055)) (node (lf 131403384938639) (lf 16913031292) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601103884) (lf 105565196386356) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127639725) (lf 1130512369261789222) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035244958226898321416) (lf 107212987154448) (lf 8707908129171172032550) (lf 10035244958226898321416)) (node (lf 101716973625493) (lf 13422362640) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 117661435084876) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1990771) (lf 972886381565771846) (lf 1990771) (lf 1990771))) (node (node (lf 10551816850382935736334) (lf 918841536971112478) (lf 9076770970644182138950) (lf 10551816850382935736334)) (node (lf 2056363) (lf 1144026463994478620) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 1130484879725854732) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544365527102) (lf 9002650693891923230728) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879620745) (lf 864791194952532022) (lf 11879620745) (lf 11879620745)) (node (lf 13490495621) (lf 8265042159511796252716) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 891797948303196180) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 1153051256106614792) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 9076590794773249785868) (lf 1597575)) (node (lf 11611234443) (lf 918844288233209928) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 7379508373079091216430) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1130511268676403222) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3342697) (lf 8560117995003019984918) (lf 13624254603)) (node (lf 11216124826914795126800) (lf 783713199668314128) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040648847) (lf 9372026952319524274228) (lf 16040648847) (lf 16040648847)) (node (lf 69826438324271) (lf 1044931880975925296) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838659603) (lf 123156241842192) (lf 8781541988576371720240) (lf 5838659603)) (node (lf 135802102669479) (lf 918821190502694940) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 138553498501216) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 1130538760896692312) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 864785697394393132) (lf 9076870070726705397868) (lf 417827)) (node (lf 8523341879) (lf 7895990176750040891422) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818520) (lf 1071941932861472780) (lf 193520556818520) (lf 193520556818520)) (node (lf 1157564758318907584) (lf 7969732104954111623176) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 1153011674090078222) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 13691805772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512009) (lf 7527172397661583638574) (lf 13490512009) (lf 13490512009)) (node (lf 13282160193960349040712) (lf 1130494776941264932) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552835723) (lf 3342709) (lf 8781442902787499622436) (lf 112711552835723)) (node (lf 7717953587) (lf 11543085072) (lf 7717953587) (lf 7717953587)) (node (lf 1990867) (lf 9371909859828724056118) (lf 1990867) (lf 1990867)) (node (lf 16040943791) (lf 1130522266074546232) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870385950048390) (lf 95668450738204) (lf 7969885253729721565240) (lf 963870385950048390)) (node (lf 3825655861) (lf 918829986595848220) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 1130493675550572552) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 1099008061853302892) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 125906229502117) (lf 1144008874291871788) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222010417) (lf 138549069316126) (lf 35738222010417) (lf 35738222010417)) (node (lf 843811) (lf 792718756098211854) (lf 843811) (lf 843811)) (node (lf 3178761) (lf 9076590792574226530312) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 1153055654555844622) (lf 2617319431)) (node (lf 26941189316623) (lf 15033172035) (lf 26941189316623) (lf 26941189316623)) (node (lf 12175328511995280900106) (lf 131953073193006) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9224444023324234301610) (lf 1130534359360454692) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 3383707) (lf 1153052357497307172) (lf 96217938911371)) (node (lf 31339638464533) (lf 1135006070465789968) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 139650862661696) (lf 16443285653) (lf 16443285653)) (node (lf 16175194345) (lf 1130531062973005892) (lf 16175194345) (lf 16175194345))) (node (node (lf 1261056277933637640) (lf 138551552344092) (lf 1153040265016705092) (lf 1261056277933637640)) (node (lf 516123) (lf 1008906378532012060) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 1130533257969762312) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 140754334695542) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486322024707295297670) (lf 1144009973803499566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 140747891392526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 8781541966586139164680) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 1153022669609173012) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 1144052854756982908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480325) (lf 9298059832039456702516) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091597) (lf 1130531060959739942) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1225005488064790536) (lf 95660598910992) (lf 1153052357631524902) (lf 1225005488064790536)) (node (lf 828761849185206420) (lf 1135019264605519888) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415303) (lf 9298167931624653324364) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 1062958374113345606) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095703) (lf 1080971123556745246) (lf 9076861042636729712710) (lf 12819095703)) (node (lf 4362575917) (lf 1144031961552699420) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 747682759690207244) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099733975230) (lf 6124985639985762959368) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15637717129) (lf 1080963973643788342) (lf 15637717129) (lf 15637717129)) (node (lf 8412634141899923931268) (lf 7896125292435443646508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1130531059751780372) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 1152999579327774732) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p39625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c961ee861d09de102a991c4bd0a314be697c880aa643049c205531fa416215297fc8cf25fd4c7643e8808a6374b2442353198c561dec96093178baa1b1a98ac5e30c814c4e9868640a6231904987c409261b4a3c44a530b84c20722984c3db0be20fba983c7c70a2f20e442e8408880f0f7420345158a2a151c28b5305897a144a981c6fb0c0a177a980c3db119e00d497fc84907dd4bf602592baa5f70c5c97352f99072227c31e52f78c3a13d420542ef8096008404e82ef06f51f1643e87c4866f18c403a8418866b0cd41b38336a58b010c96252f580c60254006528783324a1a973c19b25cd4bce09f801301214bc60cd831103964a7432152ef8336097c0e480d525db20143e9c8c30fa54bae2808418a5d3004c0078138a5cf185403481caa5cb05943a48579074a1dd48e18178a4271624207850e8d2f0edc9094141889217ec328413d8282006c09e4693820604622e2c6970b8a1a4a971c7470ac602d493c866d047a235c409c8bb1025205e4228816a5c3184c32052df842e09ba96ec60903814b6e196832104154b662668558a5af026c06152d58df61c72969c6050e394b461d7832ea59f040c09d4b6f816a2dba966c839113d4b2e17a8118a59323344298408835f066401c8237035d4b1e04d80eca58b026c06347438e9a1d2c3ce473f8e7e173c3a152c38346077e31981de88ef0ea423b48e791ce20de1b28845106d238e18d88e3105b232c41652c18c561dec39e52bf84a6096410f80c4a57b1cf439d832d0a214aee04d80c4a57305ac06252b7897e1c12177c2ef02314ad60d2821f00554a6e030929aa5670c440e552b1803a177a957c62108130f7420452ad87ba01b420552ab80be01b47f052a98ff622f645788bca54f0b141bd52a586ea0942951c1a30c5e177a950d1d30f7d1fde04587f7119e1f0244cc8991043230c410529f8c7e072494ed1d311292076466881ca5370f7420492998116214c46687bea52f087413c52959d9a0b7c70451cd8e8e4732949c5df0e9e1bfc2ac48d3889a19423d9c8d30f6622042cd43ed87b60fb2948c3dd08094a3e4668852a51b06640d747578e8e1d5a945c07101214a26105821303a202423aac7470ea94a1e16f85e9007a06c2942c5e708521902941c21d014203b2940c7190ed103362c983b90f0103260648011019949d693a859aa4ff1d342c587370efd49f60b2839d024605e292cc39524b149ee38a870f0bbd49e61c6866d0eb549de2ce9275878a49c6443888910811dae3a683ad0b0e1e3c3bf862b0ada1dac32b87a88a67161c9384477843a0a9c13f447388e614cc23b52738ac6199c8e652718e9a1e3c937c3ad0f0149b62b9876a8f531d2c3b4876b0df617fc2ef447b801a1ea43d3409f813e11ec063526b8b3a1ddc934d1c110fd1f7646587dca4cf0edc3c152658d9e183c32152638bd206ba3ffc3e50ffd498627f841889b7132c26d8558a4bf0cb491b52358e5616dc3204007800e000491a525d859a0dea92dc3e5087a189c20c525782fa495c076525987060f1292bc021027549564668894a4a70f245b99251816a2cca927c103027d49361eb924b8b62064a3c1c74d0f0520be457882ea4930f8c0d080550055491e2b78558a48b48fc32048a9919a22a2921c48b0922141c2ac52419bb2375c2ac523fa472225a91ec60900aa0ffa427c87d109d48ee0be8139004203b291cc8cf0fed48de37d87408fff140421d84188f631ec43ff40a382d6028a91ac5e70c8248ce8fd83ee90eb22bc43a512f8c1e1844897522b836a00aa90dc49524551fae90d87eaa4631a6413f47bd8fd61ef4917c87f0b3948b63018690a457124c13f52298e9a077c31786330f05489e0d181dea44b042409c5223820604e2910c21d054a09fa90fc6c5243b03ac13f521b91be21fa90cc0eb043a09fa90bc56f09c54856439859ca4271d342c786c50f0148460d1863503bd483e42587cd91861f32452c8c3114948363a5876aa417233c4245209914a230c425486f91be21ba903c7a51101204646a881090e7472c4404871911221ca3dac7b510e1481615583d8a407213c43e87fca40315cc24451ff904e232c3f151fd800e00042f383ed0c8247ee42488cf112d22d645a86d2a3f3087413d51f78c4a19428fac21d0d1206dc12951f38f72236246ec0a50cc247b245cc62b0e7922d646e88df11691ede3db88b8a3c30e2c8f051f1a38223428f7c1a5034e0dea8f6c21d04a947ae3a5868b0ed9475e3a391d6901b47641e147e1907a1e9646a87e084371e94406821aa3d306cc12851e787ce0fa42ac4913922a244c01551e5821a1c1c27251e38cd208f28f0c5670cd21d6a8efc2c523bb08741bd51db82c6159c0b851d9a39620f28ebc5670eb147563fa91d3919a2002421d1b9078d1eee3dd8842911b1e9444685c0a3a309bc45a881991be20628e7c4bd09c94736369875b116e472e46a88d2a393059414c8397078a05ec8e3c83b238b237c3f551c391ca1fce44487f2a383237c46e51bf814a09528dec5c1112a233444651bb878a46e646e88df10751ee63dc87e6a36f058c0588173236b03ec8d9c7e111aa1f5a1e4c3c9180a02cc55f43c9816202e457e43c787920d441e351b182c615841c081708b4305942bd839702f1167e2d0852f0b3d46be1a08393078d46b632f83750ab1) (ReplayFast.packedGroup 6 0x189c20c52e380da4cb23d3c0f10f4d0bbe0b582eea57b18cc95e52cb80ca4bba94fc07725e54a0630a92f0a4e71d1c93951b7871646da93cc04b2641498e30a929e8a13178c28452578c2a4ea291dc619265116e603585b8a45301b49b751f5871a4b8a8f1c0772475478603b9256a35b068c91448df8ea246b246ac38d23c5234e1f193c2919f01f49d948cd88464e52465c05b2735231636693669177017c99748af87c64c0a449c06d26bd22461ee92f6911301b49b84887820a4b2a43ec19924c521ee3a392788ed71d2c94045338ed614ca43cc5fb11a505c60b1817082ef05940bb417b82ca05ea3aec7470eb906b60cc81ac835706640d541b1833206c20b9c16302e505b60b1816c82df058c0b743f187b60fc20bcc16502f107360cd81cc838b066c0e2440b87ba102a0e4c19b0391071e0cd81c68ee71d243b947798e921de23bac7490ee91dc63a4877090ef0a948fa486d8e8e47823acc7470eb110361ee840c8eb71d1c3ad47778e921dda422c42927691fa642287e88fb721143ed48699112221a41cc88910d11ebe41c87ae8f8f20e43e347ad90fa1eb242dc87d10b5219e45d886690bf22ec42f47d991761f62413c8cb104d208e46a882286cb23541b2486591aa2192419c8df106520ae46f882a90c722bc46242c3919e0b0a3e5c8cf0f9512ee46684ba8f5723343d547a3919a1e8a2e0c8930b81218644885c08a7721ec29d483390ee14ea411c8790a7512ee43684ba88bf218c22f47ab90c2117a1b2c83306c90b0e41182c2801b1eac00647a38f4600323d6c7ad00191ebe3d7800ca69f019c9a7533380da4cca9a4c42526914b760d092dca56f1d3c95b41af8bde06ba957c06d255d49b63a5926ca4df1d3493747ff80fe1ffa085c16902151c163a7870484530694114477d8e9a1df23bfc74d0efd1e063a68780838306840e0465f8ea2197a3b4c74b0ed11d9e3a587668ecb1d2c3b2441987ca1062168c1a705a1061e0b381868edb1d2c3b651d7871e475a1ffc3e307fd499e2c79266a71318c49c4527f876649fa066c74d019948460409210a47b0f8c91e51eb8ae647aa9e1c48107fd4f061b783690661101630983dd262610129dfc4bd0a1d4ef61698692a7571be4386529d88524eaa91bc321246d072e30a819b253a072a9ddc42907dd4ee6367863ca76f025406c53b5807e0fba990c1190042030a19bc44307ca13fc19b52558cae1a328efc1750325231e30993b524aa4b82429c601118d20060cd861307ba4b8444a88cd1002214c99081ca906b0ebc8ef47e78fce0d944448834a767040c9d9480b9072202a9dac19b07ba200442981cb267e102a9d9c32d027d4ec61ea8192a75f01249d6c06f01214e8631593a0a53f066c13086cf253d145e3098516a75700fc97f9284a7534acc94ed29d0c814e9e987863e87df0f6c2f383eea73b1f841e052d987ba4e7226ec4dd25b1227e308889ea74b066c13481c8a5ff225c1ed85e725fd4ce61ed85e726714e8e0cd81caa6b3066c30a9358a653066c9a7826926514e863bd873aa73f03bc04541df80fa068c19681dea46b184c20440038006022a44fc89f119248d2071c0e300554e76278840aa617066c985539b8c2a4cba9ccc5e70c1e1b3c31f539781ea022a9cac5e525c14e4e309930ea4670f6c01a9232a72347ec970538f8ebe1a32966c7c7259a18fa9c6d2cd0f8d499e36292668a131b4431f45058a1214129c5c80b0b8220e444952eb80fe4baa264c4c90ab1127624e8558a7130f9403f850d083149ae2bc926aa70f0eec0c548a3919e228a9c2c4610ab14e0e2f8870c918703643e7c8cd0f9d22b646188aca6cf08d42f6846d26cd4e0640e829ea6ff106c048537d8d4622ce405883911654dee95986f9117f202c3868839117d4de60be813aa6ef0124048483191be20c41b253418c4e4d02997c19b265d4dd637d873aa6df13c49b753738bee195c36b8690a6df0f74310936f26e30c3c9995369808a0242275d2ed01b1139e273853f09d54c9e0369368a5eb01b499392b28f4f1884036819b07ba025412f92f50f5e1eb43d3883910fa233c42e88090fa2102c0e6812d01a94dbe98e840a90af1024424c0d90fa6215a2a4c54f0a92143a121c849119e01b4121481d903a20029b6c04301214d6618781ca918f0f8c02793588b7316e42db85b309ea4bdc189885b118e1caa9b5c34d03154da6992931d2567066c95953678caa19ba9b2c7010e794d8e276873ea5d7189c1f2844125d512161f285fb009e10dc1ff8485005613042ac53618ba2174c015535f87ba0c5c97b9333263b4c7442d535d8c3a10229adc3e50bee013c21b9359890e0ffa9a0c5fb268114162828558a6af05f409e53558b121562993d32710154d4e1ed83eea4c30f94312844124c14d4630c86a2a69f1864204534d8096031228bc51710154d2e0308408a6930184992432b8dfa0dea192c32506560dea9a3c5b32535223e467888f0b81231e43e88c691832334460424390aa4aba04ec04b013a090c06153458336017c959c61f25654d0e32b8690a68310dc328533f89da0c2409f533d8c424a6a99dc3db267300d41f75337844a0dea99ac03526114cce0cd862103954cc6018929aa65f097c0e4532d87ba066c31081cb08164cae18484ed0e814ca642d931d03914c9e41c885d255d)) (q (ReplayFast.packedGroup 6 0x45940818041210e4d4c42887b103620b7ca29545b80da18849855459a7fe1fd299fc07128b2200c42a81f321f601b43109333267e102aa2cc071241650b497bd2f722c950fe03892f788a20242965d0db0c26108c2f492f7259645343208897112a482c91c928f250e421ca169165287e0b84a2bc4df234550fe0d8800108114bde9ac912b005a01240219165206208c4a1f52cb8846184c0389359225602440f790fb00da4b2c2259164a59701042f4943f26a6211c90591d3112e0724145863e95db141c8bf87a7231a07fc8cd8aed03ca43ea576c047084601c40368aed210e040c04888c70896179c8b24aed808e184c038929d22ca112c048450b83e24532283c7a700e246349ac912b259600b402480470086459486d903104624bdca1f919b25de141c28582310bea3d247a29203251a2bb43fc87fd20b22084427848b092603c41f88559233e11ac1318569053e1b2425b543f8852480a97bc41b24054b2ea2287a695531b3ca2547a7955245fc03a87a72062010ca214aa9a15a2aa482c80630f4e40c48c684f125964bdc87d81f323360794309842321b6102c2f49456a5ef13c4031804326b244ac12f8621287e466c97b84f108161074a20d1650bf6234aa1fc62108464bcc20552cba15a13c482c806326b244ac20d84572336184c205885d10164b2c99790faa5974b2c8564aa9a15a463455490db2882106ca1f90fb03e6466c2f4843f22fe01ac27886130816515e98692e0a87f106c0348aa921b64d64895943f040e466c2f4926328ab12648cf54418f4e40c4a1bc06f26d94f5631193d4955307eca1f47a7a15a46343d39059155250daa1ec047012150de0379436a40717d4946920326a52bb620e94389553463420d90ad26b244ac96590fb029e45340fd820721b6466c01c823110fa50f43fa47a7a15a46349ac912b012a03c457687a702ea2aa487d92cb83de50fa554d35922564b2c310861522fe11148cd47a795da106c9ac912b01e242b48c6843f22fe1454278814f1552453408e94410f4e07bc87d5441807207ec86d4aeda6b244ac07880cf014a42b48c68aed288242b4a27851f1605513e57a812515492bb68c6944f15ee4d648958aed2831514e103914c95db0da41da83ab04aa147c55c8aed050e2b2aa27d0ad231a510628a8075286f02440228149210d239e4738772a6b34d64a1b52458c2a4912a19d14d07a6469a9acd3592882421c102820103ee466c8a690db0c2a4a1c91f9432a75f08ac125887d21b54d669d7905900ca5104843944f04024534a299165007e07dc86d85f505be06c43fa91d3040a466c30a9359083e0724856917f04d21ffc316919ea8a7514c0fb90daa8a75104843841b289e08048a684d523460b8c9d7905900ca00f42f981b10fea474ca288205233551469bb935900e242b2a27d3af20b20194a209087231a08148cd84230c2a45fc10081f7229a436c94387f523a60724134944b8926467aa20d44b22fe01d4a20918d08864da2a25d3af20b2019ca20918d03d643eca259369040201c410281f7229a42b48cd90db0bd2513420f84d722c9513618781caa89751048c6844f22ca11648cd93af20b2019c20d9312a88301149d79059288242b40388103288a45fc0338091083608140f581f7233643ec86d85e9118d51262c4850ea88f48e40d8544580e2510e21f8090a8830804a1fc14f22994ebe102919b275e4594a1f841f287150fe0fb90db040a466c100914d03d643eca1f8045210e4a1c3fa93ff28714ebe102919b288207ac87d93af083610e48bf94012865510630a9436a87f01bc048820503d6466c87d861528662254a1ed3ff087e45faa1dc5ab234d50e624a917ea58b01042f4863f112e482c91c83ed251a11ac11592c4a86f07ac87d5435890212daa19c1f72863436c2f48640a85f127c8cf542d80824d4aa15c62100da50a6130935ea84f09dca12c62f244d132626984c8a8470f5c0c852d980d64b6292fc63324bd50862cd8823110116d62da941a9093019c9a782631091507e11285dea3bf0eec8ef541d88c211a406240dda3f6190a06dc0dd000a036aa0dc2630d4550662c881868c7747ec31d54178b2a064a907c5ed012a00ec11a80bd241e0fb2a0ac51d1a21504e30a93e0a8230ecc1bd540f82460732a06c5950319502e2b68764a813180434654078f4a46c2a02c06926b10bee17d84e0a807190ca00c89527ff4a3c95753138c2610242f39312a7fb179c32053fb8612072a457c657115d4fe608a810aa7ef179432053f58df64e829f9c18919a14fc69d1931d08154fbe093840aa7db062c15880c2a7d7179c93153e98b220ec40c3400d801a03629f3c04927cb17ec1ff53e3858a0c029f0c25f25d94f7e092840ca7bb012403a8090a7b700fc98453d9861e4e529ebcae3025a2bd29eac6dd0ca14dd631293748c8b16cc1f6400d8fa60032321c6450b66190a9e9c07525dd4f462c9818688cb119405153cf9c9a393c2ac53cd86de0ce29e5d3a30f5a20229e4c7a3108d4f1e9d985e7007e4f1644b93c3a4164d4a9cdc06527354ed630a81c8a767179c31f53a98c5a10629cad2af26e34c74999536f8bee19429b3c06726054d7e97992aea65b179432253298c020ffa990c26925db036497681c8a6074abc31092f784be4bce42e880b03914bc631a8418a5df) (q (ReplayFast.packedGroup 6 0xc362fa9352801311647fa929f22560c3407a9031001212548bf946f233e186403086a7285243ea353c4591fea16ec8b2849522fe51bc03081e721b61a9c461d2c90fe91a9e2fa84591fea00d40d8928d05a608ac93c908728ca142a2ddc5fb0892126a186c00908b23fd4186917f0b761094210918d22ca135c84384591fea051485686a582fa1a6e2d6818c8b77467c186917f253e44ac2dd942b21f516ee8cf830d22fe186422c8ff503ce436c24ec0332535126e02788d2890b00d494d443788ea0ef6433853a861b125400442dd8bf610da161c49b093908fe30d930a80134a7c895919f08b23fd482c8009229a08fc8e9809903e243ea150c04b018508fe004914d047e11647fa929f225603cc02d919f0f7e1f243fa808b054240c404a82c3210e51748bf861903e24f8487d42c3854240c420d84591fea3d247a282c322ca1084215917f231a16b429684fd09161322161c23f0bf6014c0fe83ff21b611ac11880bc8543106c11f946f22fe5174843804b03fa436ca20946f22fe517484385f503624a34169822b24f108fe22c8ff5006607f486d400988b23fd400480350062459484384d728a90026461903108b23fd494f912b01e6467c131805b26421f043df923923a64a3c454809921f618a411f917f087a00242dd86c903ce436c0058093234508fea37934e8133186c45d409385c251e2005c5f90ca1002694f912b233e3d1c7a1826308b23fd407988c300b64c843e087bf11521f0c41087cf01b603640058009013208fc04991d3247240c47a48f450b020e9434d8775265e238487d81a30102079c86d8491091612148b285f503620b7416a8364847f48e414f82a10b760dfc1de85810eea2384472881106ca1fcc11f82d502f206c418685b7058516ee35285bb0d4d230e22c8ff5253e44ac079919f04c6016c017809511864c8622c8ff50116055c0a58151231a42b484392eb09ae45fc2109164a53f467c22c8ff527da4a7c818820303da453487d861b28fa51b482c809501de4c82a36d43908b23fd4212842128d951f68cf81ed21f6186c101914d03f2436c22c8ff5253e40c401793ed0de251a482c849522fe4b24423815702a2463484384530b5a135c25b916508d651ee2fa83eca8d3186c01780ef28d151e62f981b0a8ef1084204547588c6197aa39c2c5066551c6a30917ea7db11647fa805f03da43ea94fd19f08b23fd410181ed229a43ec02f814b02ae05449f690ad231a421c82c92eb009645fc94f923aa8df11647fa929f0842013c8b253ed813611647fa814b02a242b4843817d00964fb2a36c15122ca50fc8c6546b84b603b2a34c26901164a840e445078a0e42b2a33c1532319518e42d8408a8c3125482c545d88b23fd40a28153215a4bac8c648c391861efaa2ac15723194d6622c8ff5029605148a682f7210d10de21b83fea53f11647fa841b08425102283c145210d1166283929f08b245fc03a844326d9116622c914d26b2184ca2a535988b245349ac9455840e466a9acd29f0086141c22c914d26b244aca2a801900e601bc87d90592736200c91c81fb21b6517420f91650902031c26b822b210e00f443e545d8a0e4d64895945500e643ec037905927361154404885b00b2102c276943ba87614b2a2ad29f0086024422a8506a53f11648a681ef21f64d64895929f215a01a4103919b0c2a07ec86d9031007208c443e87f523a64cbc82c81c904c2515294fd03108b245349ac912b03f6081c0f790db233643ec2f4861528a61fd48e9939b20b2141c22a929f2871512e276937f8b5a14b298fc46b08124c7c1f6463b8c760fb2554c06528b911669bf90fb08b2188430d944b22fd11665548458a8a700e4118928c9553141c55490db0be617d4a294aa9955207fc8cd44599552466c9bf90fb08b242b4a178803247251840ff90daa8c3141ca31916509aa135c8d1908705c65182a31d4670a0d1166554919b26b244ac9bf90fb0a0e4bac8bf806d08b2416499788032472518c8b281ff21b6519ea328041210e06c417084d92345519601f82df0361518e554919b0a0e135426b91a3210e07fc17190db28c300f40d844599552466c28392eb22fe11649bf90fb253f01b403893592256024401680470086436c8188231251a1fd48e9928f26660c2494f945189da1032a17c069061e4e8a554d35922564dfc87d85070c2a51448bf84431552518431e889523a64e6ca17905900d2127c856919f0a0209840e38309253d518628385e728bf1794a29d16509aa468aa17c6152736072482c8261285d51469bf90fb0c2a4d64895850700da514c8b284d5089e468c2f2937728a201bc8e99059112a18f436491a70b5612dc240903128bb025407893e0a8a74dfc87d931180da18542f3841f26214dfe28384550a0e079486d937f05c20b7c8d1944789b2421aa1fc4d7210d4dfe0f9919b26fe01cc048537f8092011c8b290db0bce4d64895804126aa06c48bf92391552225c31e860f28954d56020841f036248fc970533fa88e225a44cc29f1132190a97bd239112e18fa965c4bd26a92bb602085f526a60b7c3d3c8510f6206c2283d18d26b244ac283917f15da436c3d3802d0092010c8b29031083a08c490147a78f4e01c49bf918d0f4e141c8bf8aed2596466c86d8071267e17d497b533fa596466c86d943f267e) (ReplayFast.packedGroup 6 0x11647fa94672852466ca23912b08b23fd4018811f21f6416402d8009086a03bc81883d10b5a1b8c2839165085a179c121843b22fe4abc42a885d2472202c9d793b504b60ae2121c009096e124c235917f04860fb2283c447286910d622c8ff5028a4164a14919b08b23fd4018805b023e43eca1c808b0c2a4cc48bf80090f82482c856807f0a024ea421a8506a88f047c87d84591fea00c482c805b001203cc9cd88090f8a022c0a28153084e42b48c6917f0c5a1ffaa14c4591fea00c408f90fb20b2016c004862328ba45fc3108203225603cc99788090f8a022c210916526431b7c0a0450ba55e45fa08fd4292336142c22c8ff5023e44aca2a90db006650a48cd905900b603cc99087c12472024c8d1815702a2511c8c654578bea50b2a2ad42903ce466aa20c37b28771bf4168543988b23fd42139438a85350a4a1cd3ed22fd50a622c8ff5023e44ac82c80f3084e184ca14918d287650e48b2543f81e64a6aa1dc61308b23fd4213811f22564164242c0f3090950a622c8ff5084e184c82c805b023e44ac0799307285150e622c8ff509ae4cc4843542988b23fd4045803302ae50e486d53ed892600229cfc5e928a54c6e045929fa7861f028cfc365107a0f0a275c613084e00cc2f484fc87a700bc94d42ef84520dea0bfc65d0451047e08f81ed2335047e004905908b23fd408f817f084e07a6249917e82ff0024139862f08b23fd47a48f450b6a40c417790ad00fa07a4913914d06520c8c0a89087013a0dea08fc11f03c2436a08fc4591fea00cc3e0923903d2453404991a3250e421c26c94548013002494f9058801300248cd919f09d60f4c86d91a702fe40c4926811f225549362f4860f0d9e4bdca29411f823e42b40be924ca53f00248cd83d321b617a4275817f2062467c30784591fea4a7c2dac02f00b64e7a283c3ef22c911f60a8914c87a716d43df928f09d6467c28383d308fa41649a7917e87a70f4c2da45078b6a11647fa80610a0d16d622c8ff50b6a016c03094708d4f140421a92f08b6b047c85684eb08b23fd40bf9031005e022c07780f520b244ac0be86a6823f13ac22c8ff502fe40c4017805d023e436c2da808b029603d498d45b58f7e4a3c08f90db09d6467c004919b0c1e16d48c692d90a0f45fc23ec50722ca10cc23e45078f82482c27584591fea05fc818802f00120fbc8cd447d8012466c8cf87c5113a13ac307923d08fa11e4320800923363d247a285e52346132c28345b58f8a2274004919b233e4fb436785b522554fb6275919f0012466c307863f2766517a2dac11f21b611647fa805d09d605fc818919f07a64164a3481e121f50f4e3df928f09d6467c004919b0c1e1254204917e823f11647fa805d09d6467c004919b0c1e0f4c8bf93070012466c8cf84eb0bd2183c22c8ff502fe40c402e83d322fe02a431f91a70d9e44ac364802f01160534077918d20b216b41eb924d0f3e060c0c2878281530f740cc805d005e225c44a889d24724a3c3e2887d0816022c08f80a908f513f6966808a87a711647fa817f20620f4c004919b0bd211647fa805d09d605fc818802f233e183c04587c10f7e1f1491c87cf113a21f4a29863f045644ac36491a7092a416404a80d904b60f5c15c44eb89d613f4856450789221562275c17f206200248cd84591fea109c8bf842f231a141c8cf87ff0c6a125487d905900be09a404a84eb261513f6004919b08b23fd4217918d085a45940a2943e89f713f427d85588a0f11647fa83d381de51820bfc009233611647fa817f084e10bc216917f231a45947a385c309ae1ffc283417f8012466c2da90db0bd2467c30783d302fe4a7e3e2889d0c810f4e22c8ff500b650a20bfd29f07a645fc22c8ff5011605fc89580f328c105fe004919b0b6a436c2f4929f07a645fc22c8ff505de42b40bf8f4722ca4d648438153231a10ec280943aa6b3012c34982d30f4e4d4a177c4591fea05340a5918d229a16b41e8819482ff170c2e583e508b23fd47a4807f0ffe46340a98157210e4534025810307a200ac0c5817f05dd16d694f84591fea4d6484393ed20b2016c2da808b02a203cc98dd14d03ea44aa2dad3ed20b2467c004919b0c1e1efc3e2931b1152227489586cf0b6a18faa1cc1e3229950c62f29456a6b34d64a14d05927db0f4ca1c5359809a4a7c9f6935922554fb622c8ff500b6467c004919b0c1e1b3c13180f301161f0c3e28821113a0a7c9d9863f045645942f292dd05fa468a9accf491e8a092c04e927905e24d641bd90ad079a05fc0c5531b88b23fd402d80092336467c3df91d303c243ec985c26927694a7e1e9917f08b23fd4019803521b645943048f478866126a7a1c10311a70bdc08c43d388b23fd4030919f0012466c30788d3005a013c026804b22ca436c84385e7274e467c004919b08b23fd4030860f28c600248cd919f234e1b3c89586c90bce20243fe946510fa453411583d3057207a412d93b521f5234e22c8ff500c2467c004919b0c1e234c82c923b269e43ec42d889d1e864a6c079912b03c250c27a1c009233611647fa8033006a00c486d9165210e182424d844709be463446691a291a7026c22c8ff511a600d47a148d38136234c7a1d16509020312469c4591fea01848cf80092336183c98d809b0012466c2f383ed08d60312353d24d234d)))) (q (q (ReplayFast.packedGroup 6 0x9542ab816906d615140b594cf28c6126413c94dd03424924015848907ca538c6bf8d711b1a363c0329303083e10846cb81ff1a59538e11a94e3298953761b5837504aa533c24c827928c6155c0b4854502d6538411a94dd298a00ac1f1848929c726942368e7104be3712a70cd7f1ae235ec12f8233298953761b5837504aa533c24c827928c608d4a6294dd094e5382a6ec235127653744d254e193620a4447c52c988364b22a6fd2a10115536e1cb83c2934b05a40b589a5134e00aaa31c37504aa05a40b5946329b600aaa6ec0b311f1536e6cd81a11cb208c424c88f901e23752a6cd4d909263bfaa6cc62100da5362a31c37504aa533c7408d9b07c60f947708eff0076188403694631cb208c42fa928d0fea474ca6cd32f09323752a31ce8107ca3bfc31083e31dc200eca318f2703fe357407a94d188424a6aa31ce8107ca3bfc036862107c63b8420f946300da18840b5816710124e6c0e4946b1ba9533e2ab81690a8a05ac0d1802b07c60f9424494d11b363b8477f803b299e39640f281e71aba3c9c07a94d7885a5356309929aa99f08c4a6754d18a8a155c1f1848907ca532411985ef134e53446c68d8f008253546cb86d10c26107c97bd2f710f953562a2855707c6122411989a729a218bc36f89b30cce26ec3b681f1001636240f984531a5a534e0ab8d92a9a308cc2f783e507c618bc2a2803908da3b54a688edd0dbe26cc33389bb0eda002c0f9841b1a9a018428554d184660f8c36889b30dc23bc2a64c3e507c6532411a94cf934e533649e94cb816623f2a64cd8d1b1e35ec2f681e503ce34b46cb8035085a1b4430993c50c7d52ee1ba82551b3636146cf94bb298f367c6cd85e306ea09546c2816906d605ac6bf827b04c253141198d7b034249240158d8d07ca363c036841f24c553160b4816b1332265401554bb8c1e178c364816902d6068c01583e307ca36346c7841f0c7e225494794c12976530e1198d7aa98305ac0b492491b1a183c0d194bf00560f946c7841f03ca4d2c69654bf82d605a49248d8d008e01446968d75085a4f1aa5ec4951b1d52ee1f28d8f083e12ac4d14315842e1d2411e9087101e470440c8779062a09b23b5c5710ed552e605c8172a96f0fa41f28510a96b18042ff84e0a96706940d18278a96315848bf54af826204d401548238af21d240b18561104552b625e852709c552ae0eb820ca91b0bf4a4654a9844609faa53c67b0ce2177aa52c7110e2e177aa51c67f091152862b09492a93f1584a4992070b3552762b094932937481c2ce54998b3e03ec3edc7db1115525e0bd87eb8fd6166aa48c2ad292152568e091c5074a51fc0bd8699019e1282972c4bd0b12103c29392130a221c7c08d92e4a9270e2c0588172a6871b6c9a15491839e09f2a47d1bd0c7d523630381c0a917162420b84a085031b1413ec28106d209f243dc55d0f6621eaa44c1cf0669521e3c594858d720edc3c051b9a3721dd2a38c56d28e1520e10b828923e9520634e947f874a16043bb547d8b1649baa3cc46901454ebe08693aea8e31e5490653178b9e4c5aa37c5630eb548c606792309037163c93747f38fe6206aa36c4010941519e10b828b047951862b1887a85d30d8c11682e8a8bf0744015545d8d321dda8cdc67d0ce6177a45bc3990ee921c643884f8916b22d43698537233622daa2ac1b305fd511e34e8776a8730b14181543583aa0cbaa19d1d90eb520e641c846e8f2315b43c851a3a3821dda085c4c102151e463c891a2a8630e3c2b386610eb550a60d993ed27e31d7c12953ed83660c029e9c4bd0a214ebe3838302a66301e401551a78d3a22d28d1c681241922d645a8776a337219423a518d8e5234428bfc11302e145962e68650a2c70dbc129514d819e11da895c36904a543ee29b8474a1b719b45c444c7898e1562856c7290ee90ef61de846e91cb11c443387e490e321c447248399072236246bc8d710ce11d2847c3eb08dd416612882210d1940c627284e11feb014c9944f938bfe1c742ea868c9f1f073c13c4f4981f61fc63ec87f09e873d0c7a4806d00d63e3a7a4cf431f5601a47c94f4380ba017c030908e910f17d4a294445888a4f4a04ec5f90bf6458a004c009093202723d3c6210391142ea2980f50fed127603c942688b300cc07a87f7273d090e310849c83d313b418493f0823f1824223849a820b1854942409d83d211647fa905900b63d0c8b28035013a022c3df928f023e43ec00484930a15027604e85b1234d027604e918d08b23fd482c80f3225611647fa81572866065204ed05908b23fd40779031048603cc895809d009607a47a19165006a3d247a285ad031a06541d5837b020a221c08c91a305a60bc42f893530f4e436a0f4cf4322ca002422c8ff5084207a27a1c2431e86135c8c650879062203c11e4f43a10e40c47a185bb23353d0e8439031023e43ec22c8ff520b210bc9988f4301e644ac24080c90456092c86d8033248a21f27a1d17f0486014c22c8ff520b2016c045814d02ae00cc856914d1e86436a998d431048545fe22c8ff50f8a2274998919b085e45fa998d0870b7640c28bfc11f21f6185412194310c81421e82c84591fea03bc0178243023e43ec26b918d27da45fc310847d884a4a6a121c4591fea421c121847c8a0f00c42159352886b0b7c0d54243a10e) (ReplayFast.packedGroup 6 0x199c5f04da7846a0dd412a8da7241d4d4602984e4a41f188c2ab85450dbe30140a084889b4f188c23693211c91300e236920e914f229c42783ec8c2f1bdc446429d853a269401686171806226411985ef251a1fd44548da71ac201247724da784b60dd41b586550d9a1a8c30c8da70092486c76a4da786ea0dac90d8d5098070dd412a825b06d609fc6d393870caa1b346018d2d118a228490d88a926a23542601c5450aae0fac2448167008e530c6bd846d180612b40c653879ac2011c72e4da78bda00b4119928d0fea1fe43fe88a9114a213c6d394bb1b3d369e32a86cd0d46231430c94bc916348e440f4899913201540248d3c913335340238e48903b11b455b461786ea0dac14e827b04fe096c4d2802d103a530c30b85ef251a1fd43fc88a91042226414f86c90da21b347958d9f0c52125478180610a1610942108f1910f23b9244cc37506d6096c07a8d9f2436195436686a30c32363a40ec37506d60a7413d827f04b626940b4816b2492207407a8d9f270e486c32a86cd1b1e186403086a30812216c458481d80a205ac0b4924904b600b40b3881d11321b346d39387046a0a7c40f88a3118a37cc0a281511c3a3adc9c6c31d25d14e1e6c684212979369e366808b0f7e1f0c9478821053e08d4a6081e71b2d226612d8d9f1dca08d40f38f2b0da210b444c481d82d605a49248061297a207424a8f02903b1b3411a829f103e228c46284951da9185ea618d7b1cba03d4366829f103e228c4628e4900a637940b4816702a205147228e0f05470c7409c429d934a4e34a6194c70d9a0a7430b82a31a7a03d46d3881d1c79369e9c6829d0546185c69e80f5134a531c36694c3005a05ac0b38da7244e4e1c0f88e45299e1f0c41094dd2999525e2bd9496a99f03d401685570a9a15142a994cf0116018402e8157279e383c9758e50a99f05440ab814b1bca3944707805325d639242108e4ca70f00b469e80f50426395418e8e0f00ba4e1c045842d028a39240298de4a70f183c2f186cd0aae15342a285530f861f14410889d29ba18fc6db8427092a4f3a6d3c60d0c6a18a47268e5500c2178c21384fc8547185c14e89a5271a531c36694c302d6059c0d787f91042537415180ed1a610a8e30b89a5271a531ca6186cd035e1fe441094dd01ea0a8c0b5816701da0eec0b381910b62377a30bc29d06ea09544d2938d298e530c2a2854d0aae154c46f802d1af634b42f7928d0fea474c30b8d7f133b017c11f46178caa1b346bd85ef005a4a3491c88970fea066400a801706e24e1c6cb862903e2489c6c4899d1b1a0f6c30b888d0dee177c2fc864b1b460c041708bdc8c2f185c30c8da71b1e4984a69499d9b1235ec0cc8015002e0dc402985fb1aea0bfc2ef82df0dee26745e1888d0c2e1a846d3872f17c54e1e307863f085a109c2178d8d1b1e364c02986a71aea05146bc429d934a4e34a6394c3299e35ec2f786cd005a059c94687f91042538c6b88263270e0a72a67c5450aae2694024848906ea09549c694c70d9a530c0b58167299e06bc3fc88a510422314a6e80ed1b89537613180f1053d533e024816b02ce39242368bc704c653360768db6a98f39742f78d9f035e1ff442794c70092014c6b094cb9c0a05a40b3815102a605147648f191c6216b409c94c98696063aa63cd9f005a3b94a5dc46d07e14e364d2837504aa155c0b4854502d649240288489271a3b946cf8e0508da08d459781b902262f5a9c6c9a50d9a0144023816b02d24924016938d046a52ec6a68df301ea531c738881d84c2186c02f829f103a0722a63c16b02d249240f181511d6d52fe1b583710836109c2178ed51db2484497886350ffe13fc19954bb88da17b446288a728c7213c1f8538d8d9a19540238d2d271a35fc0f38d970c1e52fa9c6c2610c36017c9bed37d039126961ba82550aae05a41b5854502d6518ca5d81a103524924a67802b09120f944d2938d046a53246cf8d8d1b1e35fca63827b0d9a09846cb89d503fe193c696842113954e361f285450aae12241ba836b1b363cec7708eff271a09ec7408261139e02e44a0538d8c3200ec0f281e71aba3c9c07a842100c2022c367938d276526961ba8255297605ac0b481a1005615142ab92490912269449e94cb06ea09542a2855702d605a4a5d92490912068401594cf0352518c1b594c904f653a2a5dd46306ea09540b4836b02d65374a7094c3134a53ac13d81a3005653b4a668d9f0d9a26cca5d8d970dde36a2a76d4c3127a532ea658d9aa9d7530ca74d4c529c6155c0b4854d02d653940d1802b29cf0f9425054c3a9ce530c6cd54e1a9ba518c1ba82550aae05a41b5854502d612241f1802b034609eca7194e5298a539ca708d9aa9cf08c411a8e58a9cb5394131825f1d0953962ab854d0a8a154c6dd82612481538e0b5816701d95376a31837504aa155c0b4836b0a8a05ac0b38ea31b0a3a9c72094dd046e12241f1802b034609ec73594c504d203b46df546386ea09542ab81690a8a05aca318ea31b0a533c720823729ba12241f1802b034639ac24981af1d2e1fd4310806d23a607240b38967093236fc06988f8a9bb390411b816902d626942368e9307c600ac0d185cb07fe112c224820ca99f3614751837504aa155c0b4854502d60684924802b09123a4c23689a7129602c448d546386ea)) (q (ReplayFast.packedGroup 6 0x211c8e9928f270e35149a481571d5e3a3c0f892e31cd54e1e0b4816b08ae251c4d180b11225488e9118e9aa6c312a40c8522383fa07fc74781571a89185e2268eb3010e185c3d68e9a8c2f36140d08e4100720dd412885d9089a3acc04385f70c2e193c348846b083606847208449087a3a4c74b85f52446211c1f646178bee185a911c1a31cd601b4310816902ce474c94792d90816385c276814306124cca759c16902d64d82755c5cd0d292076030842b0f821efc905928f266a4c9475586fb1d5d11362268e931bee3a6c40e8d45085600b40438d8506ea1b9c9c3805104a239042fa92230f82482c99a83ed1d5611ac2e2875f1d65488e74d81690a9a154c0b385b51b7e055c0a684951d1e385c9bc92230642143a9c3cdf71d3620746a289a582a637b240ecdf7089a15142a9881c8f5b17dc37384530ca1113604385f70092014ca5e844d0f5a185e30b86508f5b37b46a281670c1a18a43138e6b1d2e017c0a28e170f5a13b497483092666237e404885b08191eb60b481670275185e3728eb2810f0dd412a89a5010e3a8c6c293871d2652f402a80531bda012401686171d3e39040d787fd0f8a08dc0cc8d45088e237ca558e9707ba0184213808b165a043c05387aca9571ffca6753218d9618f246fcd4502d2059c0a294ab0272385a30bc0551c823a8c6c281af0fea474c0298ded0092351400a801702ce535c30b8e970c5239ac999814506124ba470b46178bf6390475181af0fea17bc0cc8ded29ae3a5c99083dd1d46155c2a685450aa6237c75385df0caa186430b54d7a5d6533e0a28e16a97b014c6f68049299e35129c3c0871b0a3a8c4d285570a8a0fac2f6846d09124e1c11b8e41008e01446a28ded297a533e0a98e9aa97b011c6a2802d297a0fb442391d300a237b40238d4502d2059c0a281511c2e3a3c974813b03c60c242808e6b26663a5aa5ec37506d60dc421684211d3e3a5c249926125d612540fe81e724363a9c75783391b7e3a3c7358269062230b29c3c5450aae0fac24480871b0a3a8c23689a506ea0954a67804700a235146f6938702a23a3a9c3d3871bda0be4a5e8bd6a70f0fac9c354cf810e361475189a5005a390423685ed07e221443d881aea8c7518c3fe4c03883a0a766fb8f14810f0a744d280871aba300c907c0450a8a154c6fb84e2810f0a744d28c031dc2366c01680f5010e3964028920f1e4e533ca6b84951dfd533e14e89a518063b840168d9b010e3964028920f1e4e10b470080f51baa16d40a987bf0f8a3c548e9889d27363a049cc8f3b299e124c94d8efea99f18443098f451dfe13fc21d92f0a41f3804770920f084210ac77f8f152983189c3ff81451c59483e77080871cb23804a6087bf23a64a3ca70920f1dfe4abca67520fa41e498400481e703fa3a049598ec4a9c3017ca67c1e71d0153260a88ec4a98303d40a9814501163c54716806125d63bfa043c0f5110e1ff43e280871dfe0184210808a810f221c3fe87c50fea1f3c04385b5092a3752043c0f5010e124c24a8f3b1baa4b3604a826301b1300e02480531aba38040a98f15028a38b40b3815125d23b142d694c89133054c78a429d934a37dc14e85530a8a21e6024881d808a138a14ecdf7134a0a7440e88791aaa124c6a88c0308da22646a685ef035e48e444b94c71ab21b4430984230c7d300e40e829d134a0dd412a88791bee300c2498d511aaa08d401694c1113206bc3fc87cd259a533604a80f1017953062ab854507d610742448bf29807106c4d2829d103a21e424c8d3101e2300c1fb8d4ca59b12646984df782ce1a6a43cc02d1a5a012402380451b1a530c6bd88791b2e37dc9c3520f8a8a154c2714df78c46115c36f800a90f317b4368887d2472225c2498d8f083e184c31f481d853a207443c8da78926363a43cc81d053a269401684991ae203cc27e8d970c46369c21084251b1a364c36f88789b4f00b407984fd1b2e018404587c10f7e48e48e98da703ce35fc310932e9b4f35ec2f794c3251a35ea40ec29d134a00b41ba825501ea369c40e8df709fa12646e844fd80c21b442f184270c2613f26fbc06107ba03d411a802d012a37dc9078edd00aa014c72a8dfd033206bc3fa87f90f461f3408780baa41f03d42108c029bef1b442f184270c264b342da481d805a124c07a82351df61b449078803103e0a7c12d881d00a637dc24c8dc9273639d40a281510c5e489c710831d1d7520762ab85450912207476a520f8bc6155c0b4854d0a8a154c0b5920b247206bc9e792491daa11b421683ec9b4f369c2f794530ffa1f1414e89a5005a124c907850b0b6a01849a8c4991b91483e36f94c10bde514c3fa91d30c4608d41ba825526a21084212920f02823b62907c6df0c46483c43c8ee8a41f018436f8623241e07c443c8e710c424cbca5dc4991b89483e2a2876d0352155c1b8830129760b849078bd710f21222a5dc8791d6d4d462f794530ffa213c016935110f252ec76a53518a8a154c77b842b26a23b52a60c5ef28a61fe43e6862301ea08d401685f9298202f4002850b08361b7c32854c1805a5304a63c6232641530623685ef0c461b7c005841b087a142c0308ed49b4f0a7411a89a506ea09542ab81690a8a05ac6d3924900a207f42448c0508da3adc0a88df2a97b044c59753878a8a154c274520f97ba) (q (ReplayFast.packedGroup 6 0x1405d86a7249209444b846a78926116421684271c7911666a8841f1a9902ee002841b0156021c1ba845904a22bac217842d084e02ec6c98d8d1b1e11fc7fa8eb68177381405d8ee508fe3fd4a6540bb892a1b3c3e580bb1ca21a9c6e647cb8d9e39243538dc481771b3c24a8371244611fc02984d5060a02ec6f28daf0d4f08c49cf88b129b902ee1ba836b092a09fc07a80bb046236dc1318a890172044c61040bb8d9e03d401786a70f9648e49cf8db7012a016c13180bb1326265c5e1811108f51a9e07a881f028a537414f8db30d4e5392702c5570a9a15142a993cf1e0617a49cf86cf0c1e369e91c88970c792bae1ba845904a20014055808706e234b46b08d3d0d9e08c49cf87f91042537469884951aa2108c20f8d551a9a488c0298d3509aa359418282e51ada1ba45ee4459800a02ac1ba816906d605ac92484591a5a35846a686cf083e354424a8d3104fe03c41318acd02d605a40d083e50056129c5448ac9036a13ae05c8aae88b305ac0b4924901560dd41b5842d084e36347728ed501ea183c24a827f1b8a025402d93e11ce2078ca5f4005815600146d3845909d600bc07a8aeb1c0a53547304e0595d6369c055800508b213ac0b581692492068472283e50056014407a837506d6125490d8ebb0f7e1f148e9889d1dda10ec7848dd711963a1431a87ff1c093c2636793991886098c6e24e059c0a05147184eed9e324e6476c4ebb805e16d40458dcd00ba52ac6d94e61805e05ac0b492491e063b5497f939895d7369c002845909d600bc0b5816924922bac71e85e70932124c6e4929f0b692bae6d380ab000a116427580f51d7513ae0b58169249202ac6c98d8d15d613ac6cf4aeb82d605a49248d8d0156183c9cc8aeb112a363c947934a89d700d473044598156369c22c86cf09d635ec6cf80331cc3124c6c78e6129a925c630089709cc3126470744eb8156369c002802f01ea3c2473080aa88b302ac6d38005270e00bc07a84eb08b239865758eed1ca113ae309806109d6022c72887c5113a18fc9d985e51c92135473053879b2635ec2f48aeb1b1e184c03093a695d7124c5754f09a9aa116631c85570a9a15142a993cf08b2493402f805b00ba3c0c73a8dc91c42509c18e82129ddb1164926805b1e32127c6e64ee99be652ac0a28e1c9d6f35d40a294ab1af139163648da7000a02ac04386db1c8a37dc75b4ebb805e5352275c06109d53ade0b4816b1b263c6477b802f01ea183c92680611ca2022c92487c51db222749d94e45810e1b6c36480ab1b4e00140b4816b1c8a364c78c860f249a39449248ed9276622743e285b5092a3732722c0870db62bae24a843b01560dd41b5837104fe383c56394e50c6a489c97887ff09fe0ccc0f1834b04a22bac1438ab49c1f03cc07a8d709b4f0014474cdf71aa9227e036926290930254078884890af13b409d42a38db2195c315877b09321b1c698825b012a03c40338856800b02ac0b4816b11d200146968d4d249234f49cf924d2472358444b816b02d2492469e85e925c2227a002c0ab000a363415192651dca3bc46d387bf251e383c71ec4931da9383e3099349119a25147768ee909da4fd26d3c5b529750a8e07a802f112e227491c87c5273e022c724815700be3adc0f18e70800b02ac043837502d205ac9248251000a35ec2f480330546225c91c81b105a605340a98d791aea26860298692854705ac0b492491af617a493292e11b4e367a002c601000a03d40b581692492180415187c5113a499472e897188fe4d0a151c02f02d2059c0458157029a017c7228e0f054638f2002c0f5005e08c49cf8459249a1fe43fe9239000a01843e687c5112e02f4321846b0d921a4475d86571e0523a647480aa928b018420548e9928a1f043e2920b113a23a4942494592e225142f393392416225c9cc9285299e4b8430a89a11d76363c7818f091cea16d418f849d1b913aee24984951b3e16d46eb49a19d92124c75d4971928a34b46a489710c2a35040f18d3d273e1ff442788e892e300ec2f393c50c8125162f389450c82225c90581571a5a00ec9a949458c1e184c4a28157113d25160ab8d6091d3184c30785e72676358444fc4931aa1211632b92a2900306840d1820a815702ac1b5816703160634226c5b107b102ae9c3844d1d3e021c0b48167015604ec09c8309063a0c847358eaf100253849d881cb299e017c44b8d4524162112400c5530a36153428783e51d5e1854276816902d6059ca76802b034239042f481cb113e01944058dbf28d6071a055d38702d205ac70b94bd10020f8c055802b034639aa400c51b29ae0bee0b485450aa60bec08c40ab9c2e01a42268e9f0c2a021c9c394bd29da36141ba816902d60f8c924802b04a2390401c85e9015605346a2843910023a5a055c0690336059c4748945134225c4055811d02464f2aa76c41b085253ae74994e98c023acaa5ed4bd270d538621784291a8a012474954bd9c2e52f402294d7829237b2a5ed4bd1c2d533e3088640a97b05346a248458092011474988451bd952ae0b481670a0204ea9d8c5e70bd23a4c02a8e40a70f37dc74d52238c02111c759c47f07fd185e2d793b0889b36140b58169089a185c01583e31d2600ec1f28e970bae176c75980870bee0dd437387ad1d36107491182511c821a442fa846b07da) (ReplayFast.packedGroup 6 0x11346c780f11b912c866bc80f11b651136057800500de38f40b3818d03160dac278844d015e00140378e3d02ce062c039800f173e2c840a48de8964300140078167031615345cf80af00de38f4038855300ea14441b5837500e609e459081491b5d38f66c980f11b992e7e0b4834d02312c860b4816701e2097c5cf8149024635d46178347023102be002805906ea15341b5855302ce361471e8dbf01de3514038807300ea37dc70b8e6b04f23a5c74d851103361884278818d015e2c8405984a5175d02be1ee809501a610345a08855023a02bc23d4e3d80de01dc6a28e171bee053474d4005800a38f422a80871c1e023c1b585450aa6059c0c5818d0b620f6417d84e29c7b021c0028e3d1c1e483a6f2ce451bca107c2148ef69c8b3b5476e84231db137966f28efa9c7b02440024e0f8c0201242258eb29bcb10747884d8d84f603b2579c5570a9a15142a98d8f04624f3a55acaf3151e02e455a4d898342011c0154d7b883602ee2fb86d7017534ae04587c124164d1c1f6488d9cba07f4764416182ce063a0a0d4d31b1104ae0a58d88815b1b946b640ab81164a8411f4005800a02ac09581411b2e3cac6ac80ad02c234ac73e805f047e20143e9888c9a570f94795816902d6068c015805300a23b7472a88870fea1f3c446c88d15d712546e8488d81ea016c9664161815a00140a08d590156365c07a812b1e560dd40b4836b02d6125413f8dd104c6058492482511caa08c45574161815600140a08d59015a04ac24a8d971ba23cac6fe83e502d205ac0b08e7d034600ac02b81e302a23b020b0c09500b603d430d93e0815b00140a08d590156365c07a802f02563cac043837502d20dac0b58efb0c32058413d81a3015a3cac77d86191ab203d401794d11db916fe0b4805111a511f69c68e2882c300140a08d5902563cac6cb80ab02d6059c0b081a308fa3b74210884901da374223ec6190156365c07a802f010e0dd40b4816b015b0f8c924847f0056094402980ad09aa11f478840ad9bfa3954118819900c20f7401783711e5e0c142f982e528a62f5c594810f0fea02b43d14161825600140a08f2b0c32356403080ab1b2e03d4017816902d639f413081c910121f1404584211dba492410641418b7e0dd4095814104a222340b049039afe3a1473a88491b7522360d0816902d60f949154653805e00d46c645bf82d60dd40a0825102560dac0b380ed03ce09ea0a0c14102ce0b06252818c82c3155c2a684a08283021c2a281610282154c160845309c1058604386e70b8a04ac1ba836b02ce1d7c160816129c609ec0f883d926c1058609580ab010e05040b08e0f06ea0dac13f86e70b8a1d7c2df81f129ca2b3a2dfc36b02ce0f640c542c1810e1b9c2fb91650d21050637385f708fe1a442e6814082c304ac6b08d2d01560dd41b581611a8209ec30d94e3155234c210dc06527c10586055812b010e17dc3738d2d02c21714347816b02d217642eb802b043605ac0b480870bee1a3c2ec85d7005617540f38057022e1c7210dcd4d043611ac0f38d650be200ec69e946328a5086e6a68d650be235841ba836b0a8a154c6a0827b29c634c403282c11a8234f4a2991d5047d05866a68d6106ea0dac0b081e704f6079c6a082611ada1d7c0d085450aa6086c160c05109d1086e373816902d600aca6289d5052e240a0b0cd610dce17dc69e8aeb0b7e11ac348865302c234f411881f11ada352469e83710ebe359418082e117bd058669e85f5046206641ed8d611a560dd40b0836b02ce350413d82610c36221c5c88b270fea1fe410480b3015a474c446882106760a6c10d81c705820e5c1c0919e95d734f430686290c4e35046a8826100da221c3e5d1d5039116fe44385f500761ff44278aeb07d904ae04386db02561f2c2df4aeb88361942487c90f084a108476c490f9daa10ac77b4857806600bc6bd47cb8bee4d0c31184a30ca116fe043812b12e200140558d971ab23b7401780f50b7e395444385f50ffa1f143e5850b0b6a018448747cb8842215a2dfcd590db6180c3e585bf00c2016c487cefb093e37422dfc603268611ac4b88edd01161f0490583ed0b66124c94d8efa85470144a46412b810e0014055837504a20a8c4878d9704561b6c30187cb0b7e05ac0b492491dba0f6c07a802f15d6124c77d80610256022c12d87bf09321f3c9db8dd095d73c4479987c310af124c77d47c380c24a649a445bf82d605a49248edd09263bec07a802f0b7e3ccc30e806102d2059c04587bf251e22444a288571c5116fe2498efb07b61b6c2df83bb1e6e1dec2d5879e8b7f018407a802f011604ac3e1825b10420a6a095c02f00c2022c3df87cf251e1f0424c8dd12536101c957809501ae16fc73e847b03be04ac714490f810e0dd4128890f0a9a188c30186db0cae0dac0b3865103ce128c34689970efe1e1c3c4818e932f0dd41b586c71327126413c490f8c460a8c05580870cae1b6c1ba825102d605a40d0836b03fa079c0da802b0932383c13c89250d8e240c3bd828f07b2243a151c0ab000a021c36d837504a2180c3e58d2d1ab2124c15181e71a810a8e6a88621103e35540fe8d49264e35a41518d6c903f188c3d647cb82d605a4924841b09261f2c05d8d588f97106c3e5842101763bea3e5c41b1dba02ee3118650800b021c1ba816902d6))))) (q (q (q (ReplayFast.packedGroup 6 0xdac06780ef1226109c77f84931e760a0c13489008f970ff43e54e3d82d6059c71e47cb82d605a492485071e4e01246ae83750542095c0438d9b02ce1f2c77f8613084e018455a80ef1baa38f6076825b04e210249798e808f9701246ae8375054205ac0b4924904ae366c2838f27092a37540778ab5085e3c5415080870b5a12dc3798f4a8543141c79381671d663b842f38e3d1dfe124c79d87cb005a010c0268d5d1cb210b415083ed277611ac78a80c91c8a16b425b82b503210a867598ee110a2482c3d8889705424e647628ea3089b0f442268f4a8f97141c7938e3d1dfe124c79d860f07ca3acc77085e702d205ac0618d7b005612541158e810342375472c806504d201043e54eb7a3aa4a3271ec5071e4e3acc77085e702d638f475b8ebb08d63b94061822b04963964776c04128f621443d8928c9dcb059c021804b1aba38040a98ed98d363c5275dc6131d663b842f3816b018a03240168043009a08ac6ae8e5900c24a342de87f49d67013c7594eb7884e107c6ae8ee100863ace24092b89c7b141c7938e4509023b8420f8e4509023b8423585071e4e38f49b68d5c9c7b179c30980351c7a0fb2722c37502d60314064804d04a538f603088470b7b4a3ca3b45079c8a16f47598e010a0e3a040f894c88a0f0dd42de8e3d1d66380475b82531cb23a8c02f8507108e474c11f94d91e75141e2dd8ee10bea00d42838f1529823bfc210947b08d6032275bc1fd29913ace71e837502d2012c730825303660462730c16b018538f62dd8ee1006a059c0f681f904063a0472c8ec500be0a843fa87fd23a6213c9598f451b120ac40a88e0100964ae425281909b1316ec77085f5006a05ac06180c9009611ac700947b0a0e108478a92611dfd0a862fa816b251a519411582a11c0116f66cd80871c7a3bfc24a84931baa3cec04a8d891aba03bc02d81ed0b7a3a0271ec0871b3605ac0b381ed1d0201b43108e3d255e217440587c70392096c0768dd50b6a391271ece3d1c8b36246ae4e3d810e10942108f151dc2135c1018e2497eb16b45fa4e25a99238026c4c37502d607fc102800504a6010c0614d7b82d205ac0d180810055185e0b386168fef17d402087f725191f2e3e5928c9ad3053470084d71e2934e626b81451c0110460fe84109a5b017c0454c3382d205ac6c44bf5a8463d2a3d1c4df1c0116f6134861b25d903560cd87cf23a607240e280d50b7a04a43d14b9f8b0205ea590c5e30c7d2c06718814d1e312ae62b3838f0eb523a68e383c291633a7c2138e96909710b42178ed890430f2454b481f8a3e04947124645a73e0a7e458829e882338b40e0c14b1d8902b600284111a6201e46a080771a72070432281fd1a920c3c6968d45015a357411a837504aa0dc41b5832f015e2aca322c0051a8a10446988079015a01646ae8d2d1a8234f40d787f523a62e7a14dc6cd0c8902b60e08005082234c403d8d5100f2350431080771a72351402c837506d617dc05686c9103e358413d82610536189432887ad0836355411f931d25b1207e32b81c10c4602b436485f7000a104469880771a7201e46a0807b1aa2007400f83750a8a20840fe82510d1e194420d88931ad2207c3d4482180ee34e403c8d4100f635446a4830f1af64e5240fc77b01d21b1a056c1c1000a1044698807b1aa201e46a080771a7234b46a2854d06d60dc42a98821046234f40fe8d49065e0c3c05686d7103e355428884f1197102b66a08d4506ea0dac6b0827b04c202b46194821838200142088d3100ee34e403c8d4100f635446a280af00b215342a986451ac21b5c40f8d550a2213c4580481f903e0702322c261270208fa0e0c005082234c403c8d411a8a02bc69681c104c22c820e0cd3100f235146ac81c104210a6e69c8d411aa215341b583710aa635a419c851909ea0c5c61741c19a6201e46a0805900f6354431081c9100a20843228d5d100648e49cf8d3d0c06003c0b3829b04564dac0e0429b9a6201e46a0805900f6354431081c9100a208414d83bb1ada11360b3924a88233514002844d1aa202046a0825f06d6033c1ba82791a5a02bc20882551aba08d4557441190961b9c2268d51000a104442585f7089a35443138650909700142268d511a8a02046a08d2d012a02bc02c94131ab1191611a86d1053d116622c8d588b73059c0c6444d91d200142268d4100fa34e4278851b0a9a154c20085111a5a351405783751096098c6b085b904aa357411a8ab88b73001403e8d2d1a8a01641ba85b91ab2079c1288d3d046219122dcc65700fa34e42788059003e108c309840710aa216c91c889d273e233469e8d650c06078c9518d490df635a42dc8640909700142268d4103a238f2322c9711a9a107469c84f10a3615342a984010a222fd4322937308b51916235847f1a9a00ec20e94cd0f921f34947884b0c8a102a71ec00500fa34e4278851b0a9a154c2008511015e2b2a226c0051a8a18846968095015e01649f040af815e113471e80f101e634b271ec44d000a38f46968d7100ee39146bc4e51884a48a2722c167029a1a6c6c948d382d200c442b88d31ae938f622680af000a01640b380f51a6201ec03c80771aa2350469c818d0b5a35542788e3d10ba202c5cf4e3d9a8237a6310840c973f08fc590c4991ac11136057800500e201d40378b211bee) (ReplayFast.packedGroup 6 0x9e23e5cefb1d2e2bcc43e8e4c83b302bc42b808701321e8ca6a8005010a08340ec807d015e016442b808701321e8c04587bf251e1f0491c801d1d3e39546cb8dd11c52221c285884911223b742f98f2b1e6622bc79747a3a54a001400788b10b7e3bec6c7842d1daa25c470245bf884e10942108f1124463b7204cc005010a020404c820c8b7b10cca7442a18c3608fc0e482691b7d0266002807b010201fc02c800f015e021404382110926121404c8ea71d2639ac6df8e9f1b0a10b4a344099854202646eb8dd11b764fac6e24099889a1efc3e291d3113a141c46580991e55141e73e8e85273239c2242c43308210a86043841b08220a842168e1d0b7e05146f942a19c5216fc150444d811616d4469443ba42a1d6a208c47f24790a860a28dfc84e3240c7354243862e07062798cba825322f438641118e6e0ce206acefb08423b72054c4832571021e06a80871aba10fc77f84571e4e02a477081291cb217d420d939101aa02a477081291cb217d4020841b26a5021e0b38ed90382035404280870152146c22d8eff00c23b840948e590082106c08882430f86022c3fb8e811e8a1f04115807d241607b46c480048223035404280870152146c22d81111baa01dc1508270822303bc6cd80a91dc204a472c85f50082035420d935902210a860438eff00c2035420d81ed1d02188471e4271825203541ba8253000a128c064408781523b840948e590bea010406a841b02ce10ec78a82711c0205340ab8e2d1d8a062c03f935907a2021a138c2a101a904a606a8129008e01446ae8e0104e23bfc150c43b113109c609480471aba02a477080d500c20a8478a84531e4e184c13885bd0f7d09c606a82a11e2a114c79382710252011c6ae8061005a106c04542718252011c6ae800f009a021c6cd80a91dc203bc1388dd4854304a40238d5d00a20442094c0d502523c9c22b84531aba3c540fe82a0853b03140574129815203542a285530252357422a84e101aa04a46ae84551e2a07ec762829d02aa380214ec16905fa0462094c1a101aa05a40b581291dfe0f9421d802b1e2a01fc0e0c14d1c5904a606a80850c7202a42008df708b502a620880d5089635742238f15015204460a98e00815302a472c805501aa112c6ae84471e2a05a40ab811905ee3b12054c1111c02014c06a844b1aba00bc0888e0108923c9c2f484331dfe184c2238f15083604a479f88cd112e02a491c8e2d277a06c2094c7a3022303542258d5d088e226206ac11101aa3b84094829d1baa01ec037807703810a7614e8e81025203547708111001e0dd41b58371019e1134716807100fe357477f8427084a3c9c78a85bb09ae13547008f3f090a396412b83051c4a0b941018ea304f2097ca618bc2890b135c2dd837506e207e40fe825506064b72226c1290222113403a8df71dfe3c54211814f1e4e081c762444d9aba035477081451ad110467598d9a853b04a406a8ee102220204039807d03833bfc6ae8e2d084a34e478a4129822207040408eff07ba01f471680791baa10446ae80d51dc201640b38eb31b3600bc07785b5012a2a9448887c103aa11ec0948ae2838310446ae80d51dc204442268dd500f601dc7598e2d1b3600bc0a6829d03823c52226ce810822357406a8ee102221134716807f1dfe18847598d9b005e03bc94d444d819e3a0420881110236020c2088d5d01aa3b8408880591d66366ca3484931e7510460b3811100b215342a9844c81ab044428380731aba00d42088ea300f2375407980811dfe035402c800f06ea05ac04587c1241648e424285b30c260fb4793846b03ce3964129928d0196530a242c1110a0e020477f80791baa03542088ea300e612146ae45078822035408885071aba00d4489829d9d463a046ae8eff0f960a72489c4111d463a042838d5d01aa04441ba836b00f6375413c825f01e62b1a3e5c0590c42053471680771baa03cca6f88ba8a0f3a042088ea301aa04441ba854d06d6154c037807500e237dc6ea82791dfe38b478a851104be13c4620441182ce035408880590a9a154c2088d5d089b01bc039807500e237dc6ea8e811dfe38b478a85110c4213c496c8af517562174069880b281d10460e08f15089a0a860ab8ec48383059c5fa40d582220a846ae842d084200d47938eff00fe38b42088e590bea035410181c081ab044400f800f1af63a0472c807f1c5a01ec6ea805906ea3a8c12980f304be141c6cd809528a603543fa45078222003c7304411822201fc20842a1822201d46018efe8223141c79387cb1dc20444214829c82230a846cd85071e4e021c3e58ee1122609c46ea80950bce00ec1ed85450aae12241ba8c331aba03bc55a8a8f1222095c02881bd1c022b64088935300b64f22619c9130f96483a138c16b02ce09c2489c7cb1dc20a8404385071e4e05ac0b3891304e312540768eff04e2184c20f8e8100da38f2489c7cb1dc20a846cd85071e4e0dd40b4816b1baa244c20f842d1dfe35741f28493005630cc12b8ee492270a846cd816902d6244c07780911ab93b966ea81a31d020dd41b58f3b050609a44808ebb927e02c44ca47cb9d7635743e580909d77141c793816b02d20f8c3e5802b03463a0430a82a1010e017c75d8dd5092a3bfc2138e3c9d7705ac0b483e30f9600ac0d18e810542366c2838f2706ea)) (q (ReplayFast.packedGroup 6 0x21c02d80bb00c202bc04587bf23a601ec2fb86e701960754314865083ab100413894e50f4d032e057800500f24cf494d86191d0901ee043812b00f63a5c065805b05f63a4c14e845301523a6c01a8e9700c215342a98005015e022c3e187bf103a3abc8e9928f0c4a4b8c73581d500fa14443a0429d810e016c09582fb1d2600d403d8e970196018414e846b090602bc695429d810e04ac03d8e970196016c17d8e930dce17dc0b584411d360a7401a87c323ee3aba220c6e70f950bee22494e88197106c21094ea80f704ac043807b01963a6c21585bd1d25032e02d8849010d01ee065807b1b7e0f940958d7b1cd6017c02d808705f63a6c22080bb1d4e51a40548d8485f7032c03f88ba81970f940958d7b00b6189c043816902d6001401580cb26b6212c4588e9b05f622ee0a68e1685f73a4c0d08e410bea001417d8e8f15da4d646f642fb9d360bec4d248b19cd60dac1b8926125d6110475783391c2e0c5c4fc484b8bee106c3d1c6e70ca104ae02d8087001e0014027812b1d261e8c210842b1d2e3a6c424c6270f591e8e09587a30c2e3a5a3d1c00f000a012c0958ded010e016c03081511d1e07c473587a30c460f4c12d87ce8f4739ac75387a3247636fa095c05b02560dac0b3818d031616c40f883d88f9716b425b412b8256185c043805b1092003c002804f1ce239d4210802d1d0a1e8c30c943f1b7504ae30b800f000a013c02d80870386017c3e5890f10921e8ca72812b0f7e474c11f81c90c423c0a095c00f000a012c016808b01e604ac0a98dcc90931b9c00780050cae188c4cb86c507a51f2e0e18617010e1f2c02d47cf8c424d7a3e5c00f0aae15343d6862309421e8e1ba836b04f6538a30bc05b01ae021a1e9c015002e17dc2a286570dae177c36383d30d1a0304347447d8096138a186c11302d9035e31385f70dce020e21e865080b7021c041805b0836214c06b8427085a212c76a80ab001e012c77440d780b6020c043841b10a63b74054842b1e22108477d800f009637f40a294ab1c51016e1ba836b02d6059c02d8e9f08fa39f41868efb0c2e003c06b80f31ba212646c640d78c42035a30bc0ab01050c3604181d907ca016c041816902d60c3472a81a1009a00aa186c08308fa016c73e8e9f00be185c76e80350f9e022c3e0920b061911f602d80831d3e059c3e583e51af6012c6fe87cf02a21e8c760805d08f91f3e0798aea8f47016c0418e9f0c2e3b743e583e51af6013472a85f50f451f2e0438efb0f96395402680a88f97018430b8edd006a021c2fa87cb01e63744241849901923cac115861911864a323e5c5f500c21e8e01a931a8c2f021c02785bf890e4ae2283c6011e8d0766043800f0151016e02d8083010a02ac026820c80b7016c1f280831af60134249808506ea0dac0b3849504fe4844109834b031504ae6f680f31b5d016e041812b03b2016c01680aa84ef4c3c9fb405b810e02a4043805b0906032202dc04d001e155c2a685450aa608ac02d923910fa4f3ca6a80f3093236da02dc05b0f82215404580f3246a4d4202dc16b02ce018402f805b1cea372413b80ec83b3076474b40cb82d6032a0ecc061010e05ac06580870152184c0268e4103b2013c74993b10c264c7a095c083010e04ac74b8061015200b43098087009a390424181d9819208ac283412b810e04ac030861303b2120c05480c9005a01341158e5d0a0f230c43e41d98c26021c36781d909064ae4064802d009e01341158e490bd24bda0ecc61300c24c3c9cc412b810e3c0c24180a91d660324016804d1daa08ac7269399247e21f204cc24f0131032e016803500663a4c7208487049e032a06bc02d253502ae05480868133120c0654083810e0014057800f00b20264041807900ee035c09580ab03b239ac6bf8e751c2600bc309808b0f7e1f14947889d25b2141c9118e7883b30014041807901ae021c04c812b01560764329802f006236146c78d9f1aea227c2f284df1b45076630a800500b202bc04587bf23a64ed40ec826125363a5a0ecc00500b21854057808b0f7e474c9d18309251e0dac03b854d1e0638c458088930816052c7a884ed1d921cfc30b87808157001402c80af1d3e365c73e8f2b005e02aa095c005001e1e8c09585bf1df504ae213812a81af1264041c099000a016400f80af010e076430180831df63a5c6e48d8f012a04ac2da87bf23a61f3c9cd8e7500fa388406b80d904b6098c78186570c5e4a8c0ea86db0cae01642a68553262e1134458868d0a32128c9eb444d8cae007400f854507a70f4c45787a887a715341b583710aa61c143af877e8257106c21684111da9020e0028059001e02bc04184270c261f2c03e83d30c26109c6b893071af2113409547cb884e001402c87cb005e36146b893031afd1f2e3098427015e4a6a1f6c5e707d9020e0028059001e02bc0438e9f1b2e374401785bf01161efc8e980831c5201f473e86211175020e0438e9f1ba2365c002800f0b7e21247958657015e0164017808b0f7e1f3c947809503b2180c04c801d003e02142a2811b1122020c799862f25461f2c12d88af0f521b6c458c6570d8e1a34251872f0e5a4f5c06b48af8cae1dec36c86c68f97021c00785bf00b200bc04587bf0f9e4eda0ecc099000a0164057808710ae1e8c04587c1247207643e5489983a2) (q (ReplayFast.packedGroup 6 0x12748d6807d030d393668c8c111b0a2e0a724c36f06ea37f271ec36f0601037e06f802a9c630f9ca7348cf919e0c0a716c2c90e0938a64d689af0bbd38961db80eb24413886233865e9c3b0b1c0154e17a3ba47bc16485de8b7f0e342b385bf1b11384e38383049b5f1cd46d74e05844600aa700c1d101ca09f26fed1ef283e0dea6fbc7e1078d366e1498d9a9be706cc1064ded85920dea6f2c0d302f5375e2e385c30e8135fe6bf83049bab01f48d64dd1a3ce4ad26e6c895251e4d3a6e4c021027d371603785069b7f02841144dbb8b260ee43c14db78e1a22f44304db3851a49626d7c72f0bbd368e25f84e09af719b46bd4d9f8f4a142a6cdc38328c247d446d835d0f760f126cbc3b106f5363e333946e9b1b06ec1094d898ace524a1fac3f50c153616436856723e6524a6bfc36f04ad35ee05a823c8d67021407f46ad8d5a1acc2ef4d79902608f26bac1b3042535c615481bf1ad308741294515881e1452357c6af0d6a177a6b2c74924d511f620f847c9643185459042e9870a0ba26aec5f526a9356620f93129aab0e8ca234d518bca533a056c5f3015935362b994a29a730e1c8bf4435807a10d269ac04b283934ae03b93789883017c9854c338082480a601c065265d12ee1f084ba88bf0f7c22f47ab87be1eaa5fac38b15c52a962c08aa4934b0e7c4d24683871e1a0a5e1c04128f522be31588ae8f4f01b43d3409d8bee02725d5c42b26692ea603892ce912301ac44849718b2225c2228c45127cd2c0604092f095e7015496e4aed874a47148e08581154a05e438f811b0a252bae2ae859c95c71594a5c4acb8aca4e74a5c4ac7a47a214c1284ab58b6212da552c3a50ee92a3e1c785670f4a472c0b893af23ad27e60e792d0934b15f4856499786fe0a4c1e0450b8aca142a4b8c3b501d6061a489c5790b35243e48785df0e9e0b248ee4911858e1e8a487c1d30d6a47e2481c78d24dd234e2bb85610b35232e6ca8d930ab1230e09b93e8917705ec3f880fc916315fc0928178911b0a5c8db48578af61d242ce926b10fe1a648e28477019e05ea425c59b109349a43ba481f875e3e3a40ec59307721dfa3e7c6b701991f2e1b787c38366094a3d1c27b04fe026c99846d7a2c60c02341c56702e5194e09181768c2f05cc2dfc7e911b61d6a2d9c565016603ec3ea87d7238a219487d817a8aaf01e496145538d1649b229dc7bd02f5142e05981728a0f0ee49e8447d8bce48cc970444d86b20d5c29d444180be4ed21e9d20b28ad0a862b7846125950a76038924e828704940938ba8825713fc39f40d78ebe02ee2d58798815b0b940d840ab83ea0c0a054c0412785026623f868c80f701dc0a140598176016403d80ad010e0dd41b5848301ae09e413f80ab1ab202646a883e51af6141c016804d1a9a1a9c69e80c90456480a04cc05900f602ac6ac80871bee355405684230152013c04c40ab810e02ec1ba836b01ae09fc13c805900f602b42418df71aaa079c2dd849326e634f46a68d510456010405540d7817637dc02c807b015a021c06b812b0c520a741e980a8853b02b42ab854d094216ec2a2855307ca11f46bd412b81ae016403d80bb1bee35546a280ad010e35640958d610d9e183c14e8d5107ca35ec283804b1a9a34d421493c6853b155c2a6946c8257016403d8d5901ae04ac0568087090602ec6988df71aaa15341b58657092618bc36d86c71aa2489c03384230c26102442d889d119a35942ff93430d1a093c3af8213063e1dfa06bc05900f602ec6988df71aaa35140438d4100ca035c6a8829d1ab2108c981429d80b201ec0438df71aaa02ec6988d4100ca035c6a88d45015a16ec6a6841d2605035e6a080ad1a8a141c2498d4d1ac20a7406b8d58853b179c214926283b317dc31387a2825701ec02c81d9015902ee6fb805900f635540568087090602a424a8eb3019200b40268d511a9a08ac69e80ab883a480a03dc12b010e01ec054800480f702346fb80870a9a154c0558005015e01d4038851100f602ec74b8e171d360a742788af4817737dc0558005015e0dac039837500de09e405d807b00ea15342a980710a22021c0b3829d289e384c12f8db2853b383c6f240bb80ea15342a980710a22059c5638acb103e2a7a03dc0ab000a021c05d807500f507562fa8eec815704ac055414186664842095c00f00860012065c06d0f9d02666a68087090602a4064802d009a08ac9018d3c810701042fa928c80f7155c2a6806f0941016e34180c480b3021c09580590c2e016c6fb82fb121d0166043805b0bee1b9c02c862701050166043805b02560a7404c807b01560014057805901161efc8e980cb00f239d411f84991e05032e2a680990a8a155c2a9808700b604ac17d8ed50156363c03d829d015e001402c808b0f8248e444393cf0f7e474c0658f030542079c73a40cb83aa02ea04cc05b019600bc01880990ca6215c6ba84d703fa050204cc0870256032c0198035013216fc7244099810e04ac0b58098853b00cc01a816b05f6194c04c8e48819704ac04380a9019509c600f92b08197021c02d8271019612640eac005003a17dc311801f0cae177c36b837506d6075413c86c70946113434641d583ce4a94251937281970184057808b0f7e474c002807b00b6032c0ea807d253616cc30c8d9f1c62142c0a5888c84e3) (ReplayFast.packedGroup 6 0x37b268dc04b009a0c1a609c0a50a6a1b5c3838b31052e2e047538c131a353a9e1b7822301861276025849c9a3703241d483d91a36084c10486e50c8e192c36e81a304fe51d496b801700963a9c2ef4d1b87520684179860703724b5c061827f004a05ac9a186ae98270ea402192d701861aeca544b819a363a145c04b3198264a645985381982202c45c14c0187a6225a0bfcb6f166202cc60040a1814205fa9bcc0cf261d4dce1ea876aa6d715cc93686751ab92dbe0588b6e8a6b14d41a68194a6c3033c07b4e8f877204dc747535f897a13a4272852710a54d6e2618558a6b30dfc1e253478fde1f740ae53438e9e0dea989c2ff0c0e0c0a979c71f0a314a6e1d88330a15b0dcc26e4ec5894e33f2085ce55058e042a74bc3b12159365e1628d969a03082c1098073244d14d629a8b82981f4a6c1ec467f8ae619fa29ac535032919fe33f876c8a6b058c74b93130dae4d0c62c8c0f268e1e24907838b0162085c76292f305760b1466288310e9214d468e94930fca204ca3386610cd61db42b98d00a6ab159405988b4a6a30f5c80d53478ed63a5a9a1ce97267b1e4c3b553359d0208f274bce9717054c7e1cc83c49d2f065468f86d718b24c7c6079313241e02c410b8e97058a4bca998c3d720dd4cbe03b8138a63f4c7c68f4ec587161f7c407816d1d8a08e2979c38b06020c0c0d4810d25e54c7e62c816326261d1c1c7920f01620a2410b8d890fbe1f94409823903520c0415d82c51062331415b92fe9d2f085c058838b0dae303c0b187471b121f7c3f28813047223540d48cc106020e6c74b52f3a5e605b2762c10d1d89316e2c681869797316c5e58d8518ad4c6e8ec91d6a6271c64985d30b17054c3e2c68137030d4c2e90787071d0a347a983c6310e79483e36b8c10998b0e6c1d18cc484df0e848e2881902f609bc2ba920ea6070eb47514c0f85220a246074e859d0a362297fc3ad0f1a0f62979ce8104711d763f4875ca5e30eb43c68ea2a5db1f7c1d191c51bc94b8ea3c94aea5bb164c8f3523b8c4648ea36bc6d703294b463f083c2a36708741528252916b0a441d1869d116937468d980fe83030604099812f1ba13ace037807304f135763a5881d019a164c3158ef68daf3acc158834d03661b5c1d4821d07b250a48f4825305921a1c345875f060e4bf49a6827f04f2009442246d79d660d3436b82c50e324fb236bceb305620d3494d83d90f1206cc967874b04560b4c2dc91ef0dae1a1c33b868b0ebe4fb471e8307059247a4025934d003200942ef92d10c5234646ae8d208daf3acc158834d03661c6436b4d5d84263164148869d1ab94b4610582090c920242967c7930d0244ae89583d8837b06f48bf52cd8f121daa963c62f0d8d4b0e2c787810efe1af46d752b18e2e1a1c3b352a98f261a0437a52a5816605ba950c38f0a154a7e1c791daa5370eac0c64e21a33638842ef50fb8d8a0a0a76ac3a50b023b54a3f4ff5874a43ea759cff51d6633626e2c0711b893cbe1c78f2e9d670d347594617871e159c30b4f8d82923e3294cce850d051d7646d875ca4d749ac75a4247848e0dea935cd6f01e63782784cf091f81016e02d8250a4c747044d252099caa5062759cd1f24123acc5c15261822a3952927c53d0a821282925c46109413ace0d9838f1d664fb417f8707021a475c8f991da9d67159c1c7836f0f9647a43308eb2a493115c048523b8c4a1e0a473d283258e0952185c30b11cd48c62c6873ea457189439e457f802203b207bc683236603da096c57f074a26940968ed4a2c70e848b1521d90561f7a90ac45d08e9239e1cd831104ca239a907c6990f0148267fa82b119b13c9e7938071027d480e31593170e7945fe0218250a25f03ac13c477986621c7c3bc512980ee4a0a87dc21d04f247e4067869921f62e7a88fc1bf0dad3576105921100e645fc8cf911f225242fc8978d5d0bd2444c0d680492472024444b91f5883619028e1c2130416467e03992c2a2ff01cca12516581d611da8b1c69d1bca43ee8e1947ea15b04cca1a4ff5877606527c7d4af12e13d462be8d549e970aa410e8f109e8b0ed48ee4d718cfa35c2788c3b51e213cfe091831a9e770dbc17f4f37811203fa393c58124f91c8e3918727291d3cce1c9834107853cbe8ed91d71c2704347094f2ba5521c3203cc593077201e2793c2c702060bfa78cc3830eb13c5639b87829e231aec90e4f09a04203bc8234f038e3e1a643bc4eff8eda52941128e209df708f4330866b24da3402730ce610a153bde8f387a8893b06e417f407980f212746dd4eed816646d2774c75f060d3a8e35b8ea284d7070c067826a9dcb19fc9364ee18702142a76ecd8f19f93b665c1850b19f924461b3836f12213b568e181789d9314fc2a784889d8b06a418346b98d720332760d47f24622e7a759c0a50c2d38963628e249d5f1d44110837a9bcb16046f2426784ce1dda753c2c905fd3a8e2c787809d3f1c1c9f64e5581ce395274dc5670eb53a5e15d883081d30e840bd40e381d2038a749c169058e4772072c567071e3a140b840df81ca037a747c73706653a168f991d69d03204c3f24e7d9686142c6264e79837a4aea73ac13f030d39c6904866e9cd7471c0bb4e618fc20f1272ed1c70789396632b825285e30dbc17882509cab0384015407983be46b403c8506893b)))) (q (q (ReplayFast.packedGroup 6 0x209c3bcc2eb0e0e3b12359c28507ae3a9a136c3f5069609b43598c5907463482359c107192a31646908217051202c41c58163020e1d24359426d8162041c136877919320e8c6124779850a0f5c1ae838b0ef20e8c62b811302da1f94409823d0cc219ac9368c4c8ef30e2c77d8d1c84db0a141eb834b01620e2c0b183ab020e41cc6498c99184a1a743a4821724f208f4843880f102a0aec8e088190f7209b4a4981c30a5e1de293cc6610cd649b46414efb822605b43f288131df541ce7538c589d8b15c43b44ea7816239361c58217061a31ee3f28813047a2f2e33082d98ae2483211cc38b02c61e94408836502da0b6411c49f9903e0dbc4fc43f587ea06324cbc38f26e50fd61fa819484eb0e4c4cb40a184ea02821fac3f51a3d20de19f872f82264ef2359c113277a05b43ef87e51062204c6bd43f587ea2e0c60886b30e5e36243f488db28c23b12397ce4d0f311ace608883727c22f2c15b8c591b121f9440987d901620e3408382890d66193c325872f1e6e31ea397c2171b121f94409838d01620a2411c81071d4e2074397871d22160b8416f901d24f241ca753c217051236243f2881301620e340838113277a35ec69083a327d12f2e5e58289042e3a9aa07c2ab11a94f861d59204a783408493c90749af70d8c16a82388d670a2410b86b3047123560e793c1291205f440f43f598220fd4083838d281e30945a88289042e02c46c487e5102623546bd93e11925503e1fa8c591986085c15e839b17064fa61c6874702c61f9c6c443f587ea30429f3c82b106208544b880eb023609e40e1831891c70e7c39488e313491ace0d486b304250fd615583f51c9a4f9a9c6c33f198520de0838c11071a4fa441b8c2516a20a2410b8d89271a1f944098d7b27c14fae3c687ce906f4fa49f5940f17051d5e41b88db0ead503e60880b11b121f944098e4d0f9e2f2c144821711aa34629f5c34b18223164662821717060e343a381631b121f7c41882bd19851ae63c686b89c9b1e3472653e985560d2c60883d527cf1a5c1fac10707ea2d449c685bf0cda4f862538c8287eb2e0c1fa8e4ca7af044c17543f59b121f7c0b1838d0e8e330c1fa82bd1062085478853d1864609e29e5cf1119254f2610e88dd11c21fb476053c58bfa09629e1c7b906194ef6808927920dd4eee2b38d38a75f044c69c87df0fc61fa4418882711b608549d753b787260f0a46ec38f0ace1e948e588dc9d830e9476053b58fbe34e29d8c7e30fd2209c46d93af85ce1d6c0d4866104a54e9e95091f31b1d4e761c785670fbe234446ec68311ba1d6a9c6c10716a22f6c6c28c92a70f1f8c41382e6a6e71e948e591db05c6475a985c2af07520f6290fd43b021225c277fc5f90e3937f61d482a707b12cc646c87b91a711d762b3838f0eba1a0a3b1c023002a0312388c3e907c61382055c0ab06091b5e1da921e82ff128420784b6820f06540bf9373020d1ad605890208a6b0c0c028830082ff4e341eb81070b724c2c29a83a90dae063438886b506de0b24163817f0ec61d2c8f780eb0b2209e413f91e7108a1a140dd85f701920c1c1098045166105fe3b68573019205fc68c8c11052e406c3358cfc8d6b1c44083853507521d2c36b830103764cdc3b193870b221ad42308761897e1562388c1070a6a0ea43af87610e220dbc3a591ef0b22479c77f4711820e1d8438b87110e9614d435ad1ef01d616448f386b51bf94e4600c800f018d4e363b58106a70f05ac18081bb0d214e06012801701853bfe3b687170e2226bc13d81d31dfd1ad64d786b4a68716041d28178a66f1c64989c5710ed92e7e1d28b9ea6174cf408352d78ade12242a784e8a5330f0c8e38726a51319a47a64107820e0652925c59301d625c436292672463492c2519388820f041c1558534820f041c0ca520f8d3209f28dbc0eb236d041e1a68106a36f1aec13e45d58baa17343a04ea7970634649c08d891d022352742c527097a0fce1f992169c0b06940d1827a9753119c9654b818b161e0a598c0e304f251e4a2f4a598c061a3a35ac1d304f9041e0ca81071a3d05ae3a89336820f05ac35a81071a3d26be35f86c30bbd041e083816b8dae3932083cd1f0a6a1aec907818d02d629645c18535020e033c4d74107a5fe059c0834a5994b2483a52dc4bd0a4e15bc1f984e094b31c1c7428b82935f159c8db477b826604bc015416b832a14d436b816b058a38144fc877b052e2e0452d8a590e0e0c0c1808051020616e40c680df1d2e207c1bb8b308ef70ea416281cf066227e41ec89af0f321d343bd872f0e6a1cdc13d827d1c9205f40dd931317520822702c16b0d6b14d41d483d90f1a0b142dc818d1d4e0c0c18080511c0a1ad474b81cf13f20cc40be8137103e1cec1bb85db166138161628e049d4f073c4fc8e05066204dc9fa4e0593f205f4a48416b82d6483c609c2971a312cc61d491ef06060dec08a8e0482d714d435d930b0a6a0ea41ec878d02d602bc0c680eb020f0ea4a59827f04fa52a41b783771c7a0c0c0288e0103a606ec530802b1bfa040c083818724621c121facd21073e330a0b5c53507521b5c052816b25fe3a9c1fa87071a364b5c362827e87eb2cc414b8b8082d71b5c064853507520f646098d1b25ae030ca59802502d6088ca548ded0f321b7436c86af03760fd49444ded8e9e) (q (ReplayFast.packedGroup 6 0x8743a5837b11c20bb415d81588dfb1a043c982d882b31f7c9c6838702c60ea415287490dfa1f8c41387dd0fca219c9c68387045632bc059811305ce06a48d9866108e625c4619811b02b11bf61cf93e685db059c1d4821d0e960dec15d91ef054a21dc34591eb23da46cc38380a503520bb44f6876085db0e1c17693c310510bb61c3811305d90c36152821d020e0c3437e8c9719060e3c95087e911b6363c9e546fd861a058c1d482a50e920e1c37e87df11c24e34661839f057a4f9a37ec3870a161bf467f430d854a0874083830d192e27b44f5939d238223844718c6b04a226940da8c8d12e203ac97148e3817e03044f589ed11c231ac4d28f8f19190c3643b82a5043a238c18680a504a206841c3811323b6265a186c3870619238e2538387054a0ea43cc83d90fd2236c43b88e30cc23a6c531899794ca1d82471c3a9054a08748d981e3225d1d862b781670b2203ac2308477135e1d3c3b048e1854a0874075881e901f0a4407d425d84ba06323b9c28d0e5f0e04730470b8712363a37fc34325a234e2265c499283109760ca8107192a2e0c11686ff04ba4e3415884cb07aa0ac4265870b02260e1c6618ed9057a3132385c3d50aa51ace0da80c104b1132e62c83ab07b21e4c2c881670e161acc0838cfd0166044c265470b8f261d2c8f5857308c2156426786b302264cc237fcd211706097411682b116a21e4c1d581670e9647bc1fa8c590d660e1c68c8cfd1db202cc3ef87e523821f647a880fb26f2343a265c3ab2662132c80846b385223462265d2fd00961a4ca0c43f582ce1d2c2c8857308c215648f391eb0d16130426582e9240109760838c9504ba2e0a1b1c04301890ba606080bf0ef6482216bc5c30d8d0976116825d05624e3417442bf824e238a133c0a50b220eac0b393311d22012c69a84c90d26441c8489419029a4d8212ec3f5045a0afc3cc8c591a3e34844cb88e107560ac41a5856707461d241c38163022634e45308a5d0fbe1fa446d91d70eb60b5c3308831042a095412981b504ce09743b987770e3e15f4687930f026e3954165833284cf0e8c08384a72576506498786931a1e40dc2be8266857f0fd43cc8c591a42347c2b393b507461d2411682b1070e058c15f8831042a1aca15fc22d020e059c1d582bb1d5e0afc0cf88192382159c1d182b10696044c69c87e911b6475c383870b05b609ac1b187730eee1c7c2be8333026e343a1b1ca5d14c2297c1d186c90d421a7c131888f112e18f41b1871f0eea15f468787310e72177c0db864b21910d8e1988333256e075c0be85df036e40f2135c2bb06c60eac99890b500a21a4ca0c826b065d1bf608991da8d67044c33ac3870ace4ec48ed43f5970608b41588b5107560f6419d82e9870e058c359822d1a3e330c3a38567057a4eba116c22d182108e68e291c1173e51fc067823884db0f8c1f393811a9908e634c8282845b06545c183f504720ba40c687890f26041c33a80c9192a0aac058838b061a1f8c413826d271a1bec14b8d1d19821d2408982bd073e0b9c1168c988df70f54808426d8556304c058838b01d6207c10a826c8ceb041c64a8793182615cc05887890e96041c0b382ab0b2211841ea85590cea4e34397467581d60aac1d481cf281e4c3c13e86ff0d861cea174c2e9170514fe37d873c85d306341fa8239020e0ba477280c9192a4c2c15783a90e96059c8f780b107160c343f188270cea0d6c19d859112e23c4407586bb236e0dbc71881d303e21bd4a5384ab0a7e1c1c9eb453f8ed214fc2a087052712128233ac0b11b560e2c058830d0fc61f743ef82af16a24c2c19d816312e23c4408d821510620af42558ca902260566044815885d30e2c11c83a907ea041c1748675050a0a5c5a883d9192633ec660833b15c60af43f18113101d1ad615590208ceb0fd411c82e901920aac35a42e987521d2c0b391ef01620e2c083857326d61da43838675050a0a5c5a883d919263474660833b0e920e7c64c811305d247fc0b64675820e3254058838b061a15cc3b4926d0d0a19d433083a90e96059c8f780b10716041c3f28813047a08541bd86fd02ce1d2c2c8897101d6479c084927b135e50ec0ee828296bf0ecc78a4b51874e0d2c1ec4b438c4e177a11cc239031920de8e08d54847306541fa82390ef3059c3a583ab23de1e24066881d0c56164c35e85711ded0c56a338e8115c509b668c8ed919fa1f943358d78847330441fa83ab020e08e43c98ee516de03241368b5116862e1415b83850512085c3a483a307b2360c1a58b5f057a2f2c843426d87ea08e43c98ee5020e0e2c136833b062a309473e834b0fc6044c6188827057a1de218ac38b16de041c1448217062a320c63d8ae2862b2dbc1448e4c84db0fd411c879307560adc1ec4239970602c41fa810704da1acc18a82391862309462b829718ba20dc61242398162041c1448239192a31761ea8113278120560b18815198508e63598107192a348410b828901620e2c0b181070e92326411c869d11c21ddc29794930fbe1f9441888131af61cba359ccc518620e7c62e43158d660c5264cc1631982205608982bd0fce05b218ac285020e324c64c8c2518d61a7418a83d724f10c5610b80b10716058c11e8315102a14bc3dc94928d6702c41c586b318620af41eb833f022605b4626c7e3101f) (ReplayFast.packedGroup 6 0x164471881671b1a139c08a811700fe4e2481e84bd082a1384716854323de00ac2ef822728f140f65808cc4a06f1ba499b50118a9e15042724849909216727dbd1a310fd3e061b383009dbb48444618b009cf315e41cc837f24ed39362bc839924ed36fe2cf9271078d36560d08edc960b094c73c8254955b1bcc7db86ef1ae9042e085940c939f2ab45828ae9025a2c5a085c17d030603ac2c881671f6e033c67f85950dde3e046ca851b094e12ac37484950b3e4cdc44087a50a5a12f428c8211042635d40858557247a175c1628dbf06f640444e7891b17ea23c24e7c59f11021e944e782891c99404649e8a8f137539362cf88850fb2526407e8ea11d4a3a6474a842708da287a6cac59519fe3e04377817d01ce03ac2c88fb7094e12ac374849527a635ec1088d75021603242e885d71c9a36549138dbf1b2d3e0637583d71f01042e6a68213037249840854ff58a422bda163c4c1058d057e044815e939f273c4a092a113b9365e0b38d969f6f33fc2ca83d51f1f1ba47c0d3370f393cfe1f485db0ba21cf42874f158af2167277dc3e90bb6174439e85189d833b048ad842122dd3b760d282529db33b047e78ec5883e3f62760c427085a454a755c383263d3a9e33080589b2b3be46ca8d571e2e32a47894e9b8c8e489a74bc5f90bfa0c02740c38106fe2cca73eca8f15593986075818c909715e44254e4da12a3edc0a59106954f06840d1820e953b2a9c54e4d4d8342353270ed23d060d2a9e5428bf5154d3316662820c80af045c0dc8056998b33141084df787fe00542ef4de5858a0ecc19742c7858e4fe26e4c5c31d550bf691e82fc998b0bdc662449d893a03126e2c71b060136ae2af85610aba2dd26c1c55f0aba2bfa6bdc51d0a42339217ec4e305fa1382263c4d1098d35e63d281729abb33545f88bf516cd35360d182089a431e945fa47eb8af61fac0bc4d1f8e9a0b14a084d1d86de0c1267fc78d19fb16540ca4cfb86fe0e0c4dc4cf3897a4b2c2458510998b48f417c84e69987471493e4cc1a3de38741bd4cafa3b20f1a654c02f01ea13f264cc3a1292d325e2a784a0821705f40854c9390d2167a218c521011210c2646c0191b9105de1d0816502ed320e5fa87e126b10c5605c866b062901ee0b3807b030d31ee2b8927b0ed10b6e1c787a523961a0c74d80a505b531ae6aa91f11b1d09962b28d3882ef4714415883102ee099418c4c5da3e21d6a175c70705d5309607b8b088fdf0e743f742718c0e1c7210ac21504e2177a2bfc06f0afe024203dcc2506f5006e00d807a98af006c9974c4d8bee082a612c3271849006e010801b01d916ce1d080d30b6509c6138802501d930ce2c7849324dd30c6168837a984b0424380c70105a1304e2b884e0979702cc6e8850a970b01f491248bb81a622ea3abc3a31bc90b562c69304845f0e1411782e105aa1d5a5c1c26921cd2bb62c48aec96df04dc4b84b3183364e2c0e34ae387061d6a4f6d39126d920b63189292904f011c94547ef8fde20b440a4819842e0e141b24815857a0cfc79f47e788aa4da23c1c5c30c063402175c10d05d505fe2c4817e8ceb0cfc175435b868637dc69c426b836a09aa116c1b704150856011801d01d905661dc874d02ce47bc10a40f7832a063411680f702b2087415386d681ef063407b8159045a15c41ad439b867e0c6a1adc3ad0e9a059c8f78789042b483433b8d5c81ef056411680f7042a2e0a174c1670541085610a818c85b7198412c4215820e325415882db042a347a173d1ff1a7108563a385670e9a0eb40b3938d05ce08541c3816318b2330c69c839b057a1f9a173c56704a20dec0d482bb070e044c9c38d3885b7347c052874718b20b9c10a82da85cf0eb43a68167271a044c33a42db870e330c1cd881481ef2e0c07b818c8303163c2ef8daf0d821e0a07bc159075a08b4158834b16a21e343a6810702ce47bc07b8c9713da3094649838f0ace0a441338c830ade0b6c1b7822103023a5c17380c104b219843448daf1b761a648e642e7843e15bc2c981670e9a00ac260938485b7041c1338c8313da0eb43a6816723de0dec16682db0cf21a242ef8daf0d8236ea16dc3ad0e9a059c1bd82cb020e27b48f782e904a9099e1c793a681ef08b40ac82b116a21e3462c82671a3e159c68c8291166203da0c0c22106de059c3a681b7036a36bc0c0833281ef0ac468f8387075a1d340b391ef16a21e341a581071d36475c16d811314c2198417082e706de087c11080f704b206dc0da8daf0ef60cca07bc21f014a0304122877b0a0e422c067814b01ed0b9e1d6874d02ce47bc1bd82550596030405f877b005604648318dc502963e02133cd1f04ce4eea16dc3871dba3462133c7e911b61f8c41387df103231641338d1e84d70304128426782260e1c116815905620d2c5a8878d020e346474d91d70522198413582e70352099c12c426b852208b41588b510696041c1ad82db04d519d61bd82bb0ce91c0e38184c305a105660ac8d2094cb0a9c1d493c893d70e9494c4997854a073c1d78ff48e0b0a940e783af23f11316262870491c733cc0598b7890530a64939415982b206523b0c74f059e0dea186c02100260312176c021018905660ac818c84bb47148e08ec082b32e0c0838c95020e08b412e830d05da0e1c76c8107045a097418681670752))) (q (ReplayFast.packedGroup 6 0x1c414e8413012147861b9836d03ca07ec97a833107ca1d443a785430aa206849b585df1ce6181c74493db1bd60a7428084e087df07940fb81fb16624de422788972416474c3a885550e9e0de42a585430e9a0684000938507de0f94318850d105a4dac3a286070612478473993091d1147869cd81c704b647846e393091bb50fbe9c2800103ca07dc0fd8b3126f2113c44b920b23a64e2c036939d07de4e9c13084991e094e9e0e3830923c50fbe1bb836d04f618ac9b583ef1dad4e2e0f281f716624a3c1bb836d271609ec73b8067093236f29cbc5030e754e2e73b80671b7a4e5c8f0538583ca07dc0fd8b3126f24a3c8e9938b270a4e7473b80671b794e769cd806d1b954e169c8938504b64e7403681c706223c2a9cec37306da0cc473b817d027a4e5e2769290a70b0dcc1b69384a7233af40368e6ea71b09ec8f1538b808e51129c3c4931d0d4e1619891e2a6f3474c1b683731cda3a4430a937906623ac418892b326663a640038e95087232b29bcd1d31d22501470c928f255e3a6497ac43f27112cc60fb81e503fe211c44a8b311d4239b430a93f71d5a4bd474e84d51d2a179c9a984d9007e37ba97ac615020a3a5498a8e0f1d492cc644a884703f607dc0f281ff089e3b0c73f8b311dfa4bd40ff81e503ee07ec44a844f1cfe211c5988efd019607fc79a8b311dfa079473f874f0e9a09847969395061222e29b5c7510e9e06841f186090bbd2cc60ff81e503f607dc3a8855506f2152c2a1855103420f944578b311e6a20b419b8c2b8c0e1382598c1ff03ca07dc0fd88af1dbe0f6c1f28e7f1d861d443a7836d06e6068438f861f06220cc44c985df0bc2180c3038f291e624f6c37c8dff16623cb4615932d84be127c6e94c2b9cfe0c4430f8075038e201c431872b09da4ea414e84431c56053c7894b3184c2195459849939cfe0c441bb836d0c5a09ec79682611856104c2218c2f1e2613cc0aa8e2b053a37fa457c3e51cfe3b0c3a883770aaa1d3c1bc854b06da150c1b981a10c1210e441685df1e6a0cc4316831104f63cb41308c2a889f011c3a8874f0342113c1f288af0c12177c306862d0a1249942de8f3c915f0f943a8874f034222bc2ef860d0c5a4ff49328ee6915f180c30388af0c2a3a0c74486d1265922be28493f71e81113e1bb836d26d6113c4c988aea6c316c43cc48af9eb222bc75e8e6f09324d9c6e14f598c26185473b48af8ea21d342848f590c561b1c36493b31dc622bc77a4f59a7ee14243a6936126f23bbc0048f59020a3c7c06b8f5ea6f30c4495485e7272a3b5a9b0ce7725c639ca227c0470ea21d3c0d083e30c12177c306862b089e14247078e82889f113c9b0850926f24c9c9c0ce0f1e014de67078008a6c33b3ca6785e326c1113e28493f7268e113c26a83ff08fe3d029b5d36b24ca3c129b5c61324ca3a1c28493f71e7a3d3c9b593739c1e3b9a9b5c74d020a3c6c06b8f56a6c3383c76353479c1e3c5a6ecd3471b9636f444f8dd8a68f4a3c8e9939b1d0e4d3c73b53319cf63a749cd8dcea65f3bf476f84211ab54c3e2f385e51dd54a363108c0323aa020a2d2c233251913ee2d284faa61721ac3f48bf4961f199c21d4afba6162c3c3368afaa61719ac3348afea5c7179c20f92e0a55b188c317820ca553185432043c180d613d42064177872e0df415e83c102ee20ea952c36f27a14a6634e8d648a77034c29d5277872e15ec93b5293871a19a421d453b8af6157c29d5279824649f419f9346a48f1184923526da4da49e47f247cd980653343e68804803705f400d5279a2b210ac8bc526da4da3fbc210915ea4db10742128fd6a4c300bc9cb52258c424ab2453c46d0076229c46252018082024a8dcd28f08193aae1cc857d23723aaa8ffc54f0a8213828f8c58327a53e067c083d8909315e442451db82460e743f551d98f2a1da28e7c5690a4a473a6bfc1b31afd0afe15e82bea39b0a549ac4911859226bc48851bf87060a54334943326b1468e36987b7110945be2b08a96a2b716542dc82a09dcb1e4c7724715a4d2167a342c6850e2a1db28a9c3a310950bf617e842d084e4432897c34b281d447e15a92a8a237159495240d78dd2035a056c03d015913161c394b0859f0b3c262437586ea01643308254918f01b44634857874a215a3d1ce050f45443e2c0949495970e2c565443b8abe10ea81ec38120791d860b48760a19317e488f4fb78af23edc2cd50ad8a02387284ac51d1815421e1c68758a0e7157c2b0895ea07b4b440b9503789aa0c0a7c7d1f328c13c461cb88b09d8b2a3c341836f237d03a606980e89c5b30749508b369c4316242884c978a8e325a70ec07f0831363631a85de95eb22042ce405780ae5032556c52119e11e76290851d15e90bf688784212235089e2ef82211c41015e556805682173f3c7628fe680af1b840858591094e38c411384ab02ce16543ce83ab07aa5064064852d097a140425085410aaa11a48f794af022e0bf426a8056998b3ee47d9841f1f691e7667f85951f1d0bf670e84e8844f1b842ca8cff0216164425590370f3a0f5c1ea84a70dde089c250854f0a820bf41094227821612ac2ca8cff0b2240dc3ce83ab07aa129c3778e3107ae089c38d8713207a10546628f1106ee3922662cedd1989089e245859102ce089c91e8307215a0c02113d4190192) (q (ReplayFast.packedGroup 6 0x3b7c3a2842b09fe3c4a8f0c74f0e9a10bc2168eef1db613fc3a24b9b86e60db4197804717364782920c427085a3b5a8f0c74f0e9a478439e8d6aa3c3052c3a7874d0e7a38da5cdc0471736350c7a1c14b1c292e6e0238b9b0c5635ac728c14b1c6d2e6e0238f4303ee07e41b9836d065e1d3431b8b9b061e34ec7158e510e7d378e0ab81511c4e135c6f14e519c46109c306854b0aa213b4288840b10aa216c905889d27ee38d426a93391c3d2e6e30681f9008e152c2a893a31012216c5cd84ed0a223944711814b1aa53946023840b197e109c715932f028e377626b8dfe997f011c6ad8d3b083e051c6a784d71a6d2e6e3a6873e93fb178c99043c19e26109c6ab41f786e60db419780470a96154410881c103ee183432386230c4e14641e08d6b1d9e3a2c71b8f0b1ca23c7c2218f5e87833d0c1b68373065e27f41e08a2386ee0db413d8e991cee3c1445fc311117d0f061bb836d04f61d341e08e151d0e0c4c27a8c35197e1a7465c43c1a5660c44404885b078238cc61a82611c3127f61bb836d04f60dcc1978e911cde386c75e8ecb062e13d46ee43ef9dea10846b741f783420dcc1b6832f008e08442fe81c10ea21d3c9b585df04220fbc1f2837306da0cbc4fe81f714462e6c6b58f0b08423bba5cdca0506220c5c70d4a239a8639dc2108e7293fb0f941b9836d065e106c327840908863a347af88af86222812221c74b0e9a02ea204ce6f1c363af44498ece87df0dcc1b6832f07de352c70d814d1d7d0fbe2a5855107ca14641f78e151cee39ec74584ef062627f21f7c3e503ca0fbc71b8e27264e388a1f7c30f140907de2a5855107ca14641b9836d065e1d344fd8a2314621ca47678e8b061e38da0f2c1e51aae3be42108eda83cb07946a784251dad079620e842b1aa507063a7874d2455011e3a7836d0e9a0dcc0f281f703f60fbc2218047065e0704983840906e60db4197854b0e9a1544288873e889f3afc2118ebc88130cdc204936b09ae113c75e8b9b1c45113e19b840909ae1354457862b06e60db4197874d0e7e473c2278c699d2237bc0a38e18889f3d643a5874d18d2474c44a863d0d921e642274c69997a31a470a81471bd532f67378ecb272208fa634c06d1112386411f8e3288130dcc1b6832f0812107c70f8e731d720c3c74a8e7306ee1d3c1b6874d117209ec77388bf84c230d2384c4d91be910267ac837306da0cbc75e8e991cee388c76b94050bce474c44a863d0e9e1b3c78792c11e090706023844307de07ec0fb81e50ea21d2c2048f5903821c2445f8c691d7a3a6473b8e231dae50142f3880323a6482c44a863d0d921b4478086030d1a120c2358d9100760fc2634c41f1c3e39cc75c9405061e13d4403814710c637d439584d90df23baa45fcf0b083e3bba384c54b0aa2146426a84d70e123b3c71b81471c151c261b9830306da0cbc3848e6f1c363af46f8831709ea31a40898b5c8e133d643848e151cee37ac744831309ea0b8c634470986221c2471a8de31c46179417186f9117e4cca384d405100e218c38484f51737051c6fc470986221d2c0a38cbd18d21cac3848e088383152c2a885191eb20dcc1b6832f16622e6c77c8ebd1cee388c785830f038137761308c2e9b6b1d2c3a6879b089e0a1e60a8c5f050e336a4c9c4b30e861bd2023c04713260fba5cdc4231cf63a7475f8f1f268e01b495985e30da24be2598cb31083e108c76d4b319df210a476b499388364a2a457c5e30bca4c3c413ce0f1e81113e3678f5688870fbc221841b104d110e0ff81e51cfe07ec7618e2b061e0db41bb81f7008e0fbc20d84091dfa0dcc1978889275a09e47508dd304be152c0c38b9b1012216c310806d27bd102603a83ef083650f21f7c1fb03ee07940ff836d06e62cc48e983ef1d8639fc75084091c5622bc77e844f066e110c79a8331132642b2457c3ef03fe2cc40f293ff1cfd113e1f781ff1662474c0fd8ec303ca39fc0fb8ea1081238ac3a7874d089e374c12f806518060714959860d06124e1479a444f83fe07940fb81fb07de3a8445783e51662474c7618e7f0ea215541bc854b0a86068424f8f2d0c3609840e3844f062220b479a444f8a861544615440980d22224187823f1dfa07149968f2c87df2cc494791d303f607dc0f2836d06e64de41f7832f081218549cd844f1b6a01a4a17823f1b863b2c75f92d9093e3af26dac74f0a961d342a88e1b1b6a377471b84951c4614440368745047e18ac7194ddd9c4e0c4499391e0889f4e6c30a844f1c3636d46ee8e3706224ccc8f0c1c71c46098424f8e329bbb0cdc9578e22889f1854a1792fb1d9e0cdc9578ebc881307941f78b31251e38542278f591cee01ac204444f87de079470a81fb1cde011c227807508860242227c14f1cf50fbe0f281f703f62cc49bc844f112e482c1f7860d0c2a47847ac43ef83ca07dc0fd8b3126f2474c3a7874d07de4bd49cd81c92746096c1848ddd24824e2e31893858a1a1d12920d28f23a608fc9d183090392096c9cd85550e9e152c2a1874d0aa24e143a2862b23c649029c2c4ed0816478c6e54ddd861207ec6ee9309a3c6370a6eecb3123a64acc8f18ddca5eb0fbc0f28b31251e4bd42048e76a5eb07940fd81f716624de422788972416011c1b6837325ea0cc48f0862d1d0e1b3c9848deb278e39cc21c928aa613) (ReplayFast.packedGroup 6 0x936216933a84971d442aa83790a96150c7778ed707ca20b2055cb9b049a02ac15189ff03ee1bac0818e6f049616d42f281571e3916d621392a9113a055c3e288c70b6a01dc6e749ff89be1baa125c0470c7208444ff936b0e96178c2f28da51e82092c2438dc893ff2e6c12680ab054639bc21394012551223e0a98dea8dd7055c0a88dfa85470934055842700c20a8c37584d51d111bae9b5860d04ed0a8e055824d173613549b5860d09ae0a8a017c02f006235da151c4270546054470442a3a8024fda055c24d008e18e41088b9b03ee350c15184d500da4dac02383731ace179426b8d3701560b8c57982b305621bac9bd8d6a8dd70a143a5874d0e3e18ac2818d632642327463a8c9f1d56323a151c04726d6355c21193271ad618ac6b19321280509369b5860d0c120f8c023863904222e6c3a8855506f2152c1b685430e9a0dcc0d0824d1a86354c0cd882d0c5a0cc46b58d6306224c843758d5714060a8c7288ccb13fe357c2f1865513fa225c4478721082a32e2151c04705660a8c0aa8d36940735ac3a68d670bca1be46638a03199e18f41568897186a1a7c44746eb808e0dcc26b8d3709aa359c05582e315e60acc636424d808e18e41088e03049a3c0472886eb1e1d09367018b9b008e18e41088de30c120f8c3a8855506f2152c1b6854306e606844168331049a32f472886eb1d1a3d7c02f8311250202245734cbd9d06002478b805f085e4a02126c37309ae13540558af3049a32f2701cb9b008e18e41088de30c120f8c3a8855506f2152c1b6854306e60684703882d0662380c26b84d501562bcc15982b11936336c19e8cc69c074dac2a5860903420f8c2a187510aaa0de441685e30c1a38bc7018e6f82ae39ea717c1571e3d381e2f18b9b008e18e41088de326d618340fb8e7700be380c7858e07112a474c9d183091c5e38ce0ab8ef89c5f1d34281873e9c0f4dac30685e31c063c2c31589fd1e09380e97c93449bc74dac1f586c91ca2378c73b8f0100be178c3658f050c563c2c92b842f197e135c0a88df89bc74dac30483e30ea215541bc854b0a860684416862d1bc63d4c36580089bc74dac31683eb1bc63cf474385e300be495c2178cbf09ae05447034de38d96055c78b84d7197b05447014b9b83ee011c1b683731a9639bc5cd8eb9197a3af42db833126d618b476586271d86183402f8de326d618b476586271d86183424289fd1d8d32f65cd8eb926d6011c6a584011c5e3b0c0fc86470c4a188c7488ecf197a202442d93491d7e110c7694e2f97363ae49b580471a9639bc02f8639084e0844717939316423b1c72886eb1da538be30686c91ca23b1c9c9931497372e6c75e8e2f1d86011c23e8d4a9c5f011c6a58b9b1d7a108473781f91d2238bc3118e329c5f3a447378e2f1c6750ac7654e2f9c461b747694e238ea21d34363825b01952e6e3a8874f03420f945cd8ec30bfa2d0a5cdce6f03ee011c6a585b71d9e187c1b9836d06620f9431c842d04222e6c3168ecb1c464ecc36486cb1ca23b1a711c05f1bc722548e981c91882096c9844b9b8bce187c0238d4b07b6017c0cd87510e9e1d340d085df0c06181c0dd8ec71d9a378c37c8897112a223c8e9865503923b2c12d86e30d8d16de3a7874d0a1a1026318873a83ef011c3a7836d0e9a0dcc19781f703f216dc6a58e6f1d86386c30a84091d9e388c7178eb9173638cc75e8631029a1d1427f8ebe97371d3c3a693b30d92394445c8b9b1d8d38ce30a805f112a474c94793ef266538be0238d4b03f23b0c711805f0ea215541bc854b0a8606841f18609105a3af49c9936b0c563b2c2a581a107c6150c3a8855506f218244168ebd00aa011c6a581f91d86388c7198e2f1d9938ce30a85e5119a18fc75f86cb24463b1a717c14d09aa3afa711c42d084e3ae475e863126d5102602385b71a9639bc70d81f703f23b0c1b992fb23a622542048e23085e10b475f8eb909ae40dc5794e239aa23b3415181451be1378e3a7874b085a35441388ecc881307dc0fc85b71d8639bc70d92fb23a6225430a80471a9609347638409084e3af424989fd1d9510262f18e6f1c364bec8e988950e3e1854204863f09262e6e3658eca8b6f07dc0fc8b9b0b6e4bd40fb8b9b0b6e388c7a18de31ca218442db934523a622544fe8e2e9bc716dc3648e330c8610b46f186f31de9378e0a58de29c6722548e993451e85388e5cd81f70b6e388c0a586e31c65388e7118e5123c2178c717c14b1c5d4786308863d112a474c996934523c23a1a996cf4300be495a711ce231e85478621384931ced388e3648e510c22017c95991d3112a052c7198e2f262a109c2498e229ca31d443a591e0997f3be476d8f1b0c5a4daa2dbc1f9008e356c6a18d3b1ca216dc9908d630c5a354c4498cbf0846355a2dbd2fb23a62254403886306221854023863d0b6e179c2f2872b1a9e359c27984d51aad4c863a8874b0d921b2c6af91e1849a2962728d2fb23a6225430a80470ea21d3c0d0936b1a9e179c971863d1aa60f942ef86031abe1b2c71bc4931ac52e6e0fb81f906e60db419780470e9e1d345cd8e37260e35aa71bcf431c6e18c47284e3780be0f943a8874f0e9a06849b585df0bc2478497a8e370e8a13fc9904e37a89a38da990c74f0a961d342a8873d0a254bd60a58e2aa3c31d3c3a691e11e6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d405d841b085e10b4213821b027a10240dc81bb03660d341258e951dae08fc17c424b85ee48f41f1844104b60684911863727361994249824a8ccb264c6da46378c2a066c3a8855506f2152c2a18e991d5a3a9441684931d623aa44c986f90d9627f432a8a6723791026204811f1d29102611f811f1dae0be62498ee6823f2bcc02a8377023d0bde2f185e51e821214783421b9d3a08fc65f40bb81561d3c3a581f7015607d400180bb04360bdc17c805f015607d400180bb0436225411f939b1dce371c24f93ff1dad0be605581f5000602ec10d82f7112e482c987933a85ef4c3c02f823f273618549d183090c7e0bdc6a882f9006a11041488d2d26021f0217cc74f0e9a3bbc45c8ee685ef3d3c24c8dda8437185474a85e70c82179c919413d8e9e1d2c0fb40bb800602ac0fa87510aaa1d3c1bc854b0a861d2c0d083e30c1204f410d80bb105a3ac46a881f71d5902ee10d86151d3202ec17b8eac81771d2c3a685e5119a18fc74e86c901763ad217bc4df09aa37bc0a98e9c84374dac02f8895251e086c754862d246a3a6210dcc411b822254947860907c6185402f93a30612110412d87510aaa0de42a585430342478c70c92fb024e3ac44a2882d1d3107de17c8270827b017c11f800327364dac09e8895113a1f1493081f70c5a086c125c4991b95086e001805f272604f20fbc6091b423d1c9ff8f04827b017c11f936b0c1201541f18003015607f40fa80470ea215543a783790a96150c3a581a103ca04f4315882d1e7a3c14911847f1e361a544668df304e23d3a09ec1e500be08fc9cd936b0c121d443a581f70c5a04f400486db013107de9b58637090a3cf20f2c6d1164104f66a8936b0c6e12646ed84df09aa36c40a9933081b70bdc579402f86124d5a001c02f015607f40238d5b1cfe07d4750805f01b63bf424984951e5a374c30d823f01e6202410d87c50005036ea159367027a3cb2017c0ab03fa011c6ad8e7f00be07d4750802f1dbe4cbc2158f1309263cb4130823f100a1f4c24a8dd301e6036c0ba869a805f106c05581fd008e356c73f805f03ea3a84304936b247a183423581f703ca3bf42128f1309ae126c2088d99005e3ca411a80f50f9a374c14d84991e59079691e80ab03fa07d42a1855103ca2bcc17c82f709ca1404252852c83ef02ac0fe80471ab607d4715824b1dfa079457982f703ed092e0fe80471ab6109478984d703ef05146ff411f823e488c12a41e58c1207947a38d9883cb0ddc052848504a904f624c8dd2815704f412580ab173607dc3a8874f0e9a0684204936b1dbe0f6c0f283e50bbe17843018607036e3ca479886650a1a1cea332ce7f03360db43a5837306623cd430f8311268a1be44058ccd17d619942e041e5827a02ac204936b1cfe011c77e932f03d20792204c24b015604f473f8b9b03ee1d340f286311dfa102439f8309272a106c212937f1e2516de77e804701164cbc21281511bba3c4a204c50303f3055c78941e5815604f473f804704222e6c1b6837306623cd418881e50de63ce20f2ce511e521d2c3a68cc7199a19a45f58f3905621e6a09ec24b173607dc023854b06da0dcc2a881a103f217f408284090c8e189432486230662079409e850f08860f64656834119a104f609e874d195a33c467287291ebd04f63a5874d0f321e6c0c4813c83cb0dcc1b68331034217f408281e50b6e288c78545b7884a16dc3a5874d26c116de02a837706e63c9426b84d505f616ec181825515e507960f2844307de3c3a204c1a10bfa04140fc824b173607dc02387510e9e4dac2ef84090b6e106c32886ef1e1d16de3a7874d0b6e1cec2818e328b6f39dc1b6837306623c2c18889fb02ae114c77c44098b6e108445f8a0306e60db419888af0812193c51544098e9a102453e854b0aa21ca45028a5088130dcc1b68408940b143c2218e8c94073ac47458a2b0c9e388ca158f52917f16dc210874f0e9a1cec39e84ed0a060c2473786eba6e248922dbc74f0e9a39cc31085b71dde1cec39e84ed0a060c240f29333263a25122dbce7306da0dcc38f831108130cc4502424b81562e6c0fb80470342356c0fc85fd08124dac12544099a86351c1bb836d06e6189431183311ad609ec45f8d62849704146a98d430e9e1d341258d6b03d24e5c0f241e98c4201b43a7874d0e7607a439e424b9aa6350c1889395083619443778d6e820b1d443a783e5168502ae5cd81f7008e0db41b98639042202ac1258d431a9e18542f386eb1aa6041400080651a6616dc1988d6b0622102431e932113ff127c6b14409808e179c30a8897112a482c8e981c704b6006c2808d5708524d4a082c0470dd6354c30a874f0e9a041444a91d325664e8c6b583092715041602386eb1aa601fc2f38615020a355c28084091ad6495c31e841b26424ea46b144098e9e1d3420446eb8bce1854023806d083e495c6b586eb020a4ecc9fb8d572642359c6b7850327ea358a375c41f00da4e4a125c0ab008e18e4108824b00c2356421386130b6a1bac32145b5884e01849c9424b8156011c31c8211173607dc0d085b51ce63b5c02f861504964d148e9889509263b9c4fe8ee30dda3942375d3150d923944771424b9dae1d3c3a68eef0496143431893890bc21d1420d93fa8b6b179c21682a32416225c32092a90c1e4e1c7ac42a38bce) (ReplayFast.packedGroup 6 0x1c01d800303c23a640f38efd0ea21d3c3a586c90da21b3c7808f050c061a3442284a312290156003803b0006078474c81e71dfa006c3a8874b01ea364402a86c90da23c0430184830d19015601d80070006006c0f38efd0132014201dc1a1000600bc3018051003607840f3803b1d423a9404c86cb09263aa201dc1a1000600bc3018051003600ec02a80988077000c0f381e3003606840178607007618d404592f51d85026e2498f4e8133036c321408b8a8615443ff84e080ab1b4436784931e79014601d801b000e000c0f18ed71d7218d40a581571c3e1ffc76d403b8036001c00181e3034218240178ebd006238ca017c7510e9e0f946c6401b800e000c0f081e7008e1d443a781a11ab6351c6a983e50c6a177c3018d5f0da2190c44a88a91c6e351c6ad8d5f0da2183c32a8495283634ca003c00303c2079c023802f1ab6351c309808b000e355c00d8895251e00ec6a7936b0c6635ac27792908077001c2a1855107d630ac023802f0006079c6ad8613000e355c94e8d3700a210041f5845b0bce015404581e11a8e006c44a928f25b234ec03e889724160f743a8874f0e9a06846b7803b1abe02645138ced144a4a8c2ef8d6303ae18cc32a8cab0e4635aa04ccd571ab6184c6a3801b112a4a3c96c8d3b253a34dc081840107d6116c2f386e11ac64d3c4538d331a5e026c515802a80771ba43a8874b14b21a34127846b1a5e00ec1f64055808e00bc00181e71ab607846a3808b0036225494786130ea21d2c36486d11abe180c34681e508d6353c8fe923480374b8497186430bc207946a740078116000c0f38047005e356c30981e11a8e1d34003885b113a14249fb8d5f1ace035c6b7400783421d3c3a88007008e000c01781e71ab6022c0188d4f00aa34ec2f380990036177c014923500ce34ac699401b83a6075c3178d63269e006c699409989da101202ac08b0006079c023802f1ab601ac91a40078006079c023802f1ab600c46a7808b0b86015430980068063000c0f181e106e600c2045c00303ce011c0178d5b03c607841b9841f0846353c0188d56805f100400181e303c2079c0238373011600bc212932f1e2600c626a84d70606047a017c00303ce022c0f18ec300c21004017812b10ba1f1c04c80311bfe135c0fc412b805e4dac306934a805f000c0f3808b00c2100476f8035005e026600181e103ce3a840f18ec30b6e03cc0ab814b1ba63c4c3528e2a805f01843df928f005e4d7479a402f80c200bc27684068117000c0f087510e9e184c213808b07c6182495185b50ea21d2c98a86430d9204ac93280991e7904ae3a8874b01323a92045c00303c6022c23e8eb8811701846ac808a81bb140c017408b81163bac0ab81510e123b6a055c74f0e9a18cc19687448117109c309806104ed00be3a7874d0c661cea001c047015607d4001802f1cda350c0458e7301ba11f473b40dd885a037473d813d1d1202ec74580db1aa102ee3a7874d017503761f2842d0ea215541bc854b0a8606840958e8b105a180c3038e831d121b4406e8baa825710b42f394cf01b7225c90582a2811700bc05581f51cda000c0fe837706da18249b5808b1cee18b413d8e870d9e12142198f47247a0954579834d13260a1a045c02f0156000c0fa8e6d008e350c06d8e7b084e10049b5860d06ee0db404580311bd6137c74485e5119a2254947894526924b642768e8b1c2a18ac190827b00363762045c02f0156000c0fa8e6d008e350c06d8e7b011603d40798d811b7a120497e888e811700bc055800303ea39b40238d4301b639ec213806126d607f43a7874b011613f43e28e83113a11fc4668dc91d1237cc13840db8c12111c24d84111b0232a47414055808e4dac6ac8d4e805f011c001861500aa02ac0fa8d47037222548e9939b1a6607dc184928f027a00bc6ab812b1aa6086c20d84291a9e104406d421b8a86154410d936b09c1086e184824b1ad6351c1bb836d0c5a09ec6b1821b04c2104c622424b8e9e1d34983412b8e9a01b42119325244a4d8c6b5402f8006011c02a80ab0c2a07d46a381b9112a474c9cd8d3303ee4a3c0958d6b25f634ec1258d5300da5144017424b8a02127c10dcd4706ee0db43a6827b1ac60984631872918a907de0e3933304c227fc6a9412b82560c2419092e71a7504ae3a7874d025622e46a9945b1ac507963a8874b0d921b4404c8d5e8373015402381b91a9e182400186150ea21d2c0f293150c86357c364809883cb015402381b91a9e02ac0fa8d470006185420d81e50c7a179409e8d6683cb1b442088d5e8373011c05581f500aa351c00186150bce4b8c31e8d530d9e38da05dc63109fe1cea02ac00301760154213805f0a2d015605d91d3112a200c9058003015607d402a81b9027a079474a8e9d17563ab20f2d30f0c2a4aa431e842f085a1b3c65f41b98e9e1d2c0dc81f705ed06e63a7874b03ee18540f280db037210cc74c41e5a3ea10420dcc0db083610cc0f28f0081b718241bb85430aa2126c272825501b5015605d91d3112a000c30a80ab03fa07d40d0813d03720f8c02a860905ee047c2239223069a48f431b821b0da218f210dc37706da3c04249827b1e7a264c367826118bd06e6055813d0176474c44a88032416000c30a81f5261e09349878e951dae124c9dc8ee68177017c00180ab03fa)) (q (ReplayFast.packedGroup 6 0xee01d932e8fc30f941f38a31221e25ca3dfc74b132100a60fb802903291706a4d8bf489970e2c11a81728053042c01484cb0946251a265c0290216078426584a31459132e0fb8a610ac200a4085874b0ae6132c3c487e1092e126436284a323ce272c48a897301a6377a265c5730e9607dc530810b0d32125c25191e71462059c6b283a512e500a60fb8a610d3220b40148497099616dc498859d10fe22048e087a50b8205c408687be8b830d441c3877713ea1c642e0493183ee29842bc857b0aee09da2dbc1e1105a1b8c52285791aca16741a889311b3e2202265c5d10bae00a436383a90d3225944c585b7099500a644887890052005c3df876b02310c561c58314932315c48f345b783ee29844168029003e15e42ce887f23821dc438f85b7225e04fa4c5c1f711ee2982371c6e3150525de2bc857b132124f60018377054e094a495c3e507ce270c8878968924b0a9c2f748f7905a15e46b2859d06a20e9444088f71272367c4bb46378c6e2492481c15120cd23962b0885c919b3c448e394da917f25040f089dc824b147409287ea917749c41e148af9a4222023f0c1670fc11ade35b88a7877633f2448c959111f078453b4839907224e235bc58f0d6e240c50b485d8b32481c262483983c2262a416c5610aba252a406c3a111751f863a692dc8fa71a043b347cd86860f0a3e3c6811ad11f161f183e90e321f062b884e88f7f0f8c1f4857109c51d163e593ec8e471f840b84711858a0d1c18147099296257c49e860728c117c61c18f328bb70e9c197432da40e167a018c03123ce1da438885b9065a14ac31f431d8732212a018c71107c63bd40018e690be21d341b985d10bb60c7416983010e12106c293942d0e7621340188f5e8e131d2c31f83e51e1e0f8c77a841f07de081c79c431d93e2000c73483e31dea17c41f28f0f0e9a1744014801f0bb60b8476987090836149ca16873b108e3d7c94788911c7604fc18e92af1d191c2651583e51e1e0f8c352c01f002e02441f7466587ce0fa47ad8f5d0ab10b5e934859683ef0b5c25a866505ae07dc085801707ce0fa401286f10b461b9c25986a5122a287c2ac874b06ee000c51682531346031c33680b51b391996085866485af12a416b46e383c2259216bc2d703ed1a9600f80172572001234dc2a723d907de25481f68a13000c72d8f291e7a36749268ea483ef042c1f2801f002e16c434d850903ee3c3c79c809108fa35ba34dc5b1002e00944a38915094a287c06280b31b5119962b6863f945a07844a3463792fe034c4ea46318c6228e433689b28c63199c33489a68c13447485c8237202917be1d492968a7717bc2d245178466020a220c2332519042e00b841b003e02441f183e50216145c29d84408c0f324c46c444187c60f9408584410a2d14ee377926c8a2f3b04212842f08564552085c53b0c0e1bbc28b810a8c0f0f8c1f2926c8a2f0f941f18517083a108c7e8410b87ca0f8c08545c187c60fa4609453b8b92174420d853b07c60f9476c86511fcd14ee2e485d108360f9429d841d085219447ed45b787ca0fa4a24453b8b92174420d83e31f9e0f947e684230ca23f4228bcfcd08523f6a1bcc925126219a447e42a38caa39c20f0c2a303c20cb62d681f707ca0cb428485b106f21074786432d83ee0f942d8832d083a3c3a284c3e707d2169c27ec5a30ab112168ea80928883106c16bc5d10b9219420f0c1e114c109c6138929e83f33e3c5fa41e187c6078416b88810f4a472c94f868323ae2ae408680a50e0e07e2209c299078d0b5e2cf851b05ad078600b8025018a0a8c20d84b703c2104c51f838f0a1624aa209c2a307ca1e943f4888111b6167c55c8429083a28fc23690270dde40aa0f0c56703c222042ce8537147e24ac204c2f725410786151841b0f4a10440f084c50811104600f8017012107868e58ab90f4a1a0c15183e507c6015c8ac8fd7084e458436f86f122d2078411a80f511fa04a416d81e721dd102648392a113cd101e440859e83c30f941f191190dde07821b2c19d033e0d921f6c3a10a750fae14792588737159c41c8ab886f316c4790432d8b623c9218fc2c5068e2a3a16bc3e307d2485c12682d685fb0af41cd42a3854628ac25582fc84ef09dc52b42fd94d2099c49542f78166239216bc56f0e210a8e51584a3147d07de2d885a703ed0a6e1cc83c284ef52dc1f28f3f026e2642138d1f315710936383810d01c9086e3a682a083f3198496b41f787c63bc477a85a323cd07d61888261038d07962f4863e83c30bf466241cd871a19a42af875a8373195c16b868c833715b48ec414189e238ea09ec6f326c104ae1c7880d157104a602f829a823f0f5c3cd40558dc6015204cc74f0e9a18cc18f873c8117154427440558ea21d3413992c680a316ac023c74b0e9a1bbc3cc403ba482354c20f8d4e80631be4094401b8caa1b2c337400783361be418b85c110160732001c37706da0dcc023800303ce07840f1801b0836001c31a8b0126d600ec0288d5b085600c4789405188362c0431a837706da0dcc21684290062355a01dc41b160218d41bb836d06e6353c76f842f1db600c690d90ad09fe0502003c01b000e000c0f380471aa63bf4217842d1df200c476b401b8006079c003803b1dfa006c02880db00aa001c01d800303ce190c77e405580aa) (q (ReplayFast.packedGroup 6 0x1d3491591c283eb07d4787862126661e9c601830904b6478c6f041f5a7123d7c30f81f518063d5c24f8de08bcf179c1028f390d2a1a9c792842926ee3bd2353c695040a3ce40f58e8d0bce3b4c0018e6906da0dcc9b48e0d250e1fd48e994051c764a2c00980491dea107c78783370a020cc409f4695840a3ce40f58e8d0bce3b4c0018e6900ea01c47878e3b083e108c4448ef51e4a200c91c92870c77135c70645e78bce18ec1028f388c77000c73485e91da618ec7069245250d19162e1873a8c773b4c0229369251601d471d93d91e1d179e0f58e8c8baf18ac0f445d1868623322e4c4bd0a4a13822e0cdb3238e1d5a284c3ad1701131e118864489630a4c9ac4017802e1a9a208c2991b7d0f9e2b0891324e200ea00bc595002e06520fbd407110106161be87cc80770e0414d40298b260a8a012c87f0b3d005e0128029002e164c1518890802f29f42088017007600a40c2916507cd061600b81f714c215e40b380290e9615cc4ac91e70ac206142ce847710fe20dc4ec403b807629a2208c03b14d21044258869d13b112c620881f70f7e2982208c017005245921f4c2910746469a1f3c1f714c241cc37183e3117d00960fb8a610076005c5348959130a15840128a7d10ae0e9494c89d8804b0094448426d874e09b21f2c5791aa90f8e1d1929886f3411c5c1913084ef0ea415391f88077224437e8017802e2562018c2b716a1005e0fb8a61112200c4772882d002e09dc01d859d11021e94a4989b684ef298435b85750af215ec2bb8977098e09da018c95903ee2984448856106f222043d284c50062241c47e838b02e204343e2403183ee29842b0837911021e9443f91c5292600c41f1859303190f8e4e185890b2226ac0858968806307dc530856106f222043d2949310fe224401482a3138600c401483e507ce24ac07584a086f307dc5308891005216742cf85750a3624c4151c78924dd09b61a3947282170e94458405187ae0f54109403b91e223f413685c1123500960148024806315e42ce887f110247043d294a1136635544cc40258f12206a00fc3a92409005e3a5874d03ee005c00f810b14c2009425189a3145a00c451840258e961d340fb80170bae172434783e90545005e25584a7003e042c3a58a2d134600ec2eb85c90d2a005c50f866d004900ee01d874b03ee175c2e480510d1e0de425183e886f31d2c3a682a38f323d32028c4ab0077007c08580030e961d344d18a2d146200ec37786f10dce39a47a682331d6900ee0fb8a61006315e49498a26803f152c2a185d10d76007c22980510a12002c018401f8f661d2c2eb85c9003e129c347401f80761ecc23583e507c60de44a3846b000600a41f1801f1dce3a547258edf0d9608cc4d984b11345007e001802907ca0a8c00f8f051c9e1b2c30785e6854717b40018f2d1cae3a843668bc304660a8a00fc5ed000600a400f86130822390c75480410d9618ea208c5ed0da2179c31d8003006a00fc69f87e71bcd0de6001802907ca0f8c7528f011e7a396c7718f290d9e186402085f5083e18ea01dc7b30d76033c28d85430e9607dc53083e507ce0f8c142803b06f210442448f011dc63ca4052841f107110462eb85c90dda1a3a1bcc4a30f6500ee35d82850f66033c28d85430e9607dc53083e707c6198424480a5007612c4a4c8378807710441f383e30f66150c3308489014a1aec14280cf0a3607dc53083e5007620e6a4c89148f671ecc15b86bb0f66142441c885d08aa104242ec003042520e63d980290bae1d2c2e486950d7614241ea86f48a130ddc2a5836d0e9a07dc01483e50dde114c37883d90a5a2d440f8938d1df500961f18ee307ca3c040148f29083e14243798f4c802f005c01280c68f67175c3a585c90d2a0fa42218f4c8d77152c0148e308ccb1ecc3ad445986ee1162018c0310cc900a601486a794c207de2d681f680531aec01486a70d321efe41688f71aca1efc1d188be8f7f059c2c887be805300a435b8a7c8fc3136417f47c1865a131235dc6bb00511c262bc885c8d4f129c01446319fae18c47f245e78bce010431d46a598ba51fa31fc397239918c620f8ff087d318c453789bb0cd6291206ad3ff0fea145a014c0290b5a03520f0c3950789035606a86990052078436283e90b1e1d3444784c703190fa6530858f0e9a146c1f4894111e20a440ca863f12be0fb42db89390cce059c923894a8c7f1e24530851b0b6e19843b384d1241918de3c4855283c318fc06a86c50b1e254c0f08a6f0e9a00a426389d514c2254c2b0851b12fe18dc64c44c782ce131a31fc5ad005116de8d1859e892f35e444044598006094a06ac0290b5a125c01486a50b6e106c20884b701aa298428d83e507ce0fa42cf887f0dc6443c41c8167248d035620d85d10b920f941f1857323ce194435380d508b116de3528a61092e00a428d85b7096e18fc2cf857310fe479c0b387e08b6f1a9424b80290d3216da263c3e707c60fa426484c70f8116de2518a610a36167c43f88812382472c38486e30b6e15e43bb89531296257c1a88d8e8e1316e44c846a58ba2175c36380290d32065453083e507c61a940288709128f106c208803a8e132984352805107aa0f5c3a5863f0006115410946a58e96146c2eb85c90d4a18fc251868d0b6e24f438446a587ca3c3c1f1841b0d49) (ReplayFast.packedGroup 6 0x4db46d69459110d040e03880031cd217a426a8f5d1aa2231c44b81032472072470640bb80ba3c3c20f820f1de901fe7af805d1e1e07d40018e6906ee152c1b683730aa238ec28c84f500fe3a3419c8893062e107c77a82011c1e3ad41298f4d04662fa203fc1ef03e901760fa807f1e4a017405d8f3925d6135c71d8e0d040e05146b740bb80ba000c73485e9033238340e49239112e1fe445280bb1ebe124c7ab833109020a1c6d643318c22000c73485e90ea21d2c31e89fd0d9250247a64287800639a42f4846b08fe3d3411b801a84e7072431d41cb8c0a00ba0e4c0031cd200f43a7874b036202b416992d31eb9066602e807f09ae3c9202ec07f1e4a02ec7af81f51dea06640e48d6f00ba3ce40e58e3b0a024dfa0e5c1451c1a000c73485f509b23d74a1691fb1aa101760018e690c4e4bac24a82031c761eb46f08eb500ba3d3407982330fed07260cc81c903963ce2125c2011d69072e03a81f5000639a4249936d04023d5c6d6924d1d69066677a81f5000639a40e58f39085a35bc03a84931eae4db46d681990c6a3a341008eb50d9e098412584951bc1066603a807f1e4a07d49b68dad01763d7c0018e6900820f6c0cc90ad092a38ec6f0806326d23834080809508f6200c97d81ef1d19092e07884c68397000c7348ef50bea010403f8f2503ea0ddc31387ad04063d341298eb50a2e1ff442783f108d611b40648dac8393081c0fa407f80fe3bd405d8f5f03ea072479c81cb0856081c6b741cb802e02ec7af807f03923ce431387510e9e072c121ca290bbd072e28d85430aa217e427041c9800639a477a861108523004942407f8176072431a86271e72072c03f842f1ade083e024928a80ff02ec0e486350c4e01fc0e5cf5f1d1a146c2a5836d06e6154471d85130672090a0e4c51b01763d7c0018e690a9615440e58f390bd20724a67889523a6083c71d851325f62c04746420f8176072c0e4807f80fe35bc0018e691ebe3ce42f494cf112e48e401981b105a6054c4d08e0c80ff01fc9bb41c981763d7c0e58f390c2207d42178d6f0926383c24a8f571e9a37844fe81ef112a3a348e9826900ca07220e5c0170ea21d3c2fd8df7094e4d0205dc0bb271238ec0e58f391e4a07d4103814d1add072e9c48e3b03ea02ec792820f1ade07bc746861500d2072c2148ef50926383c24a8f571e9a378432a86cb04d24df20e5d3891c7607d41078d6f03de3a3403480031cd217a40e583090495083e9c48e3b0176053479241f59da607d46b785e71e72083c1398f0f27120a1a139c0031cd217a40198427066d083e7af85e71e720cc40fa8d6f1da6000c73486950d6e3c3c10781a30d4e00bc9088f250bfe084c13982ad085e3d347ab86cb19d1083e001820e8d6f17a4019842725c232b419f933e8d4f068c34a85e71e720cc40fa8d6f1da618d401790ad0c0a38ec77a8313085a32b234ac5e71e720cc476980031cd207d46b783731eba0c041708c7d18de109c2178313041e3c3c79286bb1c75179e76981f51ade179c0ab8f248bcf0cc42f381c11ebd179e00b8ed30de20cc40fa80030ea21d3c1b986b7060231f463789ef06220c4c7468e3b0c5242b42ef8f0f0bf60fba198c3310bce3c3c31a81f51ade3b4c0a581571c7642b479245e7802e0cc40d181f51da6000c734875106ee1d3c1b985e71e7218a42ef85f90bf617dc74b81ed1eba0fbc7a68eb504a60b841198bd48bcf000c73485e903ea35bc2138ed300660cde970815702a2225c7928e0d2472024c26c8f5c86630c2476980031cd207d46b7803306da1d341b98e8d06620cbc9c48f0f2666200c91c809302ae3d7479283370a0606c49ba85e91e710a1e0a58e3a83eb3b4c1bb854b06da0dcc2a885e71d6a07d4037807300ea01c46f082791d1a3c3c71d832f04be0c3c34a8f5f0a3213d461741f59da607d414386f10d4e07cc3a7836d0e9a0dcc198832f0c4a4e5a35bc0030e9e1d2c1b986b68de3000c734874f0e960b4c1708eff1eb91a9e14381f500061d3c3a583730d4e1ade3f08efe8d4f07047af8ed300060dcc18081f31d1a0c446374337800639a417082df0d6e3d72143cf3903ea0a1c19b8f0f0c26179c75a86a71da51aee31a90ac8d6f136470642878006179c1058f391ebe18440fa85e71d6a3b4c1438f0f0d4f000c73485e90d4e48e444b863d25c61b4477a8e0f1e991a9e0018e69250e4da4706428786ee0db41b98635215a0ccc90d921083eb07d474681f303ea3a3435b86a71e4a0db42f383d91d6a000c1bb8f3908523bd4249921b1c1e3d5c37a8f4d04a61b3414346b79e4a3b4c35b81a30d4e00bc2f0938903e63d7c0018e690bce3ad479c94cf112e48e49cf8dad00864a2a353c74f0a961d342a886a7257a143a353cf251e1e1a9c35d80ab1ebe1b8e2778ce48d773c9476986b7829e38ea353c01703461d443a78423083a3ce477a86290bf6177a0facf251da6179c0fa8e3b0d6e3c3c4449229100648e435346b786da0dcc0e1832f0496070c001854b0aa2144c977820a83eb070c0018ed30bce3ad41b6837303ea201c43186b727123d7c198861f0622082c00b87510e9e4bbc31384ed0e561be47ae85f91402177a35bced30bce3ad479281f51012216c40192391e1e4abc353c0031cd2108c20e8f391dea16ec7078dad035e3d3234ac0030e9e)))) (q (q (ReplayFast.packedGroup 6 0x11c31c814100ba000c1bb836d06e6026c38383010396006c5988493005e125430586e900aa10bc2148d4f1c960be46e381eb05c23a5490d81ab04c6309a02acb310926072c04d85e50006394c76d8f1b085a01043078d57012607ac91c8e9d112e06ac31e401b80ba0504023811f0396026c383800306e60c042f281a30036394c1398055005e180478b819903d63a7405d823317bd06660018e531aae124c0198f1b0126183c91f89fc80ab18e477c861307824d1c0cc9239112e18f44fe86d11e36015474e41999df218e41e080031ca606b40cc84348037026c383800306e60c042f2842f0846006c727827b1aa6383c78082e31e0a183c4fe8897247206b411981eb1d310b8e0018e4f00aa1b8474c80bb04661b445ee401b885e006c040849326ee358a00dc1a3005e1804040842f00364ddc6af401b8c1e10bc0e5809b0e0e000c1b983010bca1d2c3658655003634fc24a82e11a6627f444b8895247222a40d781ad283634bc1158d4709021bcc121401b8036072e75f844f066e10a403a93771d71026e0d1809b1d7e113c7668429005e181475c409b83960ce40d183ef084610a404d82e3068a126c01793811661126e30285ff1dc50d164138eea813710a421181a3068a00bc17c860501350d1600b87510e9e2cc47838f050c0a4a8a171c3ef0846000c30782e316623c1c72784df1bf227f491f928685c7072c19c801b80060ddc0f586350c1e01cc31c836d092a486c6808edd13fa225c44d88a3105e4da417185e30cc22ad4235801b26da01fa171c00306e60bfc18484ad03260eec171834487df072c19c81a30006394c78e85e907de2cc476d802f0926010424a85ff1e36373c78b860f0d96195424d88ab2472169421a449ba83610d60f58e9c87df005c0018e530bd2068c3a8874f0c0a137c95185df1bf64d1c78d860d250e1b2c6d341cb834610bc213842d1e3a3be40e58eda8673068c6ab8d67084610a46a981cb1a9d0cde75f842f1a950cc646c87b90989047e02e811f0de60cc2171c2e301b90cc60a08003008e18e4105411f808e18e40a08003023e082a171c74f0a861d2c2a8871d0c0a138a143c14f1c21047e08f805c84f709cc211824a84e73afc1708f1c84973c1c1708ebc8487090c1258bd70cce2f72125c66d0cd23212121cc8917c219ac64e411f8e961d3408f420f8c5208220fac34113d5037600180dd1c8e398c1718de681bb4a5417082e51be101fe001807f1c86361c11b8ea4808f037402e85b1008e01720f2c0031cca0b7c70540dd8282017400183731d86070442e820b00e607940fa82ff26da37fc0018e571d420ddc3a5874d1b320944118843517c22f8c59487fb02aa051c2b388bd1e2638ac2d780dd17b63cd42bc859b1102472c8eb85f3275507d642e8003041607a6039936883cb2174001820b00e6395c76182df26d237fa0e0c05d0e961d3409e4141828201720d5c6cf0da23c6c79e842926e506660018e5304664d1c598414187aa16c43a140d5800634fc1198d5e80ff000c06a807f1cb5035611982311b3902ee001837704a2214c22c40a98da217b4020823325ed0266054889680ff08d46be405d813207d402e8f0f00fe3ce405d80d5000639a41bb874d040e080c6b78eb50b7636b412880f504622b0a06ac20707dd026603f8f3900ba3c3c0fa854b0aa205040cc80990382035474683210c4206ac2884199828201fc79c805d1e1e07d42a585511ebe18740cc81f10a1e3a340d5c05d1e1e01b405d807f1e7207d40018e69040e080c6b783ef1d6a00cc2fd84d7093638346d68231035607268dc87f48357000c734874f0e9602b40d58f5d05a61c720ccc141017601fc79c805d1e1e07d40018e6906ee0dcc10382031ade0fbc75a84250bf63c9426a84d709363d7470683051b5a0944172823117b1050605d807f1e72017478781f5000639a427681f11d1a03547af84ef0e523c94999820710060fbc91c84d509ae3d740568e0c81ab1d3c3a686250e7502ee03f8f3903ea02ec0f88e8c8177005c0fa805d1e1e01fc79c87510e9e02ec7ab862304063ad412180031cd217ec2fb8ef501aa3d3205dc07f1e72017478781f5040650ac75a407f80ba3c3c0018e690bd201fc792842301763d7c081c4ef080902ee02e8f0f00fe3c9421181f50e9a026474681e90b8602ec39f83090642050437540bb80ba3c3c0818f5700fe3c9421180031cd217a444f8eb50c2607d42769225040202ec0198d6e82070174787807f1e4a1d3c2a5874d0aa2040c74692bd00ba3c3c03f8f250846152c2a88f5f0a1e1b8a081c423000639a42f4806d02063d7ca67930d2649040e21185d680ff017478780031cd217a431c81f50e9e1d3403f80991d1a040c6b78199083e3bd41008e0f1d6a3d3436881c911720c249998803247209ca0e4c0031cd23ad47a6823306ee094c746836d1eae09ec37a8261179906660818d6f03ea01fc04c8e8d000639a42f4805d1e1e07a43158f57113e092a081c1f500fe0264746805d1e1e184c0018e690066109c0f485c30c563d5c05d944b128902ee0018e690ea21d2c42a885b2472227443e81e504561b24365868f1e9901fe02e8f0f00fe35bc21380031cd217a42da92e080ff3d7c0fa807f020607bc05d4103840207d205dc05d1e1e3a3403880031cd23ad405d81031dea) (q (ReplayFast.packedGroup 6 0x37b403591ef1d260f643c987971ae202a4083847701ba030468d8b0516162a4c38386610eb90dce10e91e885e3087403583a906e60bc41ba837a86e708743e183a900d6198402c821d23de012c74980dd07b21b642d886c50a661e62035c3a907b216c43a5874d07520f643cc837300060bfc08b837300060bfc08a83a907b20ddc2bf818d00d609fc70280de8aff0dcc0018dc480d7000c3a8874f00d61b74105454b8032003c0624533836608748d991e928521a1c3af8d1b002d1446474817889c70e5c1468e5d01d113662ae927689af14742cd44c7808e1dfa24dc7330e5a00e2240c51d11a511f62bd80e8889f0e0ca1983c48887103c71041858732061221ac5870f1e0eb43bf440d8cc24852202c3810e4600ea1f7c4e5134213821e9d1c50b410f062c5877c86db0e641a2c37d0ace1bfa19cc7a523964a7c8f28758866f1e1c3b443138b0e15b43bf80470f010be636086bd0071017e019805f1d6e4e8a171c0930df21fd4460872a85bf0c4c18790e4850f425c188908c81ef03dc48f40478c56483432b804684f7195c316803884e7160c9df424b8e82347c39d4017802e2442113c017044d07ae00b8cc083d3005c63d41e5802e1dea0c0c0170301072e00b89ae8383005c35641ab802e48220ccc0172585038e00b80e28283005c72a40df802e037a09ec0171c2d047e00b8e488207005c6d740dd802e1e8a06bc017121d02ee00b88448157005c8cd40a9802e1aba04dc017295d026600b94a48103005c95a406b802e4a8a02ec01724f5015600b8532808f005c3d44039802e177a015c0170055006e00d811e805f157c2bc86648037070402386390282000c10980730382015401c805d0282011c00d851b00060ddc3a5874d06e600bc9b682510b5e4da417f8c6900d6037422180d7094e01fc5f98bfb17fa2fdc59685630e1101ae60f8bd505122b62017c7510e9a00bc37092c6805f01cc017806b02fa15fa035c00300d602047828e5f0bd24db49708da1112e48e49cf408180061b3c3218897010248e4727939f26da3642040c003112e225491c928f269e36e49cf936d1ae501ae0018e431d523a646e085e91b9a4b8202ac05d0e961d3409e805d0282011c00d802f0aaa152c02a8073088616ac37086e926da14b403f809109da06340168049094205f4040887d0fea1fe494788a500d63b5c7808f051b22231474c406b8c26107c206806b1c3d020600185550a96150c2a88e4b083e4f3a02ac1410136011a01cc05d0282006c017803908860ddc3a7854b06da1d342a885ab0dc209fc29681d3039e1cf40c6817d0a3100e62d783d70e8500be1b98b0109fe0db431a90ad066648443a5874d01760aac156879a803701540a0811f0346026401786050036000c1b98301007231f406e80530aa22c042a586930a2500e60a08055023e068c04c802f0c0a000c1b983010072006c63e9389034600bc302808101ba014c05480ab1c6a0b8470d40ab829e05340488d4a8153000c1438e468133047c01c80990aa21554001854b0a864f3c054801b01561c7c2878ce48157005c08f8039013215442aa80030a96150c9e780a9008e006c0d187510e9e399431985df0bc21012054c00309da13bc2788e650156384204cc0170282011c08f80550036068c00187510e9e152c3a683730aa217a404c860509be177c17f860d0c6619042878897247202a46408c790362075c01e8c650e52382a054c017008e17a40a0811f00361d3c3a881a300aa026430285df09be18cc01c80a902063af416f8df881530794767409980060dcc0a08301008e17a408f803900aa006c04c824b01ba184c9708053112a4a3c96c80a90d26386a054c2e102ae38d40e58d668133000c1b981410602006c63e403980aa006c08f80470282000c2aa854b0a8615447298ebf0bd2026477c92e1112e48e49438dfb09be3c741398093035a00cc01c8d57119607ac4298e9d04663c5a04cc0031ca6050402a801b023e068c1b9802f0c0a0c041398c7c80ab006c08f81a3008e050402e80551d7e3b6c04c802f0152225c0cc93891c4e052c6ab81eb1d3a4e642498f1a8333000c72985e9299e3c7a054c0031ca601042f4874b241648e45e18083036202a413940998006394c2f480991df102a62ff8f17046619ac33681ab1d39015600d811f008e050402a80a90bd2066475c8ed70c264b8444b889524724a3c94392d902ae37d470f8d4f008a072e03e809083571bcc67541998bd21d3c2a5874d0aa206641e98897299e4af478541998bd2026604c92e08153000c2aa854b0a86154472593cf0c26000c23e929d1a7e07a46f340558036047c0238141000601540548e4303321b3c2498e5e8333000c7258081034600bc3218897241606640168035012234fa0ccc0031c9617849a940a98006391c0f581571a7d015602e874b0e9a04f408f801b008e050402e87510e9a0154748809b017602a436486cf258e3b2a054ce911d7206643708ecb0c1e1ba40548ec683331d443a692c718863b2c131860f249a370c9628d8a81770ddc1b6921a813718e442e4055808e006c0a0811f034600bc02a809b1602017402084ed0bc21d2c3a69353109a482c43a88970a46190c2ca86c90f31026e00183771dd63a542ff849b0466094c5fc405580060dcc38382e1060231f200dc11f0346) (ReplayFast.packedGroup 6 0x14ce17f8a5c830718ec2f640ed803a008c0c180ec80af015c083427585fe1d2c29985d702c217b425381a5034e0dec1da82b904e917b60c985d785fe0c140c645338e9617642e582750a660f5c1e691ef0a8a4834376869083270bfc0c9453385fe0652294c3870a1514562948514895f068c8769151209a4284134896b0246271a17fc2ff142617b42d885ab0786175c2e985cb002a007429984af0ca2024455345ed8b6216ac2f682b7078517b617f8a128baf0f441e142ff895a0bfa2daceed1dc10bfe1dd818b0b6216ac0d281a105fe094431a42ff8bb2174c31d81a50e96059c0d3837b076a1b1c0c185b50b6216ac28983bb0ada080417f903520ba03bc7fd45b582ce16c42d58513077615b43a585d90ba606940d3863b06f60ed41d886c70d5a442c17f915085bf005401182850a260b7c30680c4892f02c424b45338bb2172ca3882b10d21144e0d281a1050a0f0c12882de878706940d0825100fd0c160b3874b0c150bfe1c883b5241a0ae417f868b07020f1441e87a51dc228ea17fc93f129e1a744b041978d3a3b5209dc1a703420bfa088c7a511021202072c0e50a4a03942e58015004e177409d8a73022217d44aa411192aa03940888305032e160c1dd84bd0a261a9c1c983990bae04dc504430586760e041e18665107a1c1c3d28632822303944aa8305072e0e641c9898714fe0444503436d8e0e17b2182c33b07020f0c2da892c832f29cc07289550b96005401385dd02760cec1c081a70342065c39b863b0c860c120cbc33b032e29e209dc71d0232473a095c9cd12ea034c48b40e592aa04ac539863b003a009c09d80e50b0e0db419d83410a6628021b6c381034e06842f8836d12d60e54182c665060a0f0a1b6c381034e06841cb94db0cca0c1641e87070f4a4a7c086830481cb009c00e813b07760db42f8833b0a6603922f8c567070226041cb88cd0dfe27a21b6c1a503421adc94f8683021a0294357870723ae236c3dd85f106da0f1c14282508be3009c00e813b03460cec6f285f114011ade35b833b0be91ade3f488db157219843d2883d034a06841b683c7050a094a1b6c36d072e25ec4b38295195e21b21b6c56707020f0c41e91cb06da23344bd91bf12cd1abe0d381a106091a9e31d818a8beb069c0d08301049a0bfa1b6c9a910da292a0cbc3990702069c0d085670cca384c202412b92aa0e042e981970bba1cec3538a79073223ac5398a4d0afa17d41b6803b0256199441d85eb23821ddc45b86550e4a1c846db45f583460cec2fa83348d4f255453c86ad007620ec8e086a68d5b0d0450046a7949a269450045878b0e521a34ac57b24f9199698d83c28c77059c31d465f9fde429c0a2908082230ec40d181a7026e0442321c397072625b231ac275124d18ce94f85ed821a473a29ec5610afd09d629e85ed0c6a18cc19d827486e702c40b64275821a26d4500837f04ea20f43d2837302da2552319c633034e068432187190609190e539853d067617b431a89b5140209d441e87a51b122552320c01b054118ee3a683b923dd18d603f8a128c6717b429e807f069d17b603f8a130a7a0d244da829313de0054013802301860dcc4aa81190226400229ecd4d1002005400e924885bf0b7c2f688f9052a248216fc90b14220a5c4cf40e58a7a27841a189f680ff01fc1a680e4850f18cc16f828721210b7e18b82df21c118ce88482df212d03960d0807f034e0bfc08683010e0e18cc53980e512a918ce03f81a1034e1c641804615938a0e9c1d489c707560074013813902460cfc1e590a08b7f1a641bc826304c2410203fc9b500fe0eb41d383a907560e444f78a79130228044eb874902ca0af440c87ed0eae249a03fc6330c2a26d449380150046030c03f86610b7e2552319c6150e9629ca2edc11b0bb518b6225845509cd187630e8237046a430230ed00b0466407230ac1a5034e0dec00a801d0046030c0024611834a069c6ca8ea706f518363458d948c170eac8f746018bb2172c0d281a10ec61a3412b405b802a06940d08023056a016c6ca45f58346007401381a702764a6c09f45ed85260a644d845e7941a520c4e445e3867a0f1a2edc1a3034e176a2efc01b248d175e1cb8399131916d641e87a51dc2129452045ab802a008c06185530ec516a676991ee8b4b261c1da89da8aff0e1c37f453d867e0d044f142a985521f1a299c5d3034617740d3832f066a0ecc39d44979336044c49d437392aa02c44da43718ce20dc43c0853d24190dc61b4920d0a82197a178c733078107ae0da820881bb02d40598b3680d72bec55b8abd0cce2b0200bc01706e20bc4a2a401780d60ea410e91ef23ba0dcc06e8016837b0d4424b40dd87520bc41b9824f060e08746f685ff01ba02ec09ec0eb281902ee13f80bb04f103761b982f107520f6406e813d049e3ba209ed33701bb0dcc1d4806b23ba47bc10e80dd002f094c0df804d002d03761b983a9043a01ac1788e93049e0c1c2ff81bd017e030433c81eb01ba04f475992ac837b0bc41b9824f060e17fc38386610a6602941d4806b106a087474983d90d1a173432b80dd037a013c6ba800b0afe041c0c485a90f1e52b42d2875d164a2d845c6812d16f916965df8ccd1a5204b468a457f8afe06242d4878f295a2a5c3ae89ce8aff2c2c3ae8a928a670dcc05283a9043a))) (q (ReplayFast.packedGroup 6 0x54055407f802a02a202ec0150135016e00a809880ab005402e4039802a0152015c0150071009e00a802a80470cac3b4401d829205548484015802a030c31a81a3034a069c0d0801d1b2a198402c82a900460f3c1ea818304161b943cc4023802a0074061805b1d6a01fc1e58c0e803b065400ac2ff003a030c31a85cb0346005401385dd03420a0c0118209018a1c7408c822f07963654300807f0256022a062c1a30342030c011820901ca0312011c0e5018e008c062c34d1425008e2e585dd0e3a030c14180c70c6a00540138023018a039408c856b14260f2c6ca807f0117121c0454283818618d40d281a104a1031e06185d30b96068c0d0820b08ae194202dc0c30c6a08ac02d401d818618d40d281a104a2030c0d18015034a00740d08023096a12cc04880c7041a1b9c129425b99fe1f3a0b0d27d238e46ba09dc36b0a9a1e0207bc563089d030e07b82ad018503de06182ff050a03dc2ca83cd125a29ac1c68161054a286412d8cfb0276261c2d2828314fe03ac2a24283834606942bc8399078a20ec07591c128ba0a0a09dc9b919f615ec8e484d90c7e033c520883b108247148e088690b42167c2a28a7f02762a942798a528a8b068c0d283b721f50f3607b83cd0a8a176c1e680c3055628422edc0c3054a0aac4cf8a1b0bb315e494945458c760f342a280f701860a94155899f12de16a62bd92928a8b030c50883d70d2d0f3645380f781ee030c15282ff071a0f3224bc4a900350f360728943133e28444858d8514310e3615580c286170e0c3194215a35e048c73540c381860ac410a8194845f03945094215842a030c17f84a50c01085615980c28257150c2a291ee81870bfc2ec85d30b96068c2ee8497042a179c1e883d7079a1904095892d11f223cc4808747071a05941d080c3055216a48f789331d1a0c2c13489090bb63b52061c74711f200540d080231cce3b4406188ed1b5217d411789048257179c1e683d705fe0054011812b0c8647bc0618ebb1b51190e4ca89db0bb2172c15b868f2512274a095c4970bba172c2ec85d3042a179c1eb83cd0c820bfc069898712ce520c095864323de1996251801a8c87259c00a8023018624dc0588da88c83377c6f091ee8bcf125ca0b82b905fe12b432044978cca1a1424b85e70572242c4cf89c9141e520c2598a0c8bcf059c00a802307ae0f340c491ef0186253448f86431359125e3328685092e179c49f468582ce0bfc00a8023125a28644dc83d7079a47bc061895b0c8702c46d645e7892e23b424b81670bce0aa44b0893b0af24a4c15b894e8bcf199415c8643133d125e2f386650d0a16540b380150046030c013819507a20f342fa91ef023236b424b8e0c8d0b059c00a802712160f441eb83cd0bea47bc08c890502263832332c6650d4e179c1dd82b905fe33ec14289db0f9e18cc4ef46658d4e179c1dd82b905fe33ec142866513721f3c31989be8ccb0bfc67d8285072a0f1441e91cb0d4e179c1dd82b90d0a1ab4a3087cf0cc91ab63e78a7e8d0b18cc25386848d4f0bfc07283bb0572190625386408bcf0f5c15c84a70bcd1a16520855d1c99179e1eb82ff14e61a1448585e7133d1a161eb82b90d0a249c6cd89b48d0b129c51d4665894e291a321d483094e2832320c5d90ba6172c2ee891f14c627447149483146916a61eb83cd0b5118ce2af8e4c8c2b046c9794611876a060a194c1b7236507d61c181f4812b15cc3b6406386520c8c1bd400d80c60254006429f8a7608cc14f44bf897e491a009c013001e04fa088c111098918361c0883b107a47143d285a1029205c2305d079028a3f1a123c003048d17461be85d08be3059c7a2436786ce4a9215fc33f057d0dc63c2837084e7149413945c98ad217222f7c04b0d25175e2b986848b5717e496a411f86d2047a299c0031a7d144e0018e42845f08dc117430b84d20c2a1fac74b1ded035e6b880d6844f0ec41fa41c18382089a0c0c3b30301131e2fb8782895f17dc8644377873a20520ccc3b30331047e1bb811e8787162c24d877e8723162c189c3ad04e90c1625e82a38a4e110a13ac789098e0a8a0eac397096104ee972864081db22ec2cd40cb8f0e0c4a02dc2750bb2174c0d181a5034e0a1406581d51b2a198402c82a900b604ec34081830d8e0f3c48080ed05bf0a142df905d04be43fa154c1a5034e1d341d6837a80b70aa44ed805b125a0a4453542a9850a06940d08251014a36543308617127e23b402d8291129d07560658a1313ae0a3449341838e960dea065c2a904ea0a14509825b034600540d281a104ee060c2f7893d0036094495d841b08d6121c24f81a303420b7c0658e3f03aa39ca16fce4f03aa3b5a154c2750776068418282a905bd0c161dd80e503290bfe09d892684eb0a1431a407f8c2201fa12bc28f108652020c9c5792935060e1d482a70c2104ee17f874b04ea04ec8f781610562184209dc18304ea17642e981a3003a009c0d0802303260c141e583cd079e0ea41d392cf0786183407686c7269a04ec09c82570b7e12bc85781472111095e1d4861512d5064e1c8818304ea06940d08193076a14cc2eb85ab04ae144c330868b0be2182c31985ed139a1cbc49f4633948e1cbc4b0460b946e1cbc4a745f19436272450885ed8af20fa22d5c5d703060bfc3cf85aa8baf09d434082b31b29) (q (ReplayFast.packedGroup 6 0xd6608180d6814f063468a80a706b2389435c8b0324962df46888d8504ce2ffa1acc0a71a2a063458183dd0756059c3cc8359043a0a9c6fe80eb12e224940df837b1bc23ad40f780f31add0d661ac8c0a87bb029c68a818d094e3d2c5be83c1981607e467b40a79a2a029c58192f107822df46888267192233dc1ef87c087834bc45be8b03078234441338cf707be167c44083dd239650c21efc4a31af50f7644087a523961a0c94f91d7014a04341edc7071afd0f066058d851a21092e6f6824a814f345458180a71a2e157c68883e318a9029e68b83c118aa08ac2af85790b3a22048e587a510fe47043648747074635943ba869f16fa058c9508683253e475c55c80a7021e17ac37c866f11421eac25d88328783157c2bc859d11021e945be949d2542129c5ff43bd87122c3a1b3c5790b3a22043d283bd07c60d9a1decc8f098a2dea1b3cb41098a308a1acc3590af22dfc6c28d1286c30ac4895435f81fe098c07c4359a52652745bd435791ba2202189cbb7024632ea178c7ef24f909361cc828f23763552084c3b5243101f6084807c837f0424153892506ce01f603e813e82b315c40ac41a3818e1c6c1628347037e0c020ccc78f0d2d05d64578aea81370e04799404786be176c1de8957013629d40d1851b008e14742908a55145e12f40ba8a4914b609341f94175808e176c04d8a7502ea24d2023c0471306059c4ab809b14ea1d1c1de856102c6066427981a3077a15dc29082f106ae28ca0d1c3bd12ae15841f083df013629d43a381632842011c2ed81a3131e174c0b3893502ea292417bc6650541068e04d8a7503460bdc0c641a3877a255c2b083e107be1d1c0b194210aee0f6c1ee819903460c4c519859f110a217c218835789462882189c19902ce0bc63a6849a83470ef44ab856107c20f7c3a38163284206643a6857702ce11c448e419992ae05d49f58313124505d64ab83bd0ac2102204dc957077a15840b183e107be026c2a68487034a15d4a10409b8bb629ec2b88047077a06940d185930a7d011e023809b0e8e29d204dc957077a15842bd816309e5011e1de857b0bb6255c2b0804708de166c1b0835910fe22043f591c50f4a05c4086809b1a7249f40a389f314160d5c38c87111439026e0ba84d50ae2068c2d0404789aa12f42b8851b09b215342c582d9296a1da4387804707820bc404d4047808e0664287454d8bb629ea26cc54d0bb628543c48a7a89ab135426c83bc89ab293c4ab83bd0ac211bc1b08124890f15c41ed8789090e3bcc26a8f228bb70ef42bc89570ac20f841ef882315e9174e1de85770af229522e5c6bd034116ae2b880550ec914d625e8aec890f1e243b4413b8a6a040a04dc74d0276026c2ac865924190dc63558370889b36ec25e8593090e141a1fdc3fb07fa060422680d7246236ea2d2c3950ee5168617b818e8a9b0bdc8ef45458b1a01740c3453f8a3a25e2279c3df07c220cc91744d98a3a293a25ac2c30a3112ce02794ac893f149c909449b854228f2243c49f0a3111c6150891888df0f841ef81650af650821afc2f703290d5e1f083df0b360d7c43f835906ae20ca226c44d248d0d7e1f083df01da0d7c1b09420889b130406144378f6a220c2cf41a58ae2069220bc58f00290fd62c781a4877b0bdc52f43918f2a154a1b5c41701210cae069880e85ef0cac17b8a14865710dc1c88487065612d42b2836b0ea612b424d436b8aca058c0c483e107be0dac49a892f124623d43a494710f22160433083f511f50dae2b2818907b60f841ef80b308e221ac43387e90a1611341b589890b022a021b5c18900720daa1c8c189086e255c0b18565062611bc23583db07c20f7c497839111ea51c43a485810cc20ef2237c56507b60f841ef80b308e221ac43387e90a1611340c489830b0229d401c8a7a86d751c4330846f0e9212cc1b584b5895a2542259c581095a25f2237c3db07be258c53885650f2211bc98589c0865700e4235832b2606126e536892312a210261ed83df0811121e3cb8a6687230bdc48c88ef07220c4c497432b865625742b28a4286db472c3d2929f06da475a227c71923d50bde17b8437894a28f21fac0b9086d0f362b2857e85ef255c17b892886270f6c1ef8312878b124c8b443c385321cba1dbc3b701950e6e1fb94ac86d7058c1b54391921a00e449a42f787b60f7c770856505ed0e3638c901086d70f841ef8565016610da1a7c29901ed0cae2b3856312910c5e3338ab88627199c1cd42ff8766032a17ec58d27a5017e18b805e85f30acc0db864b04250b961729161084245ea172c42d084e4562074c0b301d2034c1488f488553070490385288507158c78a427b9a72487417e427586fa044c968816c845f0cfc1a08c76844f15b43b641e98c4a0c842d592370a7e0d3c0f2c5710345072e152881e838b1b9c8fb41c18aba3c5200ac3ad0ae6005207bc66701ed06c612f8065038906ae1728f2b0361069e2f4863c802b005413a41a5802a0c4a0d1c0150721068600a83c28333005413d4181802a0be20a0c0150935011e00a8046819700540654105802a0412095c0150381046600a81e8820700540f240e5802a0602071c015044d037e00a81ca81af00540d540c7802a0662062c01501c5030e00a81408157005406f40a9802a040a04dc01507e9026600a80d68117) (ReplayFast.packedGroup 6 0x4a0c47380630dca0842038c55704221894355402199fa165432780710d720234047863b00421b6235cc6e300e1028e25e88790eba0242038c07111865032038ccfd0b2a1b742ca8cfd0dd6193c05186b90a4e0ac4038928b26da06d437482588d7312ac1e782b10d72024400c86d88d7312f40da8043031a096437286b88147193c67e859501451d76038807527a5028e0518527096d1bb6021800f036a46b412c8c4d0da1028e25e80a300860dac03880912426103c98c817f249e112c69a94ac81472ad421f808f0145193e67e85950c9e0ac43b180af05ed193e2ca875d0c9d1b862b887310e7217d4355876d064a088402a464f99fa1bac15885950dc2149c3cd864f0dd91e6e15887978a4e12f437692130c921934224931902fe119c8ff814100aa1e62370ccfd0dd60ac42ca87430f061bbc37085890422484425084690db11e0e158800f036a014474d82088e87165425b420f8562003c0da8743041e01423bec58b1baa084491d86aa802300440f592e88ecb0ac400781b50ec91dee1b7822106661dd6398802a8ee7163409880810a911d9602882090c92489a0f5c1eb0a8918f60d9863c8e7b484439e476381821d8a344c881059b1d943d2868883cf0cd4199862903ce0dbc16685f504a51d963d2868316d107ae03c81ea8ec702fc36c475f859a04aa2a4c07b0aa2143a051c3cf05621b640c6821f014616348f4855500f615223aec8c303191d3e0da86f126de09623a1d2270d551cf6355862704211cee26386570d1a1e2436346ab84221aac1044733842208242fe93d48e5b083495692268d5b07ec35682588e1b07ec95f4139a5d2152c09c4703836e0832347cc5708850bb634d868f04a504e617681388dff1d3c33284588de725c409880c3096d1bc60da820a89e70eaca0c813105a213ca376c2110b12103c25e93d303be484a375c3d519f91b8e00d915a8dbb06341e78c5a8db306341e785448da3416412c46bb836638f48f442d5831a05f416a46b98b1a061c09a86b70422082c0da80908d6f16340ef8edd0a1d03d61d185bf1ac903c678480f11ef203d47ff40f19e1203cc0788f648aa31544381837a86d7110c1b58e20845b192c1164675857a044c33a4181819a207439681808d5f199c54a46ad80864afa0f0c28d03c11aae2fe86508c23087430846a799aa02cc5b3468f809a4aea344cce316d614a463f40c3818618ea342c16926b518ee31d80bf004d19de0a39146845f19dc1178ca68cf30a641468c5e8cef08bc33b42b383660acc1294677868631ba337d1db155519963448679005518ee31d80268cb3087415282508c8704d402e80810145190637684b68c63167c3ed80fe85cb0b94318463f85c2435a31dc08108c90bf625e858d05fa146428d871f109518ce03a944289e702041bd4487a81a0d9c27983550aa62c0c3b584868bd70ac42f4c34d181d13ce1aa815906cf08f41aa879506ce343a24ec71f225d0d9e581823d06aa1e241b38b7d181652742bc8d1686cf08f41eb83d506ce005c1e783550f121e54581818d0b72343c10e874b06f612742a688d527421c1224ec487243e47aa243cb7d1a2e18ec31f8cf686cf08f41aa8795031a0d9c071823d06aa1e543c987891606121c11e83550f2a0d9c2dc83d507ae0f3c3a582c5254e087c24e84f286cf08f41aa87951a1e08f41aa87890f2617a42278b7d0ac20d9c68b45e986aa08f43c987890f2a2c0c2f484879a1e18cc24385eb0c7e070468b463f91021e942948c908bd32c0c1aa823d0bd20f541eb863f0c7a093c99b463f847a0d543ca854b031a0f3c0258115027e035a31ecf3b27e20c1a2f4c7930f121e5431e8d0f0c7e18cc24385eb0bd2345c62a82a90522323a2f4c73f07ae407c2f48c5507c6345a31fc8e30c66121c05985ea8c7b0f541eb84f28bd733d467c83e3189513ce0d991e904b21d7c71e44bb83a604621e3c3cb069a510211ec195095a0654252823c84f3029479b423d9a2233dc5818355032a335c13c823d07320f0c5be423d847a1a5c68b423d85321d2c3c38b7f07023b841e187e50f4a0d742798813107a08f40b383c7181a0d0c25d4279960617ac66b421581a6085203ec07d04f118ee0e08cf68c6b0dfc2ae80b50cd618ec575853708ea21ac3dd88170c6918ee1bf8881111620443dd8635847a0d748e6423d816a19ac11e46338ac215745b64601854a09e22fac6870cee00aa2f5cc5519ee16945be45e99a26463465c4283a542481c1414173870e05ca25fc6611d910fee3a68593248e130425f83b907f5179e33385ec8bbb1e34a4245db8abe167443994608ba71e94762422d856608b2243cb7b090e2dfa2d0d2ed254115d62bd87bd08f9121e5bc83e3168108561cb821486ab121c68a426f8faa1f5c13787a506aa142a26ac5eb0e1a22f426a454d8e9e497229fc74f097d13ce1cc8397177112ee25d88351921011e297824c801b011c0064007808e001a26cc0470f5d1356023886088f7011c23d44bb868232ea24dc1492311121e05384a5090d03f604480fc890f121c25680a6890f2df467b8b0304ce3442238c2b525fd0b0e00d82c288df406c1eb90328863199c14892730da60d541a891d081f32e7c3f880f888133d245cf43f387661e2c75143e18b5a3fba1efc5b10b5a457a1eec2931cf1029e0ca80a71a1d))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac1588c0f00f6103c251858916a206342dc8187026a12f4293850f03be480c0bf924f0aaa017c3b981b5011e083203dc4a30b120ac45a8874d075a1dfc3c086bd03420634326807b0302087c1b1854c81031d445d440778dc61d0a008c01109461b8c0084071a6da0962008c011281901be91e8ac704a5017e22481e909c1014630f805e802333f4158859507560044028834b026e01dc038806f05f101de028813719fa0d2c00883ab056216540eb807680a3004467e858d0dd605f4028807100de0c1404840718b2a33f400886eb00ed01461588051011e0b3a028c2b10eca01c2021c1b50f3201e43768208802333f42ca804311860f5402886d902ce004423483ce80a30ac4192805080230eac2c68187026a04c41ea88c302ce0ac43cc874d06f6004436c846902fe1b0439d87cb0d2650ec040862d012102063cb877c80230c94008404399fa0eac2c68187026a04c41ea88c3056216541108081015e1e2402140518eca083a021c1b5056204f40ef9211244e4b1c021862900a104f60da8209011e12da057c58d030e04c409a8081043e230c3cc86ed03d5010e64b850f08aa2ad2010c595031a010c7a580af19fa00840218dfd0b2a013673082a7043a09ac43b83a908ee24940e8862f03c61d84026802a815f010c09e8cfd008624940108697054e02bc6fe83a9043a072c1a681ef0aa21d0c20781fd088649ac1bd41fd8e8633f40218925004237f40f7834d043a072c15380af0752103c2c4926b0a4e15220dcc2df06f1010e021813989461b8a027cd0b1a524a845c640438b2a06340dc84ab19fa00842ca85eb096a2d44027817d0b1a02bc021947d092a123c991871f079e36ac09c8849073e0e8c61a4139955a03d665187c1171903c62908c44809f33f401085950bd60eac2c68187023606e425a83d9008651f4255804f0d5a07bc0fd86811b5603c42bc80f50b3a22045a382db18c103c609c8d0b01662e32027c1b9004212d467e84ab003616542f583ab0b1a061c09a813111860f64057804301e217bc027854509e6020423485c7078e12841ff850109cd013e25e80f1014a0eac2c6818702360f64a3e81b5009e1b9c32382530442046409cc33b0272167c4408883059a1f740af41399b560a8c2908688809f03c402781b5014a0eac2c68187041a447c76e86b70a3604e20dcc1b902fa165426141b999fa0eac021859502fe15042348545096e06e40228049295906e6021859502fe008425a8cfd096e0eac23485450a8203c469a84b2836f2e2c65087091a51010e24c804283430eb40d0404380861b7c67e84b500422d441b4854b00860c3405285950bd6303c2c480af0956124c36d936d0e5a091491e818d08b22d441d58549078e146c3e9813985ca101a021c595096a008467e8c0f096e010c31181fd0c9a0dac363804d84423962021c369091a124c2ca84b70a9633f401085eb096a2d442c480af0086093c124872d08aa01341e781b8809b1d341d685490319010e2ca84b706d2152c67e80210bd612d45a88c0f015e1164021872d009a06dc1b5931709e604e4182436b875a172a0c0c18100f21c0a021c0430e190da625a859506d61b6c12a825906d206d428c436b8b2a12d40108cfd181e0dac31181fd065e09441b4822103421b1a1b5ccfd096a00845a88595181e162425b854d031a0f2c0c3836b026a06d4396454d83f6023c12883690a330dac0c643a7874e1532077cfb501de4052268d0451f7203bc80c44c3860a12da178c57b05e112d61588cfc85db0a9c10e82ec880f0b3420341d1924a074431d40af80b202bc226c6611c8900862ca80210319110e2c48477124a1b0c5c293650a31076e0ed89248043008467e82a707aa005c2ca85b9088616241d4821d1e9603ac5b787990aa21d2c03d849f004225c40988b6f19fa0a9c1ea8017075208742ca85b908863d2c3cc818305a2171c09a810927aa1bcc0da832500a1110e0108cfd054e08742ca86d703190f3e3a5857125950daea0c81310a8a11a4321432f8bee4f12193c58b16bd0c960da917e811b2f042ba8c62804316540c68021011a33f41e786eb056216340be8325064e12ac095c06f012206d402182590cfa04aa193ccfd064a00840be858d011a01bc37582b109560b5604881b50086096437286f123860b52192c02102fa33f42ca808d00de0f3c37582b1064a075c17cc09105f2075e0da804304a209641b78e8f065e1e640eb86870ef50c960468cfd05621bac010858d02fa0b3c04783cf05f3035c261852706d50b3e0378091036a010c12c84c7059e467c16ad21126450b3e3a786f1082a47dc99140638b120be42dc801b00c604aa046c595031a165467e86eb00420234255802102fa33f42c686eb0b2a023417c83cf059e04ae16a87310e7204aa16ad323066610543af42cf804233f43758595011a1e0c00d817d0b1a0be41e782b101ae079c2ab86ef04210a8e2cf859d0a4215e467841e78b7212f416a9323096a105426882cf025502362dc82f70b7212f41e780770b1212dc293868f081e143c2218737064e44a40c1879880ef12f40be82a302fa16342dc83cf0562006c038808d064a079c03b432580361cdc3708798811b05f41e782b100a208440da81b703ae4aec3bd854d04aa0c942fa8077889a1e62038c73d00e24c8a031c07702fa) (ReplayFast.packedGroup 6 0x1bea0c9c20d0aba2c542bc859d11021e945fa8a96823303ac0bf40e7816a093c5c49033052e4d42046c011023215e40734081811a0044a06802b0aba064c15781670ae2020416f91b6861b2a1c69c8ab0811b00442ae81190af2037425582a311021e948e5808d048a51845c741198aba167444087a5011a176c5fa8b8a811b02347168b14811b046404642fda542306217cd40d16de00aa0c9ccdf03263572073c0e71a510bd61bf8c8306ba02e200fc34d003d0bbe5ca866d17790b96335829708ea03ec369845d019e1a640bf42df8f2612ea16dc1cf279a207a034c38105b601a4a6d87df029e0f4a16dd1b1070201a40aa94da85af2fd460a42d59a722fd45f042d19a722fd45ef42cf9a722fd45f142758b161772135c347002d094e2bc82d70ee1093e33590da849319b469342458d062fd460e40b997ea02e499a40e19a421f5a015c02b189e00ac070822d8ac22dca078c607039903860708589002200ac67e80f11a162bf4602822d034a3422116cd03042736145b940f187c6340a070ccfd005600449788afd1a1630145b98579293902be6108d39167d00ae01580af01e2084c05a8c610aba0382109c01100560232078c0af00222f3a057c02b015e03c410994831a460c545c5421381e2004460c8b3304ce3052106c011157d02be0578cfd041a4bc4631420d815e0044015855d0af2167444091cb03ef3184a308bce81df167c44087a501dd07ae559887b15d102be008802b0aba33f4978820d03ee02bc0f584ab155907ae2ae81c111021e9425581eb041f14845fc40af8b123fd458a840f097a0e8c057850e83ef33f4978802b03ed083667e92f10056146c0fbc59f11021e94008855d01e207dc716949329062e3a0fbc59f11021e942ae811903d7524c0f2d483171505d63d292a1166504665998283183103c6008808c81df2fd443d8a98811b2afc58981f9152d0176333866b173100ae02e802b01e2079455683a319fa02343c98571241a19c408c87690e1e1bf499e874b0aba16540ba8848805703bc67e808d0f2601740f28595002203242b8920d0056037458a8641041900ae2ca8cfd011a1e4c2b887690e1e483433d867100564cf407780110e9615748a981758e3e162420a9323031a059c1d58131026e4b2c168846905dd03be2cf888110ca33f404687930aba00440fe80c91b5215c41e7840d241902363a1805d8956103c046855d0af2167443f80ef002201740ba40efa38247142c4910f26862a942a7861480bb004467e852700b9023600881e50aba33f404681e501de004406e80c90a4e40ba077c01103ca157467e80ef011b146c58a808d00bb12f490983050ae21d2c0b383ab026204dc1e7808108d208a402e837b07ee07ac38082f509c103be2cf88810f4a00440f2855d19fa037458a80c901de2f4ca498b4a81df167c44287d9081e07dc07d8631019e034404283d701de405c22384532026356426841758aba15e42ce88810f4a083c1f18b9102ea2c62107cb9517ea2c8a106d0210512306a0fec1fd016602d459341fd89d62a2206ec0dd153602e456141f785120a4460b41eb8ae20e6a0f2c1e519f907a60a381f683cf0d0c13a40698ac21832003c069000d078e1c3867483bf059c1fd41c58bee07120ebc323170907460088486839710e49ee41a1843a072a00bc2a7002d061e2c48cf282ef0cf40bb4181872e1442003c61f000d0266156809882bb0e0c1c08b74827b15841c080ec8257040400640e7971a306c0fc8d0a81c3176ca30866d0a6e235a038c34117d5017e38b8766809b306c60281c111161eec8d78bea8043305c3338c1c8023165467e8011054e0ea401083d9009a004402f8cfd0022008403882a716a101c600885951cc2008467e85950bd616540c68cfd0022008415383a907b2249423b86c303c619648d986bf12e217bc08c830d19fa00442ca85b9075208747c9868d26be171c2a18c3080c72ba446e8a8c80430084008805f8b2a3d2c0c6402199fa00441538021069a005a010ccfd00221654010818c80ab01642268374804312f41d482a7043a059c0758e2512e204241ea86c30d7e1e641e780550ae211a43b683ef0a8a1a1c29381b5064a1944109401180be018c67e801100424c0c58a807101c23fd2038c021002233f437e806300be039c15a8b5100e1017e67e806300be16542f5405f802212ac67e801100c60ad45a88cfd0022018c981802122de0ad41d583d902ce1bf458a8ff5003615e402f859b05423edc440888310ca1f745678afd0256478c24a82fc82571a6419d858d097a061c2df811b026a48440f8922702ba493c25086f50b9e170c086845d0cc21c7484784e880ef472c03b40e7894e360a031c063281903869728aaa80e319bc57340638b2a33f400882b5075601c41ea8137060a230c09b858d0256018a038c6eb027a008467e80110f1a2c5402f916f1f6e212c38f84bd093e1a6467e8011056a16342ca80e124224c8c8f18135094211a437486d90f0606d403840e180360ad41d5858d045a06040be80e701c20b540f38783004d06062c681870dde1bc49458210827b004401084ab1fe902be38f884880bf0e7c02f4077a862174a02fc3a31589004602f8cfd056200445a891e3060a01da03dc01b054212da02fccfd056200442ca8c0f0796165467e801100ee)) (q (ReplayFast.packedGroup 6 0x4b3401880dd0a3a15dc978855d0b3622048e587a501de2a1c0408ac080ef0b5469c82431571010e03b811900862bba0a8cf270411010e018940d1c4a00c496680ed00624bc4a0685950bd60f5c03c8593075a0d340d98043257e082c263923b0d1a1cec2ea8dba8263163c0d2407780621d342ca8119058a01dc13585f1031d01de03b8cfc824b472c3d28f2e80ef00c408c80dd00ee1e2495880c680ef00c41a384710aba14742bb859b1102472c162874d024a04c46cb807704820c043838b13151e1abc3aa4077868e2a5c2ae851d0aee166c4408077162504c673e8a84824b15dc2ae812501f60d445688b0f1599046606e81190aba15dc28e859b11021e9456b84c516cd0466018940d0b2606942ae85770a3a166c44091cb0f4a04645458adf062e4bc456d4119898a2a5a07ac343082100c6453803081bb03b4581404f83661962018ccfd006203b458a804f01ba2e3408c8c1a81bb03742ca813101ea2dfc59b85770bb62e3c3c982b70bd103d607a933d048904c65c6855d059e03d63d288810902345a027c55d162a074428e85770b3222043d28595009e03d45c6911b056217ac1a6810d0c7903d628e80f4809f157458a81d10a3a15dc2cc88810f4a013a031c72910e1015e1358aa08063018c0f4855d0af214742cd887f2382269402b940d026205445b081310a3a00c4599855d170e0f8c3358297168e16dc15581cf01d6483a018c793006105462ae85790a3a166c43f91c1134a52745f5851d0aba15e42cd949d11021e9488d810d055205445ef41318aba15e428e859b10fe47044d28881152e1e943a5851d0af223945fa8ab115660d1c1628d97267a1c6499b83010cb648b2031c1e90aba15e428e859b10fe47044d2805701da018c09881b4836f039c59a41b580ae2e2c2bc85db1665060e0f28b32826315742bc851d0b3621fc8e089a5050652740988bec80c715742cd88810f4a07ac077830d150e0c7c560405780c650341d5816701da015c10e8085830601fe07581bf12e1015e0f480570af214742ae859710fe47044d2807f198e0f8c61a407f83d2015c031807f0aba02145c383e3168d02162bc851d0aba165c44087a522360aa4086815119360f8c614407f8af214742ae859710fe47044d2807f010a2a344728ad501170d3400b40858af21474135820c80ff2c341f18ace80c707a42bc851d0aba165c43f91c1134a220402b940d00fe02141538063036a022c5b141b5854e15e42ae859710fe47044d28881198e199c0da40858aba02140db828319920f8c61b41b7998e0f8c59c408595ca0f8c562407f80ae021403f41b5a39615e42ae875b06a21ddc34c8108810b0a9c2ca879916a101fe0f4805700fe15e428e855d0b2e02145a383e31a46179c5c3408591021e9443f91c10af2142c14183510eee348c34e8c6080ff15e428e855d0b2e220403f82a704d6021454a8a99077a2a2a03fc5790a3a15742cb888100fe2c4c18f820e80ff2a541f18a8880af1bf40f480570af214742ae859710fe470403f887f238226945b0808b90fe47044d28283199901fe4d28ae680af50340b38057043a0e9c0da867d011601fc0ee8276836b0bb40d0408591ca237456f405783d21574a0681b700620ad42bc851d0b2e220412783ab07aa15e428e8597110a1f6444091cb10fe47042ca8b8b168e0e8c8a987770e3e06d4052835f010a022402b888109560b320dac1b50cc21d6c3aa83890e0e1aec5aa41b584aa09641b7821f036a040c19941b7856a15e428e855d0b2e220412787a522360a0c08681b704eb0d1c1629454849f083c1a38b1300ee2a5a107c51d0af2083654b88e515b907a60768b0303a215e45be949d18150706931887e83271c64a1c417f874a0492098c55d0262120444087a517ea0b446ae831f183104c61e08d1481f70e8409240ed805633f2034c3810ac215ec1cb80690b3603b40f487ea811f34e4639404d8ac2476a015c02b0262503407d8595011e01320afcb93071605c408681518e321c420a0cb1f1a722e8a026c04d1a1504d65b98d39190d04c60158275009a342c07dc5790022013457e8c05293a2dca038c66b052a0bd2026d40d00561654026808f00e200aa047c97124ce1b14075817f026204d42868503096e119c234802702820fe4047864d08b5020618b92a1157901c613a8cfc809b0204038804d01f62c5414986351a4903ee0088c1a809b01c4040855d0af20e642ce888b0f760be4026837f07ba473414d834115c9013617c808100e20044106804d05323052038c0810aba01c417c80fb06fe333c1a093b7108221a425582a281f7004460d807185f2157404080fb07ba070444587bb11061f7443f882b07320044015940d009a0a140388353077e25c425591b70236083c0e1815f06322f92038c071053503ee04080110aba0be458a85790b3a222c3dd8abf06fe0a6c046c34115cd02060408193011a03ec5c68119816a1574a4e8bf50a6e1f9443384750cd6349207dc0b50aba16542bc81c1293a220444288650fb21edc1728b86811b064c04680810b2a06540088c1b00220324015940d0aba16540e088810f4a219460a8b330166142c07d847506a211746b28699023103ee33081c1110a1f6444087a50aba1654059850b22360d446b286990d9a03ec07f80cf02a205fc2a0920d07ae) (q (ReplayFast.packedGroup 6 0xc464441758a7e1d020b7c167043504be09782c682cb087c232415f83be4b5a0aec7190ed619fc3cf4141894e016a09ecc1929422e2a09acb37134a2caa096c077014d0496174805a8233014c1ff401380261a4a05cc38b017100ee1d291c523822e7c9a180cf02365244781803a82070ff408141018fe64b7a05bc83b0a72330a01dc3af05b500360b2838107321d2401d883d06ca16041c08565073200ec81e8181080a20ec05b8101238a00340bd40e7833a067c41840e58ad2139202ac38f0671008e0cd94710bfe1e542b6874b07520a9c10e8055004617d406f81d304ed02be1f4852f116902a62458504811f1a1c194406981a61a64218405f84de203a02dccfd002f016c057801680b700c4684803116e6005c2ca80ed014e36ac03b88812396475c3838ab90cc21e9494f810d0d0602946bf83c8809b0294086866107b5005e00b803101da016c0478003009a164c073405b845e33dc28e8577196633541c9813d16e5013600b80ed006233dc2bb851d1766013402d927919650136633804d169d016e0898b72805317cc0d54017800600c407680e500d2005c5b98cf7090222043d28029236204341848349032500a666a874d1b2e1e240148347103a197439a80a900b6017c3018e3c802f039400180690b2600c407680e702322db45a78b650a3a0d0c092801716e104963c28371019a207405486b10cf616aa08cc561023233da073c1a5000501a6072859500d2063c057d2cd000501a60728003006203b40348b6d163e2d3c2e88b65015e156c1fa40af969e17445b2878901f61a5c59f4069806203b42b080af00d201dc43f8881238a1e9469c80e680d3334c0348bae815f15840728003006203b43c48cf700ee22043d2814101f61a5c05740e581ca33f2073cc731e220502072cdab00060ecc3a6803101da0d5403b8881239650340b3808f058a365c07280e716ea0734597808104ea3abc10f81170e36040c054826c81cf1b2416283470f4a2a3c0c182c502ce0ecc0d9808104ea3abc086816f014a1c6c36880a907ae2072072c2c5068e36ac07292f116e103963d28a8f1a0a11c40c1408f9b5603b4018811906a9000e001815c80c714742bc839f0e52018c298884a8007000c073401788222a42001c017000604d401880ed0b2a1e7c3b5822d00ee0614903808e802f03b4018801719ee14742bc80e50a6215840318b5a81cb00c403b887f23822694659401781ce005c0018135006208b401883ab02ce1d2c08c8347058a365c99b87190cb60c04123922c802f00c4076801719ee00c428e857901ca14c40968063174d03960bf807703822e9a00bc003026a00c40738017045a03940bf807710fe22048e087a507ca05045ce826b02bd005e5d88b710ac205fa001cdab01da00c409a817506aa01dc43f91c1134a22048e5851d002e34240018ca5036a32c2001d1cb0f4a059c68183e5039a06d45b2808f18722fbc16288350006049200bc0ed006204d41aa807710fe47044d2888123961e9400b8b5b196a32c4341886d15720f940528be70cc21a6c6164017806204d4076835500ee22043d2887f2382005c5ba8d051a72060c1f28c8904d6314200bc03100ee22048e5887f238206dc1f281cd00ee220408c8347058a301400b8a8f167d06de3d28b711a720c7c64241b587320c2c57186cd1f6d05d66d5803102ea039a096c12d1965018e4d2812700c5061667b807711161eec0c28c8682eb05fc5d9415d8062342a09ac031045a00c45b980ed006205d40ae838119ee147403b888111161e943dd91b11a723ccc0868135191632dc38c8349287104d644087a5236204341c0888b0f763ccc1f3833b026a064e0c98cb282bb2dcc67b8d0b02ba01dc44587bb1e6622043d28d39239614741cc831d1f6e1c8439281b707ce0cec6848cb3036a1d641628e9f180906de4f28c89005e1d6432a84d4836b0e642bc9275122600bc44087a5099505d6018822d02e9060e603949315fd05d601880e7023205d499e8cd482eb046466a8b7300ee220443f91c11a162694684831f1965023e0478b64823301dc44087a50269039e076803119ed03965bb817f163d03761588b5080ef15dc26b4043851e2c32018c8a719fa00c4a068593034a15740188043281a164c06e80e50a3a15dc2cc888125e203b403b80e701d61a5c4b8926707aa0f5c36b828106de497c46740e7808600c4978940d0b26037407285770aba14742cc8881239603242e28119293a51840734119a3961e940fb82fd030503be14b8bf08143092c0508229191a141a03bc5c50192472c3d2855d00ee06dc2ed817481cb03b40d2835481bb33f4018940d0ef200c4a068e250aba010c0e8851d0aee166444087a501ba2d1c9508c6081bb00c49788043281a03b406e80ef01ca2e1c5c582910aba074428e85770b3222143db8881239621fc4158667161e1d54369835106a61c1c34c8dbb0e3e17546eb868d16c2049c18d833b05621d12072c74d1b2e0204110871b0e260392077d2f10aba074428e85770b3222048e58b8717161c2c5aa40dd80624bc42ae804303a214742bb8599110a1f6444087a5281a03b4059911b2542043406e827500f2348c40780cf0a0e0ac41a681b302a103762ae81d10a3a15dc2cc88810f4a14a49508ca0810306cc1a393e280872bbc08c80430062) (ReplayFast.packedGroup 6 0x540b382f70202044428e80fb168a03d459d410198762d041cc853c81f700540888a88812f005c00184a701f6005c0018077281a059c2b782f7012e14741b38355241a0574a0a40978b3e503403b801510fe22048e087a5098a025a07dc0170006129c03b940d002a2a5c26287df23820f945864077a81a005c001801502ce0bdc68b801702222e32015c11105ee2c0a00bccfd281a00ac9258016805700ac20b805a8057005c015816701f600ac00a8101023e0e242af801725e2044403b8881110a472c3ec875b0cc22e1c5a382910ade11840ef84a3091209e45b4411f802e00ac0b3811f01f502662518098823f00ac00a811117150406015874d002a059c00b810105420d52080c111152d03ee17b8354805700ac080801106aa03ec00883550a3a2c4c2cf887f238a2efc23e8c608203040408f8181030a36142d48b24830b2e5c1f68bce83032afc54b83310399047e5898bbf023e15d46304101a5e2348c07d8355161a040434c8509064e1c7c5dd82f1198d040660a8c5f02022eea07dc55f022203ea080c289020105d63148334820311f406983a1020105ce8da817282df2d2c15f8b3881f72c9407d8b4682cb2c940858b8c82bf0a642da415182ce184201ec0bf02c900a601e8028827f2f042bc8aab293a2c9209ecadf25262b6a01dc2ad007504ee3348d0c8273494c410412d886e13e2092c72916c104568e587a5024a0454a50886d15c904965b181cd198d00860108c08823f157c2b08b8a822b2ba4a4e8bec81331484677401f8b2a007c0c6407d843a0acc3398098803f016c25382d30056165403e801f032903b638d871301bd01f602d82d30056165403e924b0f3d01f6169802b12e205f4169802b12e20d34169802b055603b427683b50b2a04b403e924b027a0ed40b387990e7e1d2c38c837b06064adc08a829d023e04fc09281d30e663802096c2ab069a0b1489781cf103e09f411193f5027504960e98649042101f61b7807c81db04b40768124825b060c092c35506ce1daa087c9031f2902f609c80ec814f16e417b402ba81a00560158015185101e65a58b45164e17645a44015805601e400a8003002a060c05e80a703a202f42cf888118c62d1c0318c35058a0d1c547844f18c1029e0538ace817b147462a40a78b3e22043d280a1968e52845e74015802e164c2ca80150306029c050855f00ee22043d291cb024a2d1a050c593002a318203cc02b114e30f2026c72918dd00ae026802b017a016c05086371942074402d863700f222048e587a5024a2d5203cc0770902157c5ab404d817a164c01588a702ce16540268ab122de2b5c02d801515be4bc456d81cd11b221a417b812c809b016c01580bd0b26059c2ca8cfd002a043c17b80a70aee14740268078821f02f49788cfc818f031c5ab404d8aee157c03b88810f4a472c0268707018e4a7c3418ab9021a029408740c796524a4c5a940bd805602046518c9b07c615845aa40a18056229c63b4081894e000a03ccb57293e2f82026d08723ae2ca2015c02b009a33f403c859300b600540e8916f00ee22048e587a50b261d340b3924703be2a5c0508b1280f333f4015804d0b261d340b3805b017a02040a8805b03a2004403c8593002a14742bb825b0e9a059c240887f10de491c25c8ccd1a46049c14884f90e3e0d340d982b1018d054602d8593002a2e2a05ec55f009a00ac02d81d10a3a15dc2cd88810f4a472c092802b009a33f402d85930e9a059c05e808184ea02042679246817b07442bb855f0a3a166c12d805b0022164c3a6816700f202f41ea83d7248e12e45c3829110fe21bc5b0812709f21c7c0d980c782a20a1a05ec59302ce033440e86c102e900ae0268cfd005602f43c4805b162645bc12d859502de029c03b88810f4a472c06381258d064a7c8eb8ab9014a0434383810f8cc2057a063ca87039a2a5205eccfd005601343c48595017a029c28e81250a3a016c12d85930e9a059c2af807711021e948e5924703be043c050c6831572029425f402b809a33f43a68167019a207435e80a1068e00aa050c04d019a1af440e8cfd0e9a059c063802b81420a8401540c7858a031c09ec1bb1b890496196813c821f2ccc0788b86814318ac1dc8167014102f63a68124809b01345c680bd021e2a5c02d8ee5266e19842f68b8682bb19842f6410f817a16540ae805a817b050405e40d18e522b9a05ecb8d02ce016c2ca80bd05ee029a05ec51d0e2a025e1f28b86809b000c45384a70306063c0c181850ac2013438c93370ed619841b388d311021e9440880970716085ca50817115e22c44086828b047606a41ea8306812f1c648f58c1a809b15840c1818506aa234c44087a52396060402688850fb215dc2c8846b02c6059c6948747071e1a0c94f87590eb6029401b810d021e1c1c33086630946006c92384b92842025c3d5845f0f9202f46bf8291137a2ff426c80d101f9013660b8d27071e1a0c94f8759009a1d6a0c0c181294207345884185830a1dac28e8366831f063c1d1856103261c643b591eb06ce14747db869d1829064e1d185790e9215840b18355030a3edc8a9859b0d3e1a8434e87211102472c691838f005e1d641b284d4831f0e8c2bc8561031e3edca4f869d1619063e251949d0f39061628e83548307059c17b41818aee2c5c28e949e8063)))) (q (q (ReplayFast.packedGroup 6 0x307c0178bd481a32bdc01dc03b01a2338201dcce1072e00ec67483c316d100ee01e803b07e633c201dcce1007a16040718cef0f222fe41bf81d509c620ec01d8c4481c7366c2e08bf9132e3112068c03d195a038c62280d105320a4c6748bf90b0e1e4467881f519dd034601e839701a233c42c383b719d20d3c67740e3995a0a3410a40e18ada1d2c29284bd0e324cdc1509030817708740d982a5011e02ec8d940d9934a2c0a06bc7191a3903462c08160818f0b9c0f140c58b8e1912061cd25154a2eea060c56b08c213f205fc61b2749007600e9063029e41ba05ec569259502de84c9127029241d205acc0504263422000c61f000102ae85386772101029e83f8149214102360468aee814302cc928409987021c8c0f04037871e026401b400d84ae003201bc5810e9200da04cc58118d5025e3028226810b15b419b4081892a141c9c484931b7500de0b18667006d01e609185e3016e05da016c2ab003e009e155802703122e82013c2ab0102009c04b82b1050a12945a4807915a231445fa87e509521f6479b8c46804f025c15582850072009c56984a50952312401c8c53016a2d2c0708f36804f12941589471033617fc15b869108ce025c1558285004e0f4406484a90b5a02140168b3d187e2fd43ef87e5238a1f649a180ff02960534811402d874a022407f87d50fae47143d29343116200b45fa8535168100b659f8c4b071605b40a48d93079d009ea38819b0bfe1a44233865b0cae19842b6874b159223fc2c083a50b0a032454480b917ea08643ef91c5268605ec458811d0242033c58180d928f2522c34287d1004e00b423d409785620aac5e7408185620aac1428081094a2abc5938bc703fa4a843f284a90fb23cdc5e2408583fa02c459f408187ae020415882b70556129433487530b8a032481981fd1592361459f408185560adc62f407995a22d240588bd080d701ac087815702aa3dea035cf91213a054c8324021804201ac335813a80d70924683405d80ba2e4c3348bb480c70bbc5d8405980d651c404080630cd60212002c1690556031402c866102ce003c00282c11c8901de03c834300ee005600a8054806f0e3c18b82710c2e234401b91c501ce05e4095817a80030c4437c82e30e560004464880b2565000e0018c24810b000c583408180062be203fc0030a4501e60018cd880ef000c64a406380062aea02dc003182101560018b08809b000c68c403d8006339a018c38b06e500be0d084990e090096075818a802f005c0778cda803f000c62c401785320a4c60a40158006041a008c0d11629000e00f8017010200940188579000600540178011293a2f72008c02f0006004400a80251b0a2f7a017c003002200bc67e4015800600c42bc8cfd00221d4c012802f027a2ac2001c0310af233f4008855f0ea6009400a80170b2a031c0e8800310ae14740318b1b169a059c01e403199fa0044012801715c22d6464f8d8517c600be0e8851d012d004601280150b2a01542b08cfd00ee15e40268adf006252745f081d10022215c031802f1749013603b857900aa009403c804d293a2f7a026ccfd00ee15e402a8561004a00542ca81d1054e016c050868b0a3a01348f6859b109602940de4079804a2b7203bc02500ed01560128b54807b021413b8699093a094a017c0eb02ce01fc4928151010a31c2012c03d004a146c03c8561005e15e402d851d06aa15bc25e809900aa2bd203cc05b0a42128c5b4403d804a01e401e802f0a3a15e40e880bd018100f628e81d100b62df459983850a422da45b082bd067e035c412803c80f31d2c012851b00f215e405381d1017e016c2b980c10bae02aa060cb03293a425205fc0a70e96009428d857100b6175c5be80ab897a50340b381370b1a156498284630e721dd2053c51d004901e6012802f802e2ab4251805a804b02fc2bc88e5017e009403c802f0af22e2c2af859b03a221fc06b8b60805f009403c80bf1716157c1c485790b36220443f91c1005e33f400b89a5000605fc58e80a7026a129c08a40a782ce13b433080150752087449e807f06f501e63e08078812f00540e882a706ae234a03cc0970abe33f405585790b360e24017866110fe471403c8b3301e205045c34079802e000c00a81d1127a01e40b24097804a2e2a042c21d074e0774332893d012d009605f8579018233f447280850186029c01280d7802e000c8e2869516662df40c1813e814f005c0018595014e2d72061c579002e1654092818d0186000a042c01507521654008821d0b7202140c640c199fa016c060940c8187059c3a5801512e2164408d9247097204b2060c5d7002a059c4b880eb0b2214fc06f9231225d02fe3e080ab802e2e32050c74b0d16025e0c6807982ce0ebc10e869b06f6030405f82cb0156076c0134077802e328a01ece8505d6296a015c2ab069627e200ac141281a025c0b3801700ee15e4001802b05ee00540e88b41293a2f2200ad40d0b2201dc2bc8017000603d401583ab012e00540b381110a3a05bc2cf88850fb2028403c8b49071210ec33084a300362cf492384c1007a0a1435980d70266030a01ecf3701fa02940678ec9283200f408140a18a3a00ac04b940d002a04442cf88810f4a005c0b7800301c60282015d40d002e000c04b801502ce00ac54440f5802e000c03b8097281a) (q (ReplayFast.packedGroup 6 0x8fc096813589323faa099c06d1bd1047e366829e812b025425b4007800616b42fe8203040e1934003811f000502060408190825b3dc47d68f9f251a3f62021c01f15de010c567407f80fe3f740808fe88243434c0838fa4823f16c489340fba4fe331a042c719010903d63b58bde81b7336c5f8866b19a903167fb9181020e459a03fc027020e45c203ed119224a041c7e040619fe204647eb405b9fde3fc40878fe4807b0a5c1488bce803f19e461e829119b5001e01e805b092a0184580849304fa001c7b68fbd1f5209a400f85690017045c0444007804e01f424986271c3a2c0424a86ef001619449a091150bc2410c889911121c6424c32a826901ea001c3b780c5222d01f60138493092a2c0413e92ef001e01fc25684a7003e0b74821911304d2438a030c03d092a122c249807d0926009c0f8806100fe12b409a4061892a09f431386ef00164d042e4904322260184871407fa682446203ecfbd1eda351c6a280bd03e209f47d4806184d2007a02dc1d9007b00f408881011f6616ec7b0805b0dce11fc0e28fbf09de12dc1398cf716fa02cc581405b807a04440808fb30b76004c7dd8259022204047d985bb1ec208dc2fd94c71f7a186402d91f70ca23efc31484ef1f5206bc03681c8807b3ed4013910d0bf616ec01e81c523ee096403e805b895a016a01ec027221a17ec009912300fe1b9c17d805320e2449432885cd00c200f4890407f804e44342dd825900fa44942d8805a80c311fc9c74013823e3e6c009908b026e053485d4013823e3e6c09b90bb02a6055c83590b500c2047c7cd8121217203ec85b80db217a04dc85d84ed09de430c312923721822eac42688bd02821d0437b938305a6004a030c1212172036c85e81f12162188408f8f9b00c204dc85d80fb216e01fc0134121826e42ec08f8f9b01f642dc01380db087a42f207dc0db217a047c7cd8137217639042fd8121022242e424880fb0259048606d84492179036e08f8f9b026e42ec09090b70266036c94241338c72047c09b8f9b2176038422d860f0265048608f8f9b026e42ec09084df025b054c8354121a182179409090b9023e3e6c09b90bb08660382090c11f1f3604dc85d80e100c2184c09e91f480ff048442c887500fd047e09681372176115c21f90b902ba42d40aa906b023e13bc278814721864b6c845411f826e42ec0968457217a112c85b843f2172184c942812d08ae42f421f90b90c26047c44a4147826e42ec27684f1028d05760968457217a112c85b843f217207bc98890b0828f0a748454141826e42ec27784f10282430a096c137217604b485c810f217a040485b8451094e04dc85d812d2172043c85e8147040e42d20a3c137217604b485c810f217a040485b85fb23ee430c0f990b106224ccc09b90bb025a42e408790bd020242dc2fd91f7218613bc0f990b101df1884077412d891639040968513026e42ec25280d1216e046485e80bd0889034602480d0825b01d42898e4102ba10641508147217a04b425b414780ea04dc0a390ba82bb01d409b90bb0c4e42f40a3c11926ee42da068c3ff0b8603420a0c321211504fe1ea87a0827b4b2444a411fa51e047a09dc525000504de2d68002826b018c02a4133892642fa096c6ef218904ae1a48e3c824b340c62f8d2517762e1c2d08d2280ff106c03f41218836102a08fc41b2521009e2158026823b10b401341198852009a08bc51f004d0456213802682231094013410f8846009a083c421004d040e20f80268203107401340fd8806009a070c42f004d0056070801480b3198402c40e78ae2039a05fc065017d020621e8080810b021400a40fb80a60ffc26685de81eb019405f8805115a09a430d86550d5103a62fd811881130d9c906835480c70224013405d80ba018a071d09f228a05347e4406b81d2038c03540f186862b72077c06d11bd025e024809681d301ac3058149029a3e0a073c70f1b45035e08b80d681c7051c0a7814b1f0d025e994809707fd034603a848b017a1062066c4c724a902e62a384c11ce900460088b0280fb182403e9009046640a203ec231046a434201ec6f9005100ee14885b280730b84119910a80572b2c1ae80b8804f2bdc01c8cf1004e33441cc803d16d200ec67483c3005500ee0138cd1007a00ec077816716d200e4678802719a20e6467080e30b4a1cbc6228293076a01f45fc403b975a129401d402b894a3382013c02719d212b401e402795ee00e4678803d019a33bc3ca8189175a2da4013855317f20e2c05880d10fbe47143ab802b188903460b6811301e100ae01e8189175a00e46788b9f26861c9c067811b005632b2013c03d16d200e46788af7019a33bc0c48bad0b0251c40cd85ff0d9233842b280e9188a0ea40118bf90d22223432b865b019e009c13f40cd807a03340c48bac819b00e46788af722c631140668a6516d1033657b8bf91b0a2da201cc03d00724fcc01e80cd0f161e1c6748cef15ee03bc670826716d103360778039077200f406680cb19dd03366708af70072033434c838301a220a467440d18f9e00e65b480ef175a00f40688cd10f1e00e49788ce8807303bc6708bad007a2bdc06880b319a200e467792a10fca1f6419580e681e31dac63e40ef894a00f2073c6971889038e1c0850b0f4a20f41cc84b103c2159404d8cad0afe) (ReplayFast.packedGroup 6 0x17dc2fc85c30c9a17ec2fe8007006a00040a080130066192c0b2812900ee17dc2fc85c30c9a17ec2fe8007006a00040f9804d0096019428b84410fea474c0d892b30612461c2e48dd6809b025409a404ba1aa04040b740138066192c0b2812900ee12942e1864d0bf217dc2fd85fd000e00d4000801300da340c236804b0fea474c454804d093203cc0f99437201e04f481a40f38c9a059401a85c30c9617e42fb85fb0bfa001c0948001028201da025c04b0a2e041c81f900d286e3e9a036c64d02ca00d42e1864b0bf217dc2fd85fd000e04a40008077094a00cc00986cd00da200c91c8517207e126486f40138bfa17ec009904700fa50dc1978161204101b6019864b02ca04a403b84a50b8619342fc85f70bf617f4003803500021b3402684990242437ca1b832f02c240d2026c1650bfa1934829903f020e145c7bc87f503e64a3c820806d256604cc83040338c96059409480770b8619342fc85f70bf617f40038035000217848b59119219a0b8411981ad00661fd436691d322d2013424c904e809b456488c940b0b920d5407e8c0321de07cc0a04033825205942fd85f922d617f486682e12232001c3258c9b095e005c5864001892a124c00081f3160201347eb9119219a413c8b480f30066098c08f404d8916124c00d804d027e1b347fd8f55004e46440a5c4fb00ed04fe7e08027224e1ffc0a59098809b17240264001841209f40dc844509da04fc00090b321ce440487f82e104661b345e68745193500060bb80010c3602fc0ab81c727120c448304001a26246a486f905d000206c48d5830f271242ba0bbc803100a48e445681690a2e04f486f416980264804899413fa1de44648279169027a22cc05f40358252059400385fd0bf617e4326820503da00d47eb916b21de433401980930fea474c947934522da04cc8ac849509264e240ab91688267170c2e39333265604ca01ac0030bf600d40a04121a306041c7fd4035800617e42fe85fb092a124c0908035004e04fc2d69190827f12542fc80030bfa17ec0bb8169027d05de2d6905482d302fc0b4816f8b5a435a0b4c8032472024c2d6919282433de40908fb082af186c05f942f207504a6326864b0036059400385fd0bf617dc89e914f02ae442c10280031f96009c09441579da2432c28b87f51152055c0f98fcb020e009c8a191470926122c580915109f61b340264157a1da04f48a884930932055a0b2c5b10005058e9218e1c82c311b411b8c0482bb44648928101224d051e08b814682af450c87690cb088241320a3c5c9181504b60968ffc8283027c03f413f9f6243bc01381358b5a43d204ac10121e501fe2d6809480f701fc03d412da2d6041c8c241298b5a451a090cfcb1ff63ff47eb8fa7017e010424240d59f8e44e4083913e813f027c088802722b1027e7f281011fad01fe03f8fd502023f8204ac3e107be020e083917880ff0444013915680f745748ba81071fd9014688191050202441a01ec03d18be0a2460a403f8b5a462a003c5f70c96081c003803f00a201fc04180f300f63fda041c07f00a200fc00381f10bee124c041826304be43e2041c03f092a07c4101849304fa2b3a03fc137007e192c03d808300a201fc01f800703e2081c2fe8fb11f4e145c3fa91d3017e124c7fd408380fe17f4326802721ae0144003864d00fe009c0f880f321ea00fc11981290103124c8c8405180fe00fc24a864b0c9a0204013805100f64152028c64d0c9600fc0418081000e07c497584950bfa178403d85ad0a5a40fc820903b09fe08cc0289060810712542fb807b20b5020603f803f092a001c0f882070bfa17dc7b58f691ee6145c3fa88a9092604f47ba407f807e17ec2fb864b00f6459c3258007007e125403d85fb040e3f5c03f80f3209d01fe32585fb000e00fc03d8b0d0d9a0f1203dc3d50b6202043cf403f807e16c42fb85f90c96193404a864b027e00fe001803f040e17ec7eb91590c9a04442fd803f07bd012e86a8517230100fe09b864d007e041c013800703e2081c2fe85f70b8e01fc87890cf0a2e1fd48e9899d22e645e424c90510362300c184861f258245da01fc00703e2081c2fe85f70b8e00fc7ce8fab1fba050428b403f83e2081c325864d020200fc0908fad1a8216b403d403f807e001c10385fd0bee192c32687f500963e847cf85ad1a7a14cc026852d0d9a134c965848d1f45012e00382070bee192c32685e10106145ca29822b01aa021c7f48f63009601ee03d852c8097012c2c2809f099104863268207000e040401f91d30c42300c036823f251e04cc27681210a5a16140968f751ac6358424784c8825b12642468d331a621322090c1351ee100fe00381f1040e17f42fb85f90c9a051c01f812d02423f847d78ff30a76110495587f51eee474c11f84991ff1051e7c28f7f1efa3e2403680410a7611043fa8f6723a608fc24c8f8a825b04b400381f1040e17f42fb85c71f3a3eac7ee80ad02831fd48e988a9027a3f7c24c8f6f0362300c184861f1fc64b047f2413d8d9a1954130861b0d4504b601f800703e2081c2fe85e1025a0fc4423885123a61ec40568f9900da1884601823f1ed212647d1412d8c9a0404325846b096e04b410385fd0b5a3e7a096c46b0c96193425b8101000e07c410385fd0bee02b43fa91d30b5a01fc7d6823300da))) (q (ReplayFast.packedGroup 6 0xc0e58091003201cc030804b01464f9491e83ff0112045c0938605231e45e487a90d7266600e44019239035e02b4817934d2101001e09b8007006a006c001805909be014c0048117029a014402d8d6d00fa02a49824009806a00b47f79189022a018c8bc8b0d0b7a00243658080800f00b400384010106016426f804d00a2045c04380112329001e0018013000e05347f240078026001c007800324b6122c0a6801b1ada02f2009d179005a004a003c02d000e004c041400780964f92001c04b00aa025c00390a91c7238ec08c810f01c2428c85280031f2d001e013845708a2428c02e8137214e040400390a4804f04dc02a8f971c7238ec85380270222428c852803f00c2061a04bc137214d001e85380070c66072c02290a320d20464854820702aa4282003ce391c76429c7cb802701c2428c854800700b1021e27a84ef214d01ae24189ec80a308f4049835480830ac406e83d919660d341ce812304f6321a00ec0b31ba2446a009c62700810006025801d00d6045c02880e301d200040a680272135000601680611f2235246a58187047a01940008013010d014608780e102323f146a48d4b02823f0a00ec01d0146045c1aa804b012d007600e814902ca428200ec05102020464077807526da4da483d9003092607cc24a820520fa41b481c8135003903be0b2914280a3045c84d814920ee01149b493ad00ea01cc8248103226e43a4102862100a203bc601400b801645e2051c13b0145041616b8d02817f01742ac408782860c4a02bc34316a900a60059179027a4562005c133025a457a002cb15152e001458940098012002c09b8165230204448c74007800e03a2004c009001705947fb400982ca00240138137231d0026025800900163ca477185fb0209002e0048057017e021c005923d092a124c580803f028200a205fc087091602f202bc16522cd00a686c9057232e43dc8cc9083017e47540564009810e04fc7e98d5f00123fcc005c05d0916136a004c0571fd2357c0438029001202a4030800a80531be40258d5f010e48f47d080291f12050602e848b09b9015e02b8ff6827f04dc0708165231d04d630d8aa8813f018425e82c2806f46048b38101231d00d601a8037231204748af4083813e457c0418fee8207040c09f40a380fa0184051410382064514080913a820710040818134827f450489b8119227d02a603080a8827b04648bd4135a272043c89b4133820604048c4412d821e4582068ce81263d000e068800282530e440014097812e000a072c0e5000502f605e8002818303040014121892e000a065c0cb0005008e0118002823f0f7c00141078332000a07ec2ff000503ce1db800281ab0db400140c58a2a000a04ec435000502568e780028127066c001407fa8e2000a03ec583000501ee295800280ef1e1c001406d8f2a000a033c78f000501960c4800280c3169c001405d8b46000a02cc65f00b23e347cb405982a6053483440578b5e000a02ac4a9000501368f880028097129400140418002194201fd2ef001e4f9201ec06301fd00e68c99185021e467201bc0e1004e458201ac0611fdd004e00881750ca1004600091f6800b00140168b0c800b2bf42b2838f0cce0014352805503122aaa002cafd071e363c46891c10d921dbc34c869d006a00dc0028b0300221cfc4d28013158a45945514005806a1a7434c8afd071e363c46c87b90cce159402a818904e2185c54e8a9f021a029423b869b043a0a9c1d48d39000a094455091cf05e6091a01bc0350d3a2bf41c78d8f11b21ee4333805503122a7c1388a9d0226015a01acafd074a00da019c39d0ca500b625680028043452489e81032285004e02c85c50011001e23c84dc800317dc2fe800702ca00041b085f70026021c0b28007000612942fd864d0b8616b42d380c9229e04e46ce9025205a04040a7902902c6401a009c0330026192c0b285f90bfa001c0008003094a17dc3b385fb0c9a00d414282b1005a0164010818900ba1604031880c806b000c3b38f81225616b412180c9000600d40a381390072403201ac63f228d00ce0b285f90bfa001c0008003094a17dc2fd864d006600d489585ad019218740a39192806b05942fc85fb0c9a0814096864b000217e40b285f70ece000c252803305620164016849503120174069905e806717e400380030bee19342e1914b013a3d0404385a7007e04040a7917d02c642aa009c013000205942fc8007000630cc1d685fb0c9a16b403d820507b1004e0b280011866192c2fc85fd000e000c2fd85f70c9a004c8b39181020216b48c740139036126461986970ece000c2528013006616b403f90d7040a0b847c0912b048500ce28d809f040a44ac0ae803d00b1004e0019143227a040401980130b5a44e2019c5ad227d004e2d680d52096431c10281f300a2110487540018252193400d81650bfa17ec2fb85f90002459c8d290dd0082024c3fa91d30026416c24a8499018a46048d0820503e644b4a2d90fc8027459c009912d006603148c081f321fa18846014033810e124c24591a1017e43f40f98b011fee009c0a5918e802708140f680c521fa124c05f91a0800304a40b280070bfa17ec2fb85f90c9619342e18035000200cc009804b02d2449403e87f500ce07cc8e9928f21ce4acc09991348097192c0b2812900ee) (q (ReplayFast.packedGroup 6 0xc0b380610096048405f883f0fb220f43d2801b002600041c0801f0d0605b40168d09021a01ec1c6401f809602940278138803b006c00980010702000c03286990d8a342c1cc931f107620f48e087a50eee14bc2be817106b608f40868c87097a04ec07680e4802f012c00340138002000c0328167050a008400b800b021203ac1da81a10d86087400388990dfe004c060401b8002000c03280390f4a20f404d801b003a008400b800b034200ba00ec00100721f943ec80310009006e000803b000601940678025007e00aa002c01d00510006001806500362d9c0258cd50086159401b8cdd0002007c61e802319be011433093130e0e4cdc63b8265018e011c3ef8ca7019e47044618f5104790006001806500362d9c0258cd5006e337400081130009000600180650036012c02a8027043a2d9c66a803719ba01344b8811b076a03ac01a80010fc60a143ee808f244201bc0ad80df0a36039a00ec0550099000600e8000807b02d4000402d807a000200fc001005a007a026c063000101260508000802f00040168016808f05cc0004045815e0002021c6a7000101060f08000807f057c0004021805a008201dc5a5000100e67708000806f099c0004035a2360002019cd9b000100c60598000805f00b4663402b805a317a014c0ff0001006e0168cda803300b45c3400f805a0ae2005c2990001001e0168d028007012c000802d0006340c0c58bbb170e001c6928019001e317c3ab87ed0f4a14a40058c9a801f0004016818b00062e1c5dd8d03000e0064049807f0bfe01b469280b30752003c08280c90d221f7c6d4822502d647148e082390216030c0eb801b1a210066000802d0006062c6928d0317762e1c691812503f2299460a4007800200b40988067020e348c62f92a101a60e843ef91c5116200cc07d8354800700040c58003000e04c403f8129001e198400c802b00522e348b18b46805700040188d0a8053000403f8661001e01b4098802918c600ac88d87df238a03743938c348057044c0058c28805300ec000401980022c945e08bb326aa2e82003c00700022efc59282670051001e00080030316001c025802b04ce00bc68580190063458c627402f8002001c015856704ce019c1d6809d0e3e0102015c05d00022dcc0158b8d020e019c9378069168d00ae0008b7322c62d1c1d4821d054e0974468870b01162d52003cb8b0096000468480b3000e0a44630802f020e333469480550246018c76a80f90d324532003c0010166001c694810700ce0eb463080d300bd001e00080b322c6102463080cf07520874153847704ba1a643ea87df1daa03fc0a2911a800700040c580030056012c05a826718320a5c3358006805700045998297171619a40258007805a04e406485c508dd000e000802b026201b40018b8d1666458c14b8b47009604e406486b4800701b40018031000e0e1c07a4031805a04c460d83a500fe024c2ff806d0fbe471402588b1027203243488c0b1b52119c1e740078002142c0258c04800700041c582970162001c00180310226012c0058c868007000414b80030fc900ae0008b25172e0e2c14b80070053012c5d94027805a00045b38bf101620e2c00b8cd501b635745e587e510ce1edc239811d0da900660008b731a1202d46858a65176500360008381008e0262004c02d00022e1c20981e1235e015c7408b6103661c64004400598ee05943b54001801a2bbc025806500321dbc0028aab152e0154016801900da012c57e8b0d0002046c9a181970fda1e945fa8abf001e2b3a00dc71f018a000200ccb15005a00640838acf00962bf40988b130ac62c3454b8067013a1c7c18a8abf00362b7469c87df10560374573806506ee2aaa00dc02d00322a5c0838acf00962bf45868315157e019c0d1805d005a006454b8107159e012c57e8b0d062a2afc033926f026206cc1a682b1019a0d8200ccaef001b00b4006802915ba2a5c00d933702ce012c57e8b0d00e22afc0138ae707620064162812f048e087c06b8358804f00a456e8a9700962bf42b2801b0e32009c58a83410136101441d810d2382025406c4029804e2c541cc804b15fa0f3454b400d805a009c58a8b0d1556160454b8381049a2b3c0258afd00e22afc4cb802d07762aac0258afd004e2c3454b8b15011a0032013c02d00360eec0428add004e2aac07980fd159e010c03c8ae6804f00b400d808500ee012c57e8b0d02b22afc54b82950cd603c4015401b805a2c340258afd1626199c54b861700360f22011c3b9019500861dd8042803700b45868617157209c405288db02261eec56e83eb009e2b3a00cc74b1b2d004e25e80b88023027c09d804c801f04a4011400b80da1daa004c74b0256365a003cbcb00aa018a001c7d900aa00f2000c0010012001c001800b040207ec0078137016e00a4249807526da004c008902f02924012009c49b21090046008939f2472225c009916902324642009c60f0d9e069a008d0cd0232435a007c0450c6604dc014400b800200240038003001e01143198021029e04dc005400f800604dc055814f014d000609b8007040e003c00180010155003e003820703fe08140228633275a07cc0048007000604dc0ae800f0003053c000400fa2f2047c86b90f520aa4a34220822b046200dc035902e801304dc0038e0f0092) (ReplayFast.packedGroup 4 0x6000400380190016012c5b9800d171a0e6407b8b8b000a003c5a38009000e00345c680190002012c5b98005001e2d1c34e800b073203dc5c5883f0f6e1b4c330816505b10016005804901a220fc3ec8004801f000c1da80eb000e0064000804b16e6002c0068b8d073203dc5c58151001e0df45aa82c90175003e0018007003200040258b73001600345c6839901ee2e2c0a882bb043a25c408d83b501d64c7c41d882b11c22d841a0831903861802006c0070006012c5b980010032002c0068b8b006603dc59983951c4a2d1a006c0230005001e0008381000601940b3801b001a05f4012804b000e313c007824d0afa08f41828010801f000c032800d004a006c0078d0a801b012c00b801b00020e04001806502ce001c6278041107620f48e0800f1a1600347a88113047a321c02a80d5002a3422007c0010702006c6278041107a472c3d283950026000c1dc800f019634242b3929f15c63c641a28683021a19843838c87014a35fa007c007000601940648139001e00f403b9020802f006c00180170096007468580f31c4a00f200ec00300ca012c00e89710236006c009800107020e6498f883b10de0084643801f097212f464b823d00aa10042be811709ed008600183b50002079c9108138803f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39625 : (runProg 6 (evenMask 217) (s39625,get4 s39625 0) p39625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h78 h80 h84 h94 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z6905,(R u1 Z3 1)⟩,⟨(R u84 Z1032 84),(R (R Z4502 u60 60) u124 124),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6214,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3759,(R Z7277 u64 64),(R u65 Z130 65)⟩,⟨Z1199,Z4731,Z1199,Z1199⟩,⟨(R u104 Z1963 104),Z5616,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2775,Z6430,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z408 1),(R Z3994 u72 72),(R Z7631 u64 64),(R u1 Z408 1)⟩,⟨(R Z1355 u94 94),(R Z4890 u72 72),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2224,Z5810,Z2224,Z2224⟩,⟨(R u113 Z2934 113),Z6584,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4242 u60 60) u124 124),(R Z7790 u64 64),(R u80 Z757 80)⟩,⟨(R u29 Z1503 29),(R Z5183 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2398 45),Z6052,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3261,Z6752,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R Z6981 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4567,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5512,Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6258,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R Z7352 u64 64),(R u65 Z232 65)⟩,⟨(R Z1226 u20 20),(R Z4771 u72 72),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2029 103),(R (R Z5650 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2805,Z6472,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z517 12),(R Z4034 u72 72),Z7657,(R u12 Z517 12)⟩,⟨Z1396,(R Z5067 u78 78),Z1396,Z1396⟩,⟨(R u12 Z2260 12),(R (R Z5867 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3011,(R Z6650 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4330,(R Z7845 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6088,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R Z3316 u124 124),Z6801,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R Z7106 u64 64),(R u1 Z45 1)⟩,⟨Z1122,Z4614,Z1122,Z1122⟩,⟨Z1852,Z5545,Z1852,Z1852⟩,⟨(R (R Z2652 u20 20) u60 60),Z6354,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z292,Z3850,Z7509,Z292⟩,⟨(R u29 Z1267 29),(R Z4811 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5698,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2830 103),Z6510,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4136 u78 78),Z7699,(R Z563 u76 76)⟩,⟨(R u12 Z1419 12),(R Z5109 u78 78),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2315 109),Z5978,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),Z6680,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z934,Z4367,Z934,Z934⟩,⟨(R Z1627 u16 16),(R (R Z5311 u60 60) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),Z6124,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,(R Z6828 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R Z7172 u64 64),(R u1 Z92 1)⟩,⟨Z1155,(R (R Z4700 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5584 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,Z6390,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),Z3882,Z7567,(R u103 Z341 103)⟩,⟨Z1322,(R Z4837 u72 72),Z1322,Z1322⟩,⟨(R u106 Z2183 106),(R (R Z5758 u60 60) u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u104 Z2874 104),Z6550,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z618,(R Z4186 u78 78),(R Z7758 u64 64),Z618⟩,⟨(R u29 Z1476 29),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),Z6014,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3196,Z6719,Z3196,Z3196⟩⟩,⟨⟨(R u84 Z1016 84),Z4422,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5441,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R Z6168 u64 64),Z2522,Z2522⟩,⟨Z3452,Z6853,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z6950,(R u1 Z12 1)⟩,⟨(R u84 Z1036 84),Z4510,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1788 u39 39),Z5480,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),Z6224,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3763,(R Z7289 u64 64),(R u12 Z159 12)⟩,⟨Z1204,(R (R Z4754 u72 72) u78 78),Z1204,Z1204⟩,⟨Z1975,Z5623,Z1975,Z1975⟩,⟨Z2779,Z6440,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),(R Z4002 u72 72),Z7641,(R u65 Z446 65)⟩,⟨Z1360,(R (R (R Z4895 u60 60) u72 72) u124 124),Z1360,Z1360⟩,⟨Z2232,(R (R Z5814 u60 60) u124 124),Z2232,Z2232⟩,⟨Z2953,Z6594,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z813 80),Z4247,(R Z7822 u64 64),(R u80 Z813 80)⟩,⟨(R u29 Z1507 29),(R Z5188 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6058,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3294,Z6759,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,Z7004,(R u65 Z32 65)⟩,⟨Z1091,(R (R Z4578 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1832,(R (R Z5518 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2605 113),Z6270,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z250,Z3818,(R Z7387 u64 64),Z250⟩,⟨Z1231,(R Z4778 u72 72),Z1231,Z1231⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5667,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2813 u39 39),Z6480,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z524,(R (R (R Z4039 u60 60) u72 72) u124 124),Z7674,Z524⟩,⟨Z1403,(R Z5089 u78 78),Z1403,Z1403⟩,⟨Z2273,(R (R Z5872 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3018,Z6656,Z3018,Z3018⟩⟩,⟨⟨Z883,Z4346,(R Z7850 u64 64),Z883⟩,⟨(R u93 Z1581 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2477 80),(R Z6098 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3320,Z6806,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7118,(R u65 Z65 65)⟩,⟨Z1131,Z4619,Z1131,Z1131⟩,⟨(R u104 Z1856 104),Z5550,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u84 Z2664 84),Z6362,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3857,Z7516,(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1287 93),(R Z4817 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2166 106),Z5703,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2840,Z6518,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z569 12),(R Z4155 u78 78),(R Z7722 u64 64),(R u12 Z569 12)⟩,⟨(R u84 Z1441 84),(R Z5113 u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),Z5986,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6684,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z959 u20 20),Z4378,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5425,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6134,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3372,Z6833,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R Z7187 u64 64),(R u1 Z102 1)⟩,⟨Z1167,(R (R Z4712 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5592,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2749,(R Z6400 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u103 Z345 103),Z3935,Z7578,(R u103 Z345 103)⟩,⟨Z1329,(R Z4847 u72 72),Z1329,Z1329⟩,⟨(R u106 Z2187 106),(R (R Z5783 u60 60) u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u104 Z2880 104),Z6558,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4196,(R Z7765 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6022,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3207 u94 94),Z6734,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u84 Z1020 84),Z4446,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5448,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6182,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3458,Z6864,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,Z6971,(R u65 Z20 65)⟩,⟨(R u84 Z1040 84),Z4538,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u103 Z1798 103),(R (R Z5500 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2577 49),Z6240,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3771,Z7332,(R (R Z189 u72 72) u76 76)⟩,⟨Z1211,(R (R Z4759 u72 72) u78 78),Z1211,Z1211⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5640 u60 60) u124 124),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2783,Z6452,Z2783,Z2783⟩⟩,⟨⟨Z465,(R Z4009 u72 72),Z7647,Z465⟩,⟨Z1369,(R Z4900 u72 72),Z1369,Z1369⟩,⟨Z2237,(R (R Z5857 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2979,Z6630,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4252,(R Z7829 u64 64),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1553,Z5208,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6068,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3304,Z6768,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7029,(R u1 Z37 1)⟩,⟨Z1107,Z4588,Z1107,Z1107⟩,⟨(R Z1840 u40 40),Z5527,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2615 113),Z6278,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z261,Z3824,Z7489,Z261⟩,⟨(R u84 Z1238 84),(R Z4800 u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 Z2068 104),Z5676,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2818,Z6488,Z2818,Z2818⟩⟩,⟨⟨Z551,(R Z4044 u72 72),(R Z7684 u64 64),Z551⟩,⟨Z1408,(R Z5097 u78 78),Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z5958,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3041,Z6664,Z3041,Z3041⟩⟩,⟨⟨(R Z907 u20 20),Z4354,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1591 93),Z5281,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6104,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3328,(R Z6817 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7138,(R u65 Z69 65)⟩,⟨(R Z1142 u94 94),(R (R Z4684 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1860,Z5557,Z1860,Z1860⟩,⟨(R Z2675 u124 124),Z6374,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z306,Z3873,Z7534,Z306⟩,⟨Z1304,(R Z4824 u72 72),Z1304,Z1304⟩,⟨(R u106 Z2174 106),(R (R Z5714 u60 60) u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2853,(R Z6530 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u12 Z579 12),(R Z4175 u78 78),(R Z7729 u64 64),(R u12 Z579 12)⟩,⟨(R u29 Z1468 29),(R Z5122 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z5994,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6694,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z968 84),Z4402,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1649 80),Z5429,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2513 113),Z6146,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3384,Z6842,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,Z7229,(R u65 Z116 65)⟩,⟨Z1180,Z4719,Z1180,Z1180⟩,⟨(R Z1946 u40 40),Z5596,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2762,Z6410,Z2762,Z2762⟩⟩,⟨⟨Z356,(R (R Z3980 u72 72) u78 78),Z7598,Z356⟩,⟨Z1341,(R Z4858 u72 72),Z1341,Z1341⟩,⟨Z2198,(R (R Z5787 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u104 Z2885 104),(R Z6566 u64 64),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R Z694 u16 16),Z4214,Z7777,(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5161 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6030,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3232 u64 64),Z6741,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4460 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1737 u42 42),(R (R Z5461 u60 60) u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2530 49),Z6192,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,(R Z6873 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z6976,(R u65 Z24 65)⟩,⟨(R u29 Z1050 29),Z4546,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1815,(R (R Z5506 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6248,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3795,(R Z7342 u64 64),(R u1 Z206 1)⟩,⟨Z1221,(R (R Z4766 u72 72) u78 78),Z1221,Z1221⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5646,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2787,Z6460,Z2787,Z2787⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4015 u72 72),(R Z7651 u64 64),(R (R Z506 u76 76) u78 78)⟩,⟨Z1381,(R Z5059 u78 78),Z1381,Z1381⟩,⟨Z2241,(R (R Z5863 u60 60) u124 124),Z2241,Z2241⟩,⟨(R u106 Z2991 106),Z6638,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4316,Z7834,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5220,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6080,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3311 u124 124),Z6793,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7042,(R u1 Z41 1)⟩,⟨Z1116,Z4608,Z1116,Z1116⟩,⟨Z1848,Z5533,Z1848,Z1848⟩,⟨Z2628,(R Z6290 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z267,Z3829,Z7503,Z267⟩,⟨(R Z1251 u72 72),(R Z4807 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2083,Z5694,Z2083,Z2083⟩,⟨Z2822,Z6496,Z2822,Z2822⟩⟩,⟨⟨(R Z559 u76 76),(R Z4124 u78 78),Z7690,(R Z559 u76 76)⟩,⟨Z1412,(R Z5103 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2304 45),Z5966,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3045,(R Z6672 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z923 84),Z4362,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1595 93),Z5302,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),Z6116,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3337,Z6823,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7165,Z88⟩,⟨(R Z1147 u94 94),Z4694,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1864,(R (R Z5578 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2713 113),Z6382,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3878,Z7552,(R Z323 u39 39)⟩,⟨Z1315,(R Z4828 u72 72),Z1315,Z1315⟩,⟨(R u106 Z2178 106),(R (R Z5744 u60 60) u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2868,Z6542,Z2868,Z2868⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z7740 u64 64),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1472 29),(R Z5126 u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),Z6006,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),Z6704,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4412 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1654 u94 94),Z5437,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u113 Z2517 113),Z6156,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3395,Z6849,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7241,(R u65 Z126 65)⟩,⟨Z1195,(R (R Z4726 u60 60) u124 124),Z1195,Z1195⟩,⟨(R u104 Z1951 104),Z5611,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2770,Z6422,Z2770,Z2770⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z3990 u72 72),Z7623,(R (R Z375 u16 16) u40 40)⟩,⟨Z1348,(R Z4871 u72 72),Z1348,Z1348⟩,⟨Z2212,Z5806,Z2212,Z2212⟩,⟨(R u49 Z2895 49),Z6576,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z747 u16 16),Z4231,(R Z7781 u64 64),(R Z747 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5178 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z6038,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3237,(R Z6747 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1028 84),Z4474,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1754,(R (R Z5470 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z6200,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3491,Z6878,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,Z6906,(R u1 Z4 1)⟩,⟨(R u84 Z1033 84),(R (R Z4503 u60 60) u124 124),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1773,Z5477,Z1773,Z1773⟩,⟨(R u113 Z2555 113),Z6216,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z139,Z3760,Z7278,Z139⟩,⟨Z1200,Z4732,Z1200,Z1200⟩,⟨(R u104 Z1966 104),Z5620,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2776,Z6432,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),(R Z3996 u72 72),Z7633,(R u65 Z434 65)⟩,⟨(R Z1356 u94 94),(R (R (R Z4891 u60 60) u72 72) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2225,(R (R Z5811 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u113 Z2939 113),Z6586,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4243 u60 60) u124 124),(R Z7793 u64 64),(R u80 Z758 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z6053,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,Z6753,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,Z6985,(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4568,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z5515,Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6260,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3811,(R Z7361 u64 64),Z244⟩,⟨(R Z1227 u20 20),(R Z4772 u72 72),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5651 u60 60) u124 124),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R Z2810 u39 39),Z6474,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4035 u72 72),Z7658,(R u12 Z518 12)⟩,⟨Z1400,(R Z5069 u78 78),Z1400,Z1400⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R Z5869 u60 60) u124 124),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3012,(R Z6651 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4332,Z7846,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z5238,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6090,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3317,Z6802,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z7108,(R u65 Z62 65)⟩,⟨Z1124,Z4615,Z1124,Z1124⟩,⟨Z1853,Z5547,Z1853,Z1853⟩,⟨(R (R Z2653 u20 20) u60 60),Z6356,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3854,Z7510,(R (R Z294 u72 72) u78 78)⟩,⟨Z1278,(R Z4812 u72 72),Z1278,Z1278⟩,⟨(R u109 Z2122 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),Z6512,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z564,(R Z4146 u78 78),(R Z7704 u64 64),Z564⟩,⟨(R u12 Z1425 12),(R Z5110 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2316 109),Z5980,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),Z6681,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z936,Z4368,Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),Z5418,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6128,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3353,Z6829,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3670,Z7176,(R u1 Z99 1)⟩,⟨Z1158,Z4702,Z1158,Z1158⟩,⟨(R u109 Z1905 109),(R (R Z5585 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2736,Z6392,Z2736,Z2736⟩⟩,⟨⟨(R u103 Z342 103),Z3883,Z7568,(R u103 Z342 103)⟩,⟨Z1323,(R Z4839 u72 72),Z1323,Z1323⟩,⟨(R u106 Z2184 106),Z5759,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u104 Z2876 104),Z6552,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4187 u78 78),Z7760,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5136 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z6016,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3198,Z6726,Z3198,Z3198⟩⟩,⟨⟨(R u84 Z1017 84),Z4426,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5442,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6172,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3454,Z6854,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,Z6956,(R u1 Z13 1)⟩,⟨(R u84 Z1037 84),Z4511,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1789,(R (R Z5496 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2574,Z6228,Z2574,Z2574⟩⟩,⟨⟨(R Z164 u20 20),Z3764,Z7308,(R Z164 u20 20)⟩,⟨Z1205,(R (R Z4755 u72 72) u78 78),Z1205,Z1205⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5624,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2780,Z6444,Z2780,Z2780⟩⟩,⟨⟨Z455,(R Z4006 u72 72),(R Z7642 u64 64),Z455⟩,⟨Z1362,(R Z4896 u72 72),Z1362,Z1362⟩,⟨Z2233,(R (R Z5815 u60 60) u124 124),Z2233,Z2233⟩,⟨Z2964,Z6596,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4248,Z7824,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z6060,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3298,Z6760,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7008 u64 64),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z4580 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1833,Z5522,Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z6272,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z255,Z3820,Z7389,Z255⟩,⟨(R u84 Z1232 84),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5668,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2815,Z6482,Z2815,Z2815⟩⟩,⟨⟨Z525,(R (R (R Z4040 u60 60) u72 72) u124 124),Z7680,Z525⟩,⟨Z1404,(R Z5090 u78 78),Z1404,Z1404⟩,⟨(R u106 Z2279 106),Z5875,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3023 u60 60),Z6658,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z904 u20 20),Z4348,(R Z7851 u64 64),(R Z904 u20 20)⟩,⟨(R u93 Z1582 93),Z5271,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 Z2478 104),(R Z6099 u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3321,Z6809,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7121,(R u65 Z66 65)⟩,⟨Z1133,Z4678,Z1133,Z1133⟩,⟨(R u104 Z1857 104),Z5553,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u84 Z2667 84),Z6364,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z298 u78 78),Z3861,(R Z7521 u64 64),(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),(R Z4820 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2170 106),Z5704,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2841,Z6520,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z573 12),(R Z4156 u78 78),Z7724,(R u12 Z573 12)⟩,⟨(R u84 Z1444 84),(R Z5114 u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2320 109),Z5988,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6686 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),Z4384,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1638 80),Z5426,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),Z6136,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3373,(R Z6838 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3679,Z7203,(R u1 Z103 1)⟩,⟨Z1169,Z4714,Z1169,Z1169⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨Z2750,Z6402,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z3963 u60 60) u124 124),Z7581,(R u103 Z346 103)⟩,⟨Z1330,(R Z4849 u72 72),Z1330,Z1330⟩,⟨(R u106 Z2188 106),Z5784,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2881,Z6560,Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4198,(R Z7767 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5155 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6024,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3208 u94 94),Z6735,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u84 Z1021 84),Z4450,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1712,(R (R Z5451 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6184,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,Z6865,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z6972,(R u65 Z21 65)⟩,⟨(R u84 Z1041 84),(R (R Z4542 u60 60) u124 124),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1799,Z5501,Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z6242,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,Z3774,Z7333,Z194⟩,⟨Z1215,(R (R Z4763 u72 72) u78 78),Z1215,Z1215⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5643,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2784,Z6454,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z471 12),(R Z4010 u72 72),Z7648,(R u12 Z471 12)⟩,⟨Z1370,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1370,Z1370⟩,⟨Z2238,Z5859,Z2238,Z2238⟩,⟨(R u106 Z2982 106),Z6632,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4313,(R Z7831 u64 64),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),Z5213,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),Z6074,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3305,Z6770,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R Z7030 u64 64),(R u1 Z38 1)⟩,⟨Z1108,Z4599,Z1108,Z1108⟩,⟨(R u104 Z1845 104),Z5528,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2616 113),Z6280,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z262,Z3825,(R Z7500 u64 64),Z262⟩,⟨(R u84 Z1240 84),(R Z4801 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u104 Z2070 104),(R (R Z5677 u60 60) u124 124),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u103 Z2819 103),(R Z6490 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z555,(R Z4046 u72 72),(R Z7686 u64 64),Z555⟩,⟨Z1409,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z5960,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3042,Z6666,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z920 84),Z4356,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1592 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z6106,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3331,Z6819,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7144 u64 64),(R u65 Z70 65)⟩,⟨(R Z1143 u94 94),Z4686,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z1861 104),Z5558,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2681,Z6376,Z2681,Z2681⟩⟩,⟨⟨Z308,Z3874,Z7536,Z308⟩,⟨Z1307,(R Z4825 u72 72),Z1307,Z1307⟩,⟨(R u106 Z2175 106),Z5719,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6532 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4176 u78 78),Z7734,(R u12 Z580 12)⟩,⟨(R u29 Z1469 29),(R Z5123 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z5996,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z6696,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z969 84),Z4406,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1650,Z5430,Z1650,Z1650⟩,⟨(R u113 Z2514 113),Z6148,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3385,Z6843,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,Z7235,(R u65 Z117 65)⟩,⟨Z1181,(R (R Z4722 u60 60) u124 124),Z1181,Z1181⟩,⟨(R Z1947 u40 40),Z5599,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2764,Z6412,Z2764,Z2764⟩⟩,⟨⟨Z359,(R Z3982 u72 72),(R Z7604 u64 64),Z359⟩,⟨Z1342,(R Z4859 u72 72),Z1342,Z1342⟩,⟨Z2199,Z5802,Z2199,Z2199⟩,⟨(R u104 Z2886 104),(R Z6567 u64 64),(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R Z695 u16 16),Z4216,Z7778,(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z6032,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3233 u64 64),Z6743,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z1025 84),Z4467,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u106 Z1749 106),Z5464,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2531 49),Z6194,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,Z6875,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z6977,(R u65 Z25 65)⟩,⟨Z1065,Z4550,Z1065,Z1065⟩,⟨Z1818,(R (R Z5507 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6252,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3797,Z7343,(R u65 Z221 65)⟩,⟨(R Z1222 u20 20),(R (R Z4767 u72 72) u78 78),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u103 Z2016 103),(R (R Z5647 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2792,Z6466,Z2792,Z2792⟩⟩,⟨⟨Z512,(R Z4016 u72 72),Z7654,Z512⟩,⟨Z1383,(R Z5060 u78 78),Z1383,Z1383⟩,⟨Z2242,Z5864,Z2242,Z2242⟩,⟨(R u106 Z2992 106),Z6640,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4318,Z7835,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5223,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6082,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3312 u124 124),Z6794,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R Z7067 u64 64),(R u1 Z42 1)⟩,⟨Z1117,(R (R Z4610 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u104 Z1849 104),Z5536,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2649 u60 60),(R Z6292 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z268,Z3830,Z7505,Z268⟩,⟨Z1254,(R Z4808 u72 72),Z1254,Z1254⟩,⟨(R Z2107 u42 42),(R (R Z5695 u60 60) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2823 103),Z6498,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4130 u78 78),Z7691,(R Z560 u76 76)⟩,⟨Z1413,(R Z5104 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z5968,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),Z6674,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u84 Z924 84),Z4364,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1606,(R (R Z5307 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2495 49),Z6118,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3339,Z6824,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R Z7166 u64 64),(R u1 Z89 1)⟩,⟨Z1148,Z4696,Z1148,Z1148⟩,⟨Z1868,Z5579,Z1868,Z1868⟩,⟨(R u113 Z2714 113),Z6384,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3879,Z7559,(R Z324 u39 39)⟩,⟨Z1316,(R Z4834 u72 72),Z1316,Z1316⟩,⟨(R u106 Z2179 106),(R (R Z5747 u60 60) u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u104 Z2869 104),Z6544,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4182 u78 78),Z7748,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1473 29),(R Z5129 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6008,Z2329,Z2329⟩,⟨(R Z3182 u64 64),(R Z6706 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z979,Z4414,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5438,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6160,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3399,Z6850,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,Z7242,(R u65 Z127 65)⟩,⟨Z1196,(R (R Z4727 u60 60) u124 124),Z1196,Z1196⟩,⟨(R u104 Z1954 104),Z5612,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2771,Z6424,Z2771,Z2771⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z3991 u72 72),Z7625,(R (R Z377 u16 16) u40 40)⟩,⟨Z1349,(R Z4872 u72 72),Z1349,Z1349⟩,⟨Z2217,Z5807,Z2217,Z2217⟩,⟨(R u113 Z2921 113),Z6578,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4238,(R Z7786 u64 64),(R Z748 u16 16)⟩,⟨(R (R u93 Z1499 93) u94 94),(R Z5179 u78 78),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u45 Z2386 45),Z6046,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3242,Z6748,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z1029 84),Z4476,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u106 Z1755 106),Z5471,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2551 113),Z6208,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3493,(R Z6880 u64 64),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R Z6916 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z1034 84),(R (R Z4504 u60 60) u124 124),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1786 u39 39),(R (R Z5478 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2556 113),Z6218,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z141,Z3761,(R Z7282 u64 64),Z141⟩,⟨Z1201,(R (R Z4751 u72 72) u78 78),Z1201,Z1201⟩,⟨Z1968,Z5621,Z1968,Z1968⟩,⟨Z2777,Z6434,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),(R Z3998 u72 72),Z7634,(R u65 Z440 65)⟩,⟨(R Z1358 u94 94),(R Z4892 u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2229,Z5812,Z2229,Z2229⟩,⟨Z2942,Z6588,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4244 u60 60) u124 124),(R Z7795 u64 64),(R u80 Z759 80)⟩,⟨(R u29 Z1505 29),(R Z5186 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6054,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3292,Z6755,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z6996,(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4573,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z5516,Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6266,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3813,(R Z7369 u64 64),Z247⟩,⟨(R u84 Z1228 84),(R Z4774 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5654,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R Z2811 u39 39),Z6476,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4036 u72 72),(R Z7659 u64 64),(R u12 Z519 12)⟩,⟨Z1401,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1401,Z1401⟩,⟨(R u106 Z2269 106),(R (R Z5870 u60 60) u124 124),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3016,(R Z6652 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4334,(R Z7847 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),Z5245,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u104 Z2472 104),Z6092,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3318,Z6803,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7112,(R u65 Z63 65)⟩,⟨Z1127,Z4616,Z1127,Z1127⟩,⟨Z1854,(R (R Z5548 u60 60) u124 124),Z1854,Z1854⟩,⟨(R (R Z2654 u20 20) u60 60),Z6358,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3855,(R Z7511 u64 64),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1281 93),(R Z4814 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z5701,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),Z6514,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4150 u78 78),Z7712,(R u12 Z567 12)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5111 u78 78),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z5982,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,Z6682,Z3051,Z3051⟩⟩,⟨⟨(R Z957 u20 20),Z4370,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5421,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6130,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,Z6830,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,Z7177,(R u1 Z100 1)⟩,⟨Z1160,Z4704,Z1160,Z1160⟩,⟨(R u109 Z1906 109),Z5588,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2743,Z6396,Z2743,Z2743⟩⟩,⟨⟨Z343,Z3885,Z7576,Z343⟩,⟨Z1327,(R Z4845 u72 72),Z1327,Z1327⟩,⟨(R u106 Z2185 106),(R (R Z5776 u60 60) u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2877,Z6554,Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4188 u78 78),Z7761,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),(R Z5139 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),Z6018,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3205,(R Z6730 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u84 Z1018 84),Z4433,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5444,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6178,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R Z6855 u64 64),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R Z6958 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1038 84),Z4518,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1791 u39 39),Z5498,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2575,(R Z6232 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u84 Z177 84),Z3765,Z7320,(R u84 Z177 84)⟩,⟨Z1209,(R (R Z4756 u72 72) u78 78),Z1209,Z1209⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5638,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2781,(R Z6448 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z459,(R Z4007 u72 72),Z7643,Z459⟩,⟨Z1363,(R (R (R Z4898 u60 60) u72 72) u124 124),Z1363,Z1363⟩,⟨Z2235,Z5816,Z2235,Z2235⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z6598 u64 64),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4250,Z7825,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6062,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3299,(R Z6763 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7017,Z35⟩,⟨Z1096,Z4584,Z1096,Z1096⟩,⟨Z1834,Z5523,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z6274,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,Z3821,Z7390,Z256⟩,⟨(R u84 Z1234 84),(R Z4782 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5669 u60 60) u124 124),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u103 Z2816 103),Z6484,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z531,(R Z4042 u72 72),(R Z7681 u64 64),Z531⟩,⟨Z1406,(R Z5092 u78 78),Z1406,Z1406⟩,⟨(R (R Z2293 u76 76) u124 124),Z5954,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3037,Z6660,Z3037,Z3037⟩⟩,⟨⟨(R Z905 u20 20),Z4350,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),(R Z6100 u64 64),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3325,Z6811,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R Z7127 u64 64),(R u65 Z67 65)⟩,⟨Z1134,(R (R Z4682 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1858,Z5554,Z1858,Z1858⟩,⟨(R u84 Z2670 84),Z6366,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3866,(R Z7530 u64 64),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1293 93),(R Z4822 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2171 106),(R (R Z5705 u60 60) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2844,Z6524,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z574 12),(R Z4170 u78 78),Z7725,(R u12 Z574 12)⟩,⟨(R u84 Z1450 84),(R Z5115 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2321 109),Z5990,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6688 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z962,Z4386,Z962,Z962⟩,⟨(R u80 Z1640 80),Z5427,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2511 113),Z6142,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3375,Z6839,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7216,(R u1 Z104 1)⟩,⟨Z1170,Z4715,Z1170,Z1170⟩,⟨Z1943,Z5594,Z1943,Z1943⟩,⟨Z2754,Z6404,Z2754,Z2754⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3978 u72 72) u78 78),(R Z7587 u64 64),(R Z347 u72 72)⟩,⟨Z1332,(R Z4853 u72 72),Z1332,Z1332⟩,⟨Z2189,Z5785,Z2189,Z2189⟩,⟨(R u104 Z2882 104),Z6562,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R Z692 u16 16),Z4206,(R Z7768 u64 64),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5159 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),(R Z6026 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3209 u94 94),Z6736,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u84 Z1022 84),Z4452,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1735,Z5452,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6186,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,Z6866,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,Z6973,(R u65 Z22 65)⟩,⟨Z1042,(R (R Z4543 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u103 Z1808 103),(R (R Z5503 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2579 49),Z6244,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,Z7336,(R u1 Z195 1)⟩,⟨Z1216,(R (R Z4764 u72 72) u78 78),Z1216,Z1216⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5644 u60 60) u124 124),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2785,Z6456,Z2785,Z2785⟩⟩,⟨⟨(R u106 Z495 106),(R Z4012 u72 72),Z7649,(R u106 Z495 106)⟩,⟨Z1375,(R (R (R Z4902 u60 60) u72 72) u124 124),Z1375,Z1375⟩,⟨Z2239,(R (R Z5860 u60 60) u124 124),Z2239,Z2239⟩,⟨(R u106 Z2989 106),Z6634,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4314,(R Z7832 u64 64),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1555 29),Z5218,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6076,Z2435,Z2435⟩,⟨Z3306,Z6772,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R Z7033 u64 64),(R u1 Z39 1)⟩,⟨Z1111,Z4602,Z1111,Z1111⟩,⟨Z1846,(R (R Z5529 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2617 113),Z6284,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,Z3826,Z7501,Z263⟩,⟨Z1242,(R Z4803 u72 72),Z1242,Z1242⟩,⟨(R u104 Z2073 104),Z5678,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2820,(R Z6492 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z556,(R Z4047 u72 72),(R Z7687 u64 64),Z556⟩,⟨Z1410,(R Z5100 u78 78),Z1410,Z1410⟩,⟨(R u45 Z2300 45),Z5962,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3043,Z6668,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4358 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1593 93),Z5283,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),Z6108,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3333,Z6820,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R Z7157 u64 64),(R u65 Z71 65)⟩,⟨(R Z1145 u94 94),Z4691,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u104 Z1862 104),(R (R Z5574 u60 60) u124 124),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2682 49),Z6378,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z321,Z3875,(R Z7538 u64 64),Z321⟩,⟨Z1309,(R Z4826 u72 72),Z1309,Z1309⟩,⟨(R u106 Z2176 106),(R (R Z5722 u60 60) u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6534,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z581 12),(R (R (R Z4178 u60 60) u78 78) u124 124),Z7735,(R u12 Z581 12)⟩,⟨(R u29 Z1470 29),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6002,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3179 u64 64),(R Z6698 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4408,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u80 Z1651 80),Z5433,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2515 113),Z6150,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3392,Z6845,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,(R Z7237 u64 64),(R u65 Z118 65)⟩,⟨Z1190,(R (R Z4723 u60 60) u124 124),Z1190,Z1190⟩,⟨(R Z1948 u40 40),Z5604,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2768,Z6414,Z2768,Z2768⟩⟩,⟨⟨Z365,(R Z3983 u72 72),(R Z7617 u64 64),Z365⟩,⟨Z1343,(R Z4862 u72 72),Z1343,Z1343⟩,⟨Z2209,Z5803,Z2209,Z2209⟩,⟨Z2888,(R Z6568 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z724,Z4218,Z7779,Z724⟩,⟨(R u93 Z1496 93),(R Z5163 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z6034,Z2382,Z2382⟩,⟨(R Z3234 u64 64),Z6744,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1026 84),Z4468,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1750,Z5467,Z1750,Z1750⟩,⟨(R u49 Z2532 49),Z6196,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,Z6876,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,Z6979,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4551,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z5508,Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z6254,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,Z7346,(R u65 Z226 65)⟩,⟨(R Z1223 u20 20),(R Z4769 u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2021 103),Z5648,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2796,Z6468,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z513 12),(R Z4027 u72 72),Z7655,(R u12 Z513 12)⟩,⟨Z1394,(R Z5061 u78 78),Z1394,Z1394⟩,⟨(R u12 Z2249 12),Z5865,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2994 u124 124),Z6644,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4319,(R Z7841 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),Z5226,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6084,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3313 u124 124),Z6797,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7084,(R u1 Z43 1)⟩,⟨Z1119,(R (R Z4611 u60 60) u124 124),Z1119,Z1119⟩,⟨(R u104 Z1850 104),(R (R Z5539 u60 60) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6350,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z270,Z3847,Z7506,Z270⟩,⟨(R u29 Z1255 29),(R Z4809 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5696,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2827 103),Z6500,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4132 u78 78),(R Z7696 u64 64),(R Z561 u76 76)⟩,⟨Z1414,(R Z5105 u78 78),Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z5974,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),Z6676,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z926,Z4365,Z926,Z926⟩,⟨Z1611,Z5308,Z1611,Z1611⟩,⟨(R u49 Z2497 49),Z6120,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3341,Z6825,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R Z7169 u64 64),(R u1 Z90 1)⟩,⟨Z1152,(R (R Z4698 u60 60) u124 124),Z1152,Z1152⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z6386,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3880,(R Z7560 u64 64),(R Z325 u39 39)⟩,⟨Z1318,(R (R (R Z4835 u60 60) u72 72) u124 124),Z1318,Z1318⟩,⟨(R u106 Z2180 106),(R (R Z5750 u60 60) u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2871,Z6546,Z2871,Z2871⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4183 u78 78),Z7751,(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1474 29),(R Z5132 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6010,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,(R Z6708 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z980,Z4416,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5439,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6164,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,Z6851,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z7244,(R u65 Z128 65)⟩,⟨Z1197,(R (R Z4728 u60 60) u124 124),Z1197,Z1197⟩,⟨(R u104 Z1961 104),(R (R Z5614 u60 60) u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2773,Z6426,Z2773,Z2773⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z3992 u72 72),(R Z7626 u64 64),(R (R Z378 u16 16) u40 40)⟩,⟨Z1353,(R (R (R Z4873 u60 60) u72 72) u124 124),Z1353,Z1353⟩,⟨Z2220,(R (R Z5808 u60 60) u124 124),Z2220,Z2220⟩,⟨(R u113 Z2928 113),Z6580,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4239,Z7788,(R u80 Z755 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z6048,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3258,Z6750,Z3258,Z3258⟩⟩,⟨⟨(R u84 Z1030 84),Z4492,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u106 Z1756 106),Z5472,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2552 113),Z6210,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,(R Z6882 u64 64),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3503,Z6927,(R u1 Z11 1)⟩,⟨(R u84 Z1035 84),Z4506,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1787 u39 39),Z5479,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2557 113),Z6220,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z150 12),Z3762,Z7285,(R u12 Z150 12)⟩,⟨Z1203,(R (R Z4753 u72 72) u78 78),Z1203,Z1203⟩,⟨Z1969,(R (R Z5622 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2778,Z6436,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),(R Z4000 u72 72),Z7636,(R u65 Z441 65)⟩,⟨(R Z1359 u94 94),(R Z4894 u72 72),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2230,Z5813,Z2230,Z2230⟩,⟨Z2946,Z6592,Z2946,Z2946⟩⟩,⟨⟨Z776,Z4246,(R Z7796 u64 64),Z776⟩,⟨(R u29 Z1506 29),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),Z6056,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3293,Z6757,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7003,(R u65 Z31 65)⟩,⟨(R u93 Z1088 93),Z4576,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,Z5517,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6268,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z249,Z3816,(R Z7382 u64 64),Z249⟩,⟨Z1229,(R Z4775 u72 72),Z1229,Z1229⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5660 u60 60) u124 124),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R Z2812 u39 39),Z6478,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4038 u60 60) u72 72) u124 124),(R Z7672 u64 64),(R u12 Z522 12)⟩,⟨Z1402,(R Z5088 u78 78),Z1402,Z1402⟩,⟨(R u106 Z2270 106),Z5871,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3017,Z6654,Z3017,Z3017⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4336,(R Z7848 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5249,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6094,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3319,(R Z6805 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R Z7117 u64 64),(R u65 Z64 65)⟩,⟨Z1128,Z4618,Z1128,Z1128⟩,⟨(R u104 Z1855 104),Z5549,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u84 Z2661 84),Z6360,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z296 u72 72),Z3856,Z7515,(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),(R Z4816 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2165 106),(R (R Z5702 u60 60) u124 124),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2835,Z6516,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z568 12),(R Z4152 u78 78),(R Z7717 u64 64),(R u12 Z568 12)⟩,⟨Z1440,(R (R (R Z5112 u60 60) u78 78) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z5984,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6683,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z958 u20 20),Z4374,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5422,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6132,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,Z6832,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z7181,(R u1 Z101 1)⟩,⟨Z1164,(R (R Z4711 u60 60) u124 124),Z1164,Z1164⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5589,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2748,(R Z6398 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u103 Z344 103),Z3886,(R Z7577 u64 64),(R u103 Z344 103)⟩,⟨Z1328,(R (R (R Z4846 u60 60) u72 72) u124 124),Z1328,Z1328⟩,⟨(R u106 Z2186 106),(R (R Z5780 u60 60) u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u104 Z2878 104),Z6556,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4194,(R Z7762 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6020,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3206 u94 94),Z6731,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u84 Z1019 84),Z4436,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5445,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6180,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3456,Z6863,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R Z6970 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z1039 84),Z4534,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u103 Z1796 103),Z5499,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2576 49),Z6238,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3767,Z7323,(R u84 Z183 84)⟩,⟨Z1210,(R (R Z4758 u72 72) u78 78),Z1210,Z1210⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5639,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2782,Z6450,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z460 12),(R Z4008 u72 72),Z7646,(R u12 Z460 12)⟩,⟨Z1368,(R Z4899 u72 72),Z1368,Z1368⟩,⟨Z2236,(R (R Z5854 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u106 Z2978 106),(R Z6600 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4251,(R Z7826 u64 64),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1510 29),(R Z5192 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6066,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3300,Z6766,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R Z7021 u64 64),(R u1 Z36 1)⟩,⟨Z1101,Z4587,Z1101,Z1101⟩,⟨Z1838,Z5526,Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z6276,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z258,Z3823,(R Z7394 u64 64),Z258⟩,⟨Z1236,(R Z4799 u72 72),Z1236,Z1236⟩,⟨(R u104 Z2067 104),Z5675,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2817,Z6486,Z2817,Z2817⟩⟩,⟨⟨Z550,(R Z4043 u72 72),Z7683,Z550⟩,⟨Z1407,(R Z5093 u78 78),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z5956,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3038,Z6662,Z3038,Z3038⟩⟩,⟨⟨(R Z906 u20 20),Z4352,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1590 93),Z5279,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2480 80),Z6102,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3327,Z6815,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7136 u64 64),(R u65 Z68 65)⟩,⟨Z1140,(R (R Z4683 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1859,(R (R Z5556 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u84 Z2673 84),Z6368,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z300,Z3868,Z7532,Z300⟩,⟨(R u93 Z1299 93),(R (R (R Z4823 u60 60) u72 72) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2172 106),(R (R Z5706 u60 60) u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2847,Z6528,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z575 12),(R Z4174 u78 78),(R Z7726 u64 64),(R u12 Z575 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5118 u78 78),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),Z5992,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6692,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z4388,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1642 80),(R (R Z5428 u60 60) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2512 113),Z6144,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,Z6841,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,Z7227,(R u65 Z115 65)⟩,⟨Z1172,Z4716,Z1172,Z1172⟩,⟨(R Z1945 u40 40),(R (R Z5595 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2757,Z6408,Z2757,Z2757⟩⟩,⟨⟨Z354,(R (R Z3979 u72 72) u78 78),(R Z7596 u64 64),Z354⟩,⟨Z1336,(R (R (R Z4856 u60 60) u72 72) u124 124),Z1336,Z1336⟩,⟨Z2197,(R (R Z5786 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u104 Z2883 104),Z6564,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z693 u16 16),Z4210,Z7776,(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5160 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6028 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3211,Z6739,Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4458 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1736 u42 42),Z5455,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2529 49),Z6188,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,(R Z6868 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,Z6975,(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),(R (R Z4544 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),Z5505,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2586 49),Z6246,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3794,Z7341,(R u1 Z201 1)⟩,⟨Z1217,(R (R (R (R Z4765 u60 60) u72 72) u78 78) u124 124),Z1217,Z1217⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5645,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2786,Z6458,Z2786,Z2786⟩⟩,⟨⟨(R u106 Z505 106),(R Z4014 u72 72),Z7650,(R u106 Z505 106)⟩,⟨Z1380,(R Z4903 u72 72),Z1380,Z1380⟩,⟨Z2240,(R (R Z5861 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2990,Z6636,Z2990,Z2990⟩⟩,⟨⟨Z830,Z4315,Z7833,Z830⟩,⟨(R u29 Z1556 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6078,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3310,(R Z6778 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7041,(R u1 Z40 1)⟩,⟨Z1114,Z4606,Z1114,Z1114⟩,⟨Z1847,Z5530,Z1847,Z1847⟩,⟨Z2626,Z6288,Z2626,Z2626⟩⟩,⟨⟨Z265,Z3827,Z7502,Z265⟩,⟨(R u84 Z1245 84),(R Z4804 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5679,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u103 Z2821 103),Z6494,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z557,(R Z4122 u78 78),Z7688,Z557⟩,⟨Z1411,(R Z5101 u78 78),Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z5964,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,(R Z6670 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4360 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1594 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),Z6114,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,Z6822,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3645,Z7158,Z87⟩,⟨(R Z1146 u94 94),Z4692,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 Z1863 104),Z5577,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2708 113),Z6380,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3877,(R Z7551 u64 64),(R Z322 u39 39)⟩,⟨Z1311,(R Z4827 u72 72),Z1311,Z1311⟩,⟨(R u106 Z2177 106),(R (R Z5740 u60 60) u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2867,Z6536,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z585 12),(R (R (R Z4179 u60 60) u78 78) u124 124),Z7738,(R u12 Z585 12)⟩,⟨(R u29 Z1471 29),(R Z5125 u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),Z6004,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3180 u64 64),(R Z6700 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4410 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1652 80),Z5434,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2516 113),Z6154,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3393,(R Z6847 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,Z7238,(R u65 Z125 65)⟩,⟨Z1193,(R (R Z4724 u60 60) u124 124),Z1193,Z1193⟩,⟨(R Z1950 u40 40),(R (R Z5605 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2769,Z6416,Z2769,Z2769⟩⟩,⟨⟨(R Z374 u16 16),(R Z3984 u72 72),Z7618,(R Z374 u16 16)⟩,⟨Z1347,(R (R (R Z4865 u60 60) u72 72) u124 124),Z1347,Z1347⟩,⟨Z2211,(R (R Z5804 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2893,Z6574,Z2893,Z2893⟩⟩,⟨⟨(R Z745 u16 16),Z4220,Z7780,(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5164 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z6036,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3235 u64 64),Z6745,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1027 84),Z4470,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u106 Z1753 106),Z5468,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2549 113),Z6198,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,(R Z6877 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,Z6980,(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4556,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5511,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6256,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,Z7347,(R u65 Z227 65)⟩,⟨(R Z1224 u20 20),(R Z4770 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2022 103),Z5649,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2802,Z6470,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z516 12),(R Z4030 u72 72),Z7656,(R u12 Z516 12)⟩,⟨Z1395,(R Z5064 u78 78),Z1395,Z1395⟩,⟨(R u12 Z2251 12),(R (R Z5866 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2999,Z6648,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4326,Z7844,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),Z5229,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6086,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3315 u124 124),Z6799,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R Z7094 u64 64),(R u1 Z44 1)⟩,⟨Z1120,(R (R Z4612 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u104 Z1851 104),Z5542,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2651 u20 20),Z6352,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z283,Z3849,Z7508,Z283⟩,⟨(R u29 Z1261 29),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5697,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2829 103),Z6508,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4134 u78 78),Z7698,(R Z562 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5106 u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2314 109),Z5976,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),Z6678,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z927,Z4366,Z927,Z927⟩,⟨Z1617,(R (R Z5310 u60 60) u124 124),Z1617,Z1617⟩,⟨(R u49 Z2498 49),Z6122,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3351,Z6827,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R Z7171 u64 64),(R u1 Z91 1)⟩,⟨Z1154,(R (R Z4699 u60 60) u124 124),Z1154,Z1154⟩,⟨(R Z1894 u39 39),(R (R Z5581 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2731,Z6388,Z2731,Z2731⟩⟩,⟨⟨Z340,Z3881,(R Z7563 u64 64),Z340⟩,⟨Z1321,(R Z4836 u72 72),Z1321,Z1321⟩,⟨(R u106 Z2182 106),(R (R Z5751 u60 60) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u104 Z2872 104),Z6548,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4184 u78 78),(R Z7753 u64 64),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1475 29),(R Z5133 u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z6012,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3195,(R Z6712 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z988,Z4418,Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5440 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6166 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3451,Z6852,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7247 u64 64),(R u65 Z129 65)⟩,⟨Z1198,Z4730,Z1198,Z1198⟩,⟨(R u104 Z1962 104),Z5615,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2774,Z6428,Z2774,Z2774⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z3993 u72 72),(R Z7629 u64 64),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1354 u94 94),(R Z4874 u72 72),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2223,Z5809,Z2223,Z2223⟩,⟨(R u113 Z2933 113),Z6582,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4240,Z7789,(R u80 Z756 80)⟩,⟨(R u29 Z1502 29),(R Z5182 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z6050,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3260,Z6751,Z3260,Z3260⟩⟩,⟨⟨(R u84 Z1031 84),Z4499,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1761,Z5475,Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z6212,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,(R Z6900 u64 64),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39625 ok39625)
