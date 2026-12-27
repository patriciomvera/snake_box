import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s32510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 15972810800) (lf 57349)) (node (lf 15369281669) (lf 12885450816) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276495052932) (lf 864790089602433076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12987084341976450662480) (lf 1130531062167699512) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 13356032135) (lf 3408215) (lf 8707836070477622345764) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 8264852999531353325596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128656485138570) (lf 1135017065582280776) (lf 128656485138570) (lf 128656485138570)) (node (lf 7986864231) (lf 107761266884616) (lf 7986864231) (lf 7986864231))) (node (node (lf 5436219405) (lf 3244417) (lf 9002947965552190685254) (lf 5436219405)) (node (lf 135802102669491) (lf 8264916051025648255006) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 698139315632504846) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15906709713) (lf 127552744914956) (lf 15906709713) (lf 15906709713))) (node (node (lf 12416376969) (lf 94563235029036) (lf 12416376969) (lf 12416376969)) (node (lf 12953559197) (lf 7379562415175108132908) (lf 12953559197) (lf 12953559197)) (node (lf 14564368585) (lf 13959299099) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345131196) (lf 7674674275065304383502) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1204363) (lf 3178801) (lf 127556503011396) (lf 1204363)) (node (lf 127005338427527) (lf 5235114051) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166964805) (lf 8265105214304626065460) (lf 48933166964805) (lf 48933166964805)) (node (lf 827459) (lf 1130522267014070342) (lf 827459) (lf 827459))) (node (node (lf 11476770955) (lf 3490145) (lf 1062950674377408560) (lf 11476770955)) (node (lf 1071961176664227982) (lf 7822203199355556839452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806735) (lf 14362001484) (lf 61028331806735) (lf 61028331806735)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465171) (lf 85767007789084) (lf 9445777915210640457808) (lf 29139004465171)) (node (lf 35737953558581) (lf 864777994974527518) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1130517865209397262) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 9445480640251838119948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221203) (lf 107214061289518) (lf 221203) (lf 221203)) (node (lf 516143) (lf 1008900880974069804) (lf 516143) (lf 516143)) (node (lf 2056415) (lf 16510050422) (lf 2056415) (lf 2056415)) (node (lf 17249050817) (lf 135249863294996) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 129756331606096) (lf 4630814725)) (node (lf 127555698213000) (lf 639043) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933703852041) (lf 1135007169977614390) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925315) (lf 1130533263338471512) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3244397) (lf 1062968266563715120) (lf 95118293049477)) (node (lf 31339638579221) (lf 7822284264148849655836) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465229) (lf 1130481580922486792) (lf 5436465229) (lf 5436465229)) (node (lf 15906726059) (lf 9445669789237164769288) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408773) (lf 810734798842003486) (lf 14295408773) (lf 14295408773)) (node (lf 516139) (lf 10603823134) (lf 516139) (lf 516139)) (node (lf 135804250415303) (lf 936833944576983060) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980628) (lf 9445624755439914237964) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 990895282651873420) (lf 98966985883700) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664705568816) (lf 7822239238048180518958) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8389369933) (lf 1071946881670430756) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 118757322850326) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 134156257230956) (lf 4764803079)) (node (lf 33538393350181) (lf 1135024762163740739) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906181) (lf 12885524544) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 78074452492296) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911371) (lf 3187075) (lf 7969885260326791331908) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 10469621788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 698136016963354636) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 666609713886167052) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 13087522846) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 95669054717996) (lf 2056363) (lf 2056363)) (node (lf 53332287348821) (lf 1130537656955863062) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 114358739402766) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 352291) (lf 1008913531129298998) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 954858784151928878) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 108862053597232) (lf 778327) (lf 778327)) (node (lf 3293463) (lf 11140464678) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 107764488110136) (lf 286739)) (node (lf 1368103) (lf 109962102145096) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 9298023803242437673012) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 141302345490641) (lf 891820488761327684) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1188989884648439812) (lf 3211609) (lf 1107976775717486630) (lf 1188989884648439812)) (node (lf 26941189316623) (lf 6641602571436743295004) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 123158724870216) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 127552476479496) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023082331226124) (lf 878288799225069596) (lf 9076770970644182138950) (lf 1225023082331226124)) (node (lf 135802102669479) (lf 783713201815928862) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 16845488142) (lf 134704738771141) (lf 134704738771141)) (node (lf 130857723298000) (lf 135249326424076) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14563844233) (lf 11543085091) (lf 14563844233) (lf 14563844233)) (node (lf 16980091061) (lf 8265006130714777223212) (lf 16980091061) (lf 16980091061)) (node (lf 761939) (lf 14496784472) (lf 761939) (lf 761939)) (node (lf 8658018415) (lf 9445669792535699652622) (lf 8658018415) (lf 8658018415)))) (node (node (node (lf 1597587) (lf 3424565) (lf 135253084520516) (lf 1597587)) (node (lf 15637733541) (lf 123156241842252) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874311) (lf 7379562420672666271798) (lf 57729796874311) (lf 57729796874311)) (node (lf 876611) (lf 1130534361642156102) (lf 876611) (lf 876611))) (node (node (lf 13624500363) (lf 3195235) (lf 972885277557686320) (lf 13624500363)) (node (lf 4362477613) (lf 6715425576528734748700) (lf 4362477613) (lf 4362477613)) (node (lf 61029271330887) (lf 14227767374) (lf 61029271330887) (lf 61029271330887)) (node (lf 197919140266056) (lf 8707745983091911983112) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 46731190509573) (lf 954848888547205148) (lf 8781713147352444665944) (lf 46731190509573)) (node (lf 12416639157) (lf 105563719991326) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254295) (lf 1130533258372415502) (lf 65426915254295) (lf 65426915254295)) (node (lf 64329148440629) (lf 1098955282677366796) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1269899) (lf 11677319203) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 9298113870836938735660) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 17181925504) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 7674728321559367811092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 140751448047696) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 138551552344142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 117659958689846) (lf 114912455614661) (lf 114912455614661)) (node (lf 8929278100447367282850) (lf 1130538760896692312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 94568470126730) (lf 3260783) (lf 1099005860212703280) (lf 94568470126730)) (node (lf 64325255864341) (lf 9298023790048298139676) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 1130494775062216712) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792429645) (lf 9076842994153359736840) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136348821) (lf 900806791725080606) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 10603839518) (lf 1564861) (lf 1564861)) (node (lf 118211661586583) (lf 1130537656821645332) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298262528114529304756) (lf 9002983962463372509196) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960965571011592206) (lf 1008913530995081268) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231151800) (lf 7379562416274619760686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980386013) (lf 1130511269750145062) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 972859988790083606) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3539277) (lf 140753461313646) (lf 2617434119)) (node (lf 59926403915789) (lf 1135030262339436640) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 1008911876090347584) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 9445372551661757775880) (lf 16443613413) (lf 16443613413))) (node (node (lf 95667109314694) (lf 3416479) (lf 7969930296323065118788) (lf 95667109314694)) (node (lf 1499191) (lf 9298113862040845713436) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1130493675819008012) (lf 1744981) (lf 1744981)) (node (lf 7449731119) (lf 82472767504396) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282159239) (lf 783720904101576748) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 810742496161595436) (lf 4362575925) (lf 4362575925)) (node (lf 12691792317210438565960) (lf 16845668388) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056435) (lf 130851414065166) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 13087719478) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 1008901980485697582) (lf 46734412128261) (lf 46734412128261)) (node (lf 778271) (lf 118757658394672) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 114360350015526) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 129754720993336) (lf 1138821)) (node (lf 10847144912192639614982) (lf 109956397858883) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023044231) (lf 954862082686812212) (lf 127008023044231) (lf 127008023044231)) (node (lf 141302345441489) (lf 972885282054144068) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13490004101) (lf 3440987) (lf 7969930279830390702118) (lf 13490004101)) (node (lf 91276186993368266130636814) (lf 7822194192156302082076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827885064449117683724) (lf 123151745400908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257863) (lf 140746616209416) (lf 15638257863) (lf 15638257863))) (node (node (lf 82814444134824463330082835) (lf 783715955829489692) (lf 9445777909713082318918) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 6715425577628246376478) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 1130494775464869902) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 7305649320498383061004) (lf 7986913395) (lf 7986913395))) (node (node (lf 118757323341960) (lf 1135001672419401772) (lf 118757323341960) (lf 118757323341960)) (node (lf 1564735) (lf 900814488709169196) (lf 1564735) (lf 1564735)) (node (lf 12765570287955020955674) (lf 15838961772) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1720439936224313406) (lf 101165002326036) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 127556637229126) (lf 1409359877)) (node (lf 12416491657) (lf 622659) (lf 12416491657) (lf 12416491657)) (node (lf 57729259986953) (lf 7896071254737473241142) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 1130522267685158992) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3178857) (lf 972886377069330480) (lf 42333143932939)) (node (lf 12282405043) (lf 8264952078723155656732) (lf 12282405043) (lf 12282405043)) (node (lf 100948774286038799349235726) (lf 16912449614) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1908965) (lf 8560181037701221892104) (lf 1908965) (lf 1908965))) (node (node (lf 10537312403) (lf 1008913529384468508) (lf 10537312403) (lf 10537312403)) (node (lf 1515703) (lf 7822320294045380313118) (lf 1515703) (lf 1515703)) (node (lf 52232641372183) (lf 1130493676355878932) (lf 52232641372183) (lf 52232641372183)) (node (lf 13724904574675183108148) (lf 7674728317161321299980) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478164998020038606868) (lf 1135002774548742190) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864796144030826654) (lf 9298167914032467279916) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810525) (lf 1130504672546062372) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 8560226080294565445652) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 134154915053656) (lf 13221601413)) (node (lf 11745452171) (lf 14228414548) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 900825483825446976) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258181) (lf 1130534364192292972) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080497675) (lf 3482023) (lf 1153056753127964720) (lf 2080497675)) (node (lf 134702322573477) (lf 954848888547278876) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396644407632502292552) (lf 1130512367248523272) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980484331) (lf 6051171644292049518604) (lf 16980484331) (lf 16980484331))) (node (node (lf 47830836371475) (lf 107212987531294) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056381) (lf 123155906297886) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 1130504671606538262) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 82472901722126) (lf 7986798679) (lf 7986798679))) (node (node (lf 855771350710796430) (lf 13087703092) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441906360) (lf 7896071250339426730030) (lf 140750441906360) (lf 140750441906360)) (node (lf 16980353181) (lf 1130517866820010022) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 101166076067876) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 7969741127546529169444) (lf 10134560903)) (node (lf 95119232770189) (lf 16913031292) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 116561118134336) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 7674512142180183867400) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739465) (lf 3539325) (lf 9002947964452679057476) (lf 1006739465)) (node (lf 65424767508503) (lf 138548935098396) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 1130517865075179532) (lf 64327403610181) (lf 64327403610181)) (node (lf 131407344877742) (lf 90169349013516) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 864785690951942188) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 98967589650476) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509781) (lf 2056240) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020102025498824900700) (lf 7969741115451901263886) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10773348927599370608674) (lf 105564055650368) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 9298113871936450363438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 130852286480432) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 140748629475366) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 140749837434936) (lf 1138823)) (node (lf 12282290311) (lf 13422362691) (lf 12282290311) (lf 12282290311)) (node (lf 8486466154191170060422) (lf 1135006070465986612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564942032) (lf 1130537660042870852) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5033287691) (lf 3318163) (lf 9076897053841562697766) (lf 5033287691)) (node (lf 855780147877691534) (lf 9297933718055750565916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523139655) (lf 1008922871206674508) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911015) (lf 972852292208689160) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 878307490923020316) (lf 8781623070961850581072) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 98966650126366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 1130511268139532302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 7231871351402665394188) (lf 16443662515) (lf 16443662515))) (node (node (lf 118759605043336) (lf 864786796906020910) (lf 118759605043336) (lf 118759605043336)) (node (lf 532543) (lf 1008900880974053420) (lf 532543) (lf 532543)) (node (lf 2056413) (lf 16375513115) (lf 2056413) (lf 2056413)) (node (lf 8657838145) (lf 118757188632596) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 135253218738246) (lf 2483134469)) (node (lf 101166211170440) (lf 116553870327875) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745221) (lf 8265042165009354391606) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 1130534362313244752) (lf 1990887) (lf 1990887))) (node (node (lf 5167751181) (lf 3309929) (lf 1062963868517138480) (lf 5167751181)) (node (lf 16308953267) (lf 9297978754052024352796) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644899552838074382) (lf 123159664394326) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976939) (lf 7969930263337716285448) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537312389) (lf 1134992876326379548) (lf 10537312389) (lf 10537312389)) (node (lf 1581241) (lf 86866653708318) (lf 1581241) (lf 1581241)) (node (lf 103367511432038939215151126) (lf 1130504671472320532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 7674737324360576057356) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121506572181645) (lf 900818892459933748) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568176) (lf 7822230230848925761582) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321693) (lf 1130512369127571492) (lf 6510321693) (lf 6510321693)) (node (lf 3391749) (lf 101165136543766) (lf 3391749) (lf 3391749)))) (node (node (node (lf 1105927) (lf 3375433) (lf 130857453863016) (lf 1105927)) (node (lf 1417261) (lf 1008923977362178134) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 105558351380544) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 76974940848136) (lf 7315693605) (lf 7315693605))) (node (node (lf 5301854223) (lf 3252619) (lf 8707836081472738623544) (lf 5301854223)) (node (lf 134702859460757) (lf 1134992876326453276) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 1130533257969762312) (lf 5839167571) (lf 5839167571)) (node (lf 15906676909) (lf 8707502790911056789516) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256632915856606773254) (lf 954849988058832926) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056383) (lf 7379481350381815316524) (lf 2056383) (lf 2056383)) (node (lf 9076770979996205891734) (lf 1130522263792844822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 9529851918) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8191210140077751713934) (lf 900827140072210486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 900815588086579246) (lf 680003) (lf 680003)) (node (lf 6510338127) (lf 1130537658029604902) (lf 6510338127) (lf 6510338127)) (node (lf 3277077) (lf 129753378816036) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 7305793448880598712356) (lf 11208351879)) (node (lf 846771849111306380) (lf 7379409283991684235292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996939) (lf 123158187999296) (lf 5167996939) (lf 5167996939)) (node (lf 7449944167) (lf 90169080578056) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435940873) (lf 3441023) (lf 8781623064364780814404) (lf 5435940873)) (node (lf 65424633159703) (lf 7379472335485979164702) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 1130533258238197772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248936169) (lf 107761535320076) (lf 17248936169) (lf 17248936169))) (node (node (lf 7896026205551422750854) (lf 94568939356204) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 7822239236948668891180) (lf 8389107757) (lf 8389107757)) (node (lf 15101272279) (lf 16845930564) (lf 15101272279) (lf 15101272279)) (node (lf 14020088509751603462204) (lf 936826793187737614) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11611185285) (lf 1008911880586788928) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276696404162) (lf 9298167915131978907694) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 106390194929471084095537232) (lf 1130511270958104632) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3490079) (lf 13959299120) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 16375513136) (lf 155655)) (node (lf 99517413499013) (lf 13087801408) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 864790089736650804) (lf 1630279) (lf 1630279)) (node (lf 12987084341976316444752) (lf 1130534360702631992) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 7305658333200028598407) (lf 3424599) (lf 8781623046772594769956) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 86871887822876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 42336231399437) (lf 116561655005256) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927751) (lf 108860778528776) (lf 7449927751) (lf 7449927751))) (node (node (lf 5436219401) (lf 1335363) (lf 9076734941847163109446) (lf 5436219401)) (node (lf 105015777091751) (lf 94568603549726) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400518164) (lf 698140415144149006) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17248919761) (lf 129751768203276) (lf 17248919761) (lf 17248919761))) (node (node (lf 14563860617) (lf 954857684640227372) (lf 14563860617) (lf 14563860617)) (node (lf 16980123837) (lf 864785691690139692) (lf 16980123837) (lf 16980123837)) (node (lf 15101272265) (lf 13959913552) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513900345000124) (lf 7674728318260832927758) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335435) (lf 3244337) (lf 129755526299716) (lf 1335435)) (node (lf 8486322024707295297670) (lf 13086867532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 117659824472116) (lf 57729259987013) (lf 57729259987013)) (node (lf 827427) (lf 1130531063107223622) (lf 827427) (lf 827427))) (node (node (lf 13624254603) (lf 3514795) (lf 1098979471933243440) (lf 13624254603)) (node (lf 35737416622125) (lf 7895990175650529263644) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197556295) (lf 15033172044) (lf 61028197556295) (lf 61028197556295)) (node (lf 197919140266084) (lf 7674728314962298044424) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 46731190509587) (lf 107212853313564) (lf 9076870055333542608976) (lf 46731190509587)) (node (lf 171527639580724) (lf 864777995108745246) (lf 171527639580724) (lf 171527639580724)) (node (lf 65426915254355) (lf 972862741193359374) (lf 65426915254355) (lf 65426915254355)) (node (lf 2007157) (lf 891789696731316236) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 954858784151683107) (lf 1286299) (lf 1286299)) (node (lf 516127) (lf 11543363628) (lf 516127) (lf 516127)) (node (lf 1826971) (lf 16846340214) (lf 1826971) (lf 1826971)) (node (lf 141304224555201) (lf 140747421515796) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 78582687194285503361908741) (lf 3506497) (lf 130855843250256) (lf 78582687194285503361908741)) (node (lf 127555698196616) (lf 1597518) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729796874249) (lf 12214452278) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 1071975468972752984) (lf 1925283) (lf 1925283))) (node (node (lf 774704907278172292) (lf 3162479) (lf 1071975465952673840) (lf 774704907278172292)) (node (lf 29140480991253) (lf 7896071240443822080028) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412361) (lf 10402988040) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224444023324234301610) (lf 8560262102494514708488) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295670933) (lf 819741998096760862) (lf 14295670933) (lf 14295670933)) (node (lf 516123) (lf 1134993975838081054) (lf 516123) (lf 516123)) (node (lf 119311441649815) (lf 1130517865612050452) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980596) (lf 7969930265536739541004) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 8117414155484147122316) (lf 98961281540148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806492703664571351088) (lf 8264961095818015064110) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 6241755165) (lf 1130534359360454692) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 127553416003606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3440973) (lf 135255768875116) (lf 1543626759)) (node (lf 26941055082509) (lf 15033720928) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 1135012667535753280) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 6789041405042750504968) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 3219847) (lf 8560181070686570725444) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 1134992876326469660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 1130485979237498892) (lf 16309215443) (lf 16309215443)) (node (lf 7449960527) (lf 7231790286609372577804) (lf 7449960527) (lf 7449960527))) (node (node (lf 10671546503) (lf 1134996726899245086) (lf 10671546503) (lf 10671546503)) (node (lf 2056347) (lf 6715425585324827770924) (lf 2056347) (lf 2056347)) (node (lf 48934106603593) (lf 1130538756467507222) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805122822326) (lf 118756785979406) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 417827) (lf 12214255651) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 1008901980485681198) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 138001997414448) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 101166210285606) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 108863999754296) (lf 548883)) (node (lf 10846928735012479320070) (lf 109956263641155) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 7896107282434980642868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961617) (lf 1130512371275055172) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1122439) (lf 3277145) (lf 7969822193439333613606) (lf 1122439)) (node (lf 61026184060967) (lf 7084324429206577840156) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 138551887888456) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 129751499767816) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023082331226120) (lf 774708756574732316) (lf 9445705852119044259910) (lf 1225023082331226120)) (node (lf 135802102669463) (lf 7895990176750040891422) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 738675560569667598) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753462198480) (lf 140746884644876) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14564139157) (lf 11544059948) (lf 14564139157) (lf 14564139157)) (node (lf 12684992669) (lf 105564659515436) (lf 12684992669) (lf 12684992669)) (node (lf 761931) (lf 16846094424) (lf 761931) (lf 761931)) (node (lf 1720445434319454302) (lf 9076870019049658892302) (lf 1720445434319454302) (lf 1720445434319454302)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 140750642741316) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 123151745384515) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 864791189114060854) (lf 44535120453641) (lf 44535120453641)) (node (lf 106994141370981130044981282) (lf 1130537660177088582) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 1044942872669356080) (lf 7453250302387237781643)) (node (lf 1369129474381430828) (lf 7379508363183486566428) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 52232104501263) (lf 1008923970718318670) (lf 52232104501263) (lf 52232104501263)) (node (lf 197919140249672) (lf 9002893888271801679880) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 46732801187861) (lf 954870333855924252) (lf 9445795934007196483672) (lf 46732801187861)) (node (lf 12416639157) (lf 9298023791147809767454) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 1071941932995690510) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329300565) (lf 7231952416195958210572) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1286173) (lf 11678277678) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 8265105209906579554348) (lf 12819292335) (lf 12819292335)) (node (lf 2056395) (lf 1130494776941264932) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 8560172037099036901396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 127557845188696) (lf 13221568645)) (node (lf 11745468587) (lf 963886874261880899) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 123157516910646) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876069) (lf 1130533264412213352) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 3285391) (lf 1108016358136594480) (lf 774704907278172292)) (node (lf 64324987297813) (lf 900805692616146972) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 137997836484616) (lf 5436448841) (lf 5436448841)) (node (lf 68726792233005) (lf 9445777875628221857800) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230220957683957892) (lf 900827138461597726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 116558836432926) (lf 1548467) (lf 1548467)) (node (lf 135804116164759) (lf 1130538756333289492) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041811574325428) (lf 9445705820233207054348) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10551960982613777399830) (lf 12080021539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231151800) (lf 864786791067549742) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101304989) (lf 891803996086911014) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 9076897045045469675542) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 135256305746036) (lf 4764917767)) (node (lf 90671650296583557193433100) (lf 1135030259721961539) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560226109437932765320) (lf 12885540928) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 81372987424776) (lf 15906676933) (lf 15906676933))) (node (node (lf 95668115988618) (lf 3441021) (lf 8560226106682844512324) (lf 95668115988618)) (node (lf 31339772796967) (lf 8265105201110486532124) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369477) (lf 137998104920076) (lf 48933972369477) (lf 48933972369477)) (node (lf 13503516619794991923246) (lf 675616913140924428) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429642887) (lf 810742501865848876) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 7822230229749414133804) (lf 4362575917) (lf 4362575917)) (node (lf 1549291054346977364) (lf 11141341222) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056427) (lf 134149948997646) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 105564055633984) (lf 1466531) (lf 1466531)) (node (lf 55530505150469) (lf 11677581358) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101321431) (lf 138003205521456) (lf 15101321431) (lf 15101321431)) (node (lf 3473693) (lf 130853024677926) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 130854232637496) (lf 1204357)) (node (lf 12282355879) (lf 109964249645128) (lf 12282355879) (lf 12282355879)) (node (lf 1035945575462789314) (lf 963869282075770932) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9445746397716005191888) (lf 1130522266879852612) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1646729) (lf 3473755) (lf 8707836071577133973542) (lf 1646729)) (node (lf 91277957943850287122169870) (lf 7895981168451274506268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 639052) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 8707601867903835865096) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 878297595318222876) (lf 9076897071433748742214) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 7379508364282998194206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 85221681004558) (lf 134704470204565) (lf 134704470204565)) (node (lf 13651122103080490516530) (lf 7969732107153134878732) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118759605059732) (lf 1135014320024813612) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362592311) (lf 109962706092076) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 16846258284) (lf 1827037) (lf 1827037)) (node (lf 2105473) (lf 107762072190996) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 129755660517446) (lf 2483101701)) (node (lf 15637880997) (lf 1597516) (lf 15637880997) (lf 15637880997)) (node (lf 48933703852101) (lf 8265006136212335362102) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876163) (lf 1130531063778312272) (lf 1876163) (lf 1876163))) (node (node (lf 5167489029) (lf 3211625) (lf 1044943972181000240) (lf 5167489029)) (node (lf 12148170899) (lf 98966515908636) (lf 12148170899) (lf 12148170899)) (node (lf 100949364581849158054887438) (lf 117661971955796) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15638241481) (lf 9002902895471056437256) (lf 15638241481) (lf 15638241481))) (node (node (lf 12147925139) (lf 10940022812) (lf 12147925139) (lf 12147925139)) (node (lf 12953526453) (lf 8265042151815214858270) (lf 12953526453) (lf 12953526453)) (node (lf 65426780905495) (lf 1130494775867523092) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 7969876222341210996748) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020038606860) (lf 1135002771931029550) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 138550008840236) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 882795697320525860) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 90170020102166) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 135254426697816) (lf 11074183301)) (node (lf 15772016811) (lf 14227767363) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 7896107289032050409536) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258149) (lf 1130537662727225452) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154239499) (lf 3359091) (lf 7969876246530466807864) (lf 3154239499)) (node (lf 101716973625493) (lf 963856087936237596) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 1130517864806744072) (lf 15101206729) (lf 15101206729)) (node (lf 15906726061) (lf 7231763265011608305676) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832446984211) (lf 89620801503262) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564851) (lf 9298167906335885885470) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571270) (lf 1130511268676403222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 9076473702282449567758) (lf 7986667575) (lf 7986667575))) (node (node (lf 999886538786652302) (lf 1135006073083625524) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 565315) (lf 8265006131814288850990) (lf 565315) (lf 565315)) (node (lf 1135030266232471708) (lf 1130522264866586662) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3457297) (lf 107763145932836) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 828752495148138532) (lf 11208302727)) (node (lf 130303739125901) (lf 6346391615862070296604) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 9298113881832055013440) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 8559955857719852957704) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288457229) (lf 3359103) (lf 9445669822222513602628) (lf 3288457229)) (node (lf 30239992635415) (lf 6420241643651337650206) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 972862741059141644) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040960233) (lf 91268860657676) (lf 16040960233) (lf 16040960233))) (node (node (lf 118209782145171) (lf 900814494413422636) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 9297969755648862617644) (lf 4094074909) (lf 4094074909)) (node (lf 119311441764553) (lf 16845832248) (lf 119311441764553) (lf 119311441764553)) (node (lf 14020102025498824900668) (lf 9076545759876487626766) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10773348923200854310916) (lf 107215269249088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 8265105211006091182126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 70925010329689) (lf 138004682096688) (lf 70925010329689) (lf 70925010329689)) (node (lf 3408159) (lf 12348489776) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 108864805060676) (lf 1204359)) (node (lf 15503646887) (lf 13423370312) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575395639430) (lf 963869282075787316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153045214564909264) (lf 1130538759554515012) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 5033517067) (lf 3375457) (lf 882806686598234160) (lf 5033517067)) (node (lf 1071961176664260774) (lf 6641611578635998052380) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806795) (lf 14227767372) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577781959) (lf 1044909887320358920) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 900805692213452828) (lf 9445705857616602398800) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8264961087021922041886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9002984002601856041108) (lf 891797947900542990) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880275) (lf 7305658327697637818380) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 900815593925050414) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 11543347244) (lf 4228309023) (lf 4228309023)) (node (lf 1810587) (lf 16375832692) (lf 1810587) (lf 1810587)) (node (lf 70926889394241) (lf 127553281785876) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 140750776959046) (lf 4630618117)) (node (lf 127555698213028) (lf 117660831105102) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933166948361) (lf 109963377180726) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 1130537660848177232) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932933) (lf 3342697) (lf 1107999865461932080) (lf 42333143932933)) (node (lf 16308920467) (lf 7379562406379015110684) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 138552827412566) (lf 1712209) (lf 1712209)) (node (lf 7449960523) (lf 8560226073697495678984) (lf 7449960523) (lf 7449960523))) (node (node (lf 12147990677) (lf 1135014318951071772) (lf 12147990677) (lf 12147990677)) (node (lf 516157) (lf 954849988058906654) (lf 516157) (lf 516157)) (node (lf 103367511432038389123694614) (lf 882790749048438804) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461493) (lf 7969885229540465754124) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 846763051944411276) (lf 900818886352986164) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96718788228421268288241712) (lf 8264952088618760306734) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6241820749) (lf 1130522264732368932) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 107762206408726) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 134155988795496) (lf 1006706695)) (node (lf 26941055131685) (lf 14362632278) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013061) (lf 954868679756578880) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564549) (lf 630578717843881992) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301985295) (lf 3277175) (lf 8781623057767711047736) (lf 5301985295)) (node (lf 134702322458773) (lf 954848888547295260) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933395) (lf 1130534357481406472) (lf 5704933395) (lf 5704933395)) (node (lf 16980484269) (lf 9002650696090946486284) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256777044238822162438) (lf 1008913529518686238) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 783720898397323308) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061472918) (lf 1130531059885998102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259798) (lf 101164599672846) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1335331) (lf 100066497511478) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 7896107279136445759534) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 1130538757541249062) (lf 794719) (lf 794719)) (node (lf 3211543) (lf 134151425392676) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 7969876235535350530084) (lf 13355835527)) (node (lf 1062952877763674276) (lf 711654508132024348) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302214667) (lf 138551351017536) (lf 5302214667) (lf 5302214667)) (node (lf 7986815079) (lf 91268592222216) (lf 7986815079) (lf 7986815079))) (node (node (lf 5436219407) (lf 3473791) (lf 9445705851019532632132) (lf 5436219407)) (node (lf 93694038668630720082395158) (lf 774706002426953758) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 1130534357749841932) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040927441) (lf 108861046964236) (lf 16040927441) (lf 16040927441))) (node (node (lf 10134659209) (lf 94563100811308) (lf 10134659209) (lf 10134659209)) (node (lf 8389107741) (lf 8264961094718503436332) (lf 8389107741) (lf 8389107741)) (node (lf 14564384969) (lf 13288128539) (lf 14564384969) (lf 14564384969)) (node (lf 141304224719085) (lf 972855590743572494) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15369347237) (lf 1008911876090257472) (lf 15369347237) (lf 15369347237)) (node (lf 954873085387358340) (lf 138550143057966) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 12986944728738600517712) (lf 1130512370469748792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522847) (lf 14496235568) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286727) (lf 3309861) (lf 16509747248) (lf 286727)) (node (lf 125906229502117) (lf 1135012667535679552) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 8265006135112823734324) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025179345) (lf 1130537659237564472) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1122313) (lf 3473751) (lf 9445705833427346587684) (lf 1122313)) (node (lf 1433647) (lf 9297870667660967264284) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 117661166649416) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 114358336749576) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225005487863463944) (lf 734173611149213724) (lf 9445669823322025230406) (lf 1225005487863463944)) (node (lf 135802505339063) (lf 9297933719155262193694) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470319301) (lf 1130485979371716622) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248886993) (lf 130851279847436) (lf 17248886993) (lf 17248886993))) (node (node (lf 14564139159) (lf 1008900885470511148) (lf 14564139159) (lf 14564139159)) (node (lf 12685058221) (lf 7822284272944942678060) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905638600) (lf 16846028880) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9445872513899808129212) (lf 7969930266636251168782) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597579) (lf 3375413) (lf 130855037943876) (lf 1597579)) (node (lf 12416508069) (lf 116553870311491) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 123157382692916) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 1130533262130511942) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3539297) (lf 891820483057057840) (lf 11476787339)) (node (lf 3288719405) (lf 95667980976156) (lf 3288719405) (lf 3288719405)) (node (lf 43435743043599) (lf 16912449612) (lf 43435743043599) (lf 43435743043599)) (node (lf 1621353597059760200) (lf 7969876220142187741192) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46732801122323) (lf 89620667285532) (lf 9076843038133824847960) (lf 46732801122323)) (node (lf 171528109367348) (lf 7896071241543333707806) (lf 171528109367348) (lf 171528109367348)) (node (lf 65426915254343) (lf 1130522263255973902) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329415253) (lf 936825693676109836) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302683) (lf 954858784151855150) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 7896161321232462676012) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 17180917787) (lf 1728715) (lf 1728715)) (node (lf 17248821441) (lf 1098959680723877908) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 134154378182736) (lf 9463472261)) (node (lf 1400875) (lf 138549404860494) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 116560447045686) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 1130534362850115672) (lf 1990851) (lf 1990851))) (node (node (lf 85771370446980) (lf 3211631) (lf 1098997064119550000) (lf 85771370446980)) (node (lf 31339638464533) (lf 8265006121918684200988) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465225) (lf 16845438984) (lf 5436465225) (lf 5436465225)) (node (lf 1941613) (lf 9076770936559321677832) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 864777994370547742) (lf 99516339626117) (lf 99516339626117)) (node (lf 352283) (lf 963857187447881758) (lf 352283) (lf 352283)) (node (lf 135804250415255) (lf 1130522263658627092) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513849524) (lf 8707800028486463782924) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1302559) (lf 954862082686738484) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 100067235512366) (lf 141300197744825) (lf 141300197744825)) (node (lf 8389369885) (lf 1130537657895387172) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 134150485868566) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 140753327095916) (lf 2617368583)) (node (lf 59926672416805) (lf 15033172035) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 954868679756595264) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 7969633025762309292040) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206178758790) (lf 3375485) (lf 9002902928456405270596) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 8265096193911231774748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 10403020812) (lf 14430134419) (lf 14430134419)) (node (lf 7449960495) (lf 7305577262904345001996) (lf 7449960495) (lf 7449960495))) (node (node (lf 12282224791) (lf 1134993975838007326) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 7084360466799689891884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287348809) (lf 11006148635) (lf 53332287348809) (lf 53332287348809)) (node (lf 1112522164304265398) (lf 127552879132686) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 11677564974) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 114359611818032) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 107763280150566) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 114361557975096) (lf 77978150488493595035746308)) (node (lf 10847144912193109418018) (lf 109964249628744) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 8265042163909842763828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345474265) (lf 936856485035114564) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13490004103) (lf 3359067) (lf 7674728331454972461094) (lf 13490004103)) (node (lf 61026184060943) (lf 7379472334386467536924) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 116553870327884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 134149546344456) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023082331209736) (lf 774704902311346204) (lf 9003056051943247773766) (lf 1225023082331209736)) (node (lf 135801968418983) (lf 8264925058224903012382) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771093) (lf 1130493675953225742) (lf 134704738771093) (lf 134704738771093)) (node (lf 140753462165712) (lf 6125057699778824273932) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14564139145) (lf 11543273516) (lf 14564139145) (lf 14564139145)) (node (lf 16980091053) (lf 9298023798844391161900) (lf 16980091053) (lf 16980091053)) (node (lf 778315) (lf 15570526312) (lf 778315) (lf 778315)) (node (lf 1720445434319323198) (lf 91269397528596) (lf 1720445434319323198) (lf 1720445434319323198)))) (node (node (node (lf 1089541) (lf 3178809) (lf 114362497499206) (lf 1089541)) (node (lf 15637880999) (lf 123158389325900) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745223) (lf 864791189248278582) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 1130538759688732742) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3309923) (lf 1098986069003108400) (lf 1155085)) (node (lf 1466419) (lf 810733700068573212) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 14362001486) (lf 61028197523471) (lf 61028197523471)) (node (lf 15638257865) (lf 7674737322161552801800) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182981046450943836164) (lf 963856087935901724) (lf 9445804941206451241048) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 900806791993557022) (lf 12953526455) (lf 12953526455)) (node (lf 47834326425623) (lf 1130534357884059662) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329300533) (lf 7305739392490930634764) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478020865789331144716) (lf 11677491246) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292319) (lf 117659287601196) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 90170355744804) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 129756868477016) (lf 10000375941)) (node (lf 11611234443) (lf 1008922871206674499) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 138550679928886) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726437) (lf 1130534363923857512) (lf 7315726437) (lf 7315726437))) (node (node (lf 94568470126724) (lf 3309935) (lf 1108019656671526960) (lf 94568470126724)) (node (lf 93091568025198314593337364) (lf 109961632350236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 1130504670667014152) (lf 6510223437) (lf 6510223437)) (node (lf 13429788191944845590572) (lf 9003074032256896827400) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1237015) (lf 89620801486878) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 8265105202209998159902) (lf 1548459) (lf 1548459)) (node (lf 135804653068487) (lf 16845553686) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 9445795892225754628108) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 12080930868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441922748) (lf 864786791201767470) (lf 140750441922748) (lf 140750441922748)) (node (lf 16980353237) (lf 1130512369261789222) (lf 16980353237) (lf 16980353237)) (node (lf 3457291) (lf 91270471270436) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 140753863966836) (lf 4765048839)) (node (lf 90673421238059478307651620) (lf 16912769148) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560262138234951729288) (lf 1135012667535769664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 7231790284410349322248) (lf 15906676901) (lf 15906676901))) (node (node (lf 95668115988614) (lf 3473789) (lf 8707800059272789360708) (lf 95668115988614)) (node (lf 31339772698647) (lf 117658213859356) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369429) (lf 1130511268005314572) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040943791) (lf 7231799293808627335180) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429905047) (lf 878300894926897196) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 7896017206044386557996) (lf 4362575901) (lf 4362575901)) (node (lf 1549287205854937160) (lf 16845684774) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2072701) (lf 135249460641806) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 105558217089088) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 1135002771931119662) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321375) (lf 138004279394352) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 134151559610406) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 134152767569976) (lf 1335429)) (node (lf 11745419399) (lf 963880284506996808) (lf 11745419399) (lf 11745419399)) (node (lf 963880284776317062) (lf 1008905279020564532) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1013431976714764496) (lf 1130533261996294212) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1138699) (lf 3490139) (lf 8781623047872106397734) (lf 1138699)) (node (lf 96218744414351) (lf 8264916049926136627228) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 138546787237964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577847527) (lf 828737101985349640) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 8560262142076933308496) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 810734799445983262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 828747553117241358) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 8560027917512914272268) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684649324680) (lf 810743601377476654) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592303) (lf 94563235102764) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 15973179502) (lf 1810643) (lf 1810643)) (node (lf 8658067553) (lf 108861583835156) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 130855172161606) (lf 4630585349)) (node (lf 15637717129) (lf 138546787221571) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 105565330604086) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 1130533262801600592) (lf 1876131) (lf 1876131))) (node (node (lf 3020136461) (lf 3228009) (lf 1107994367903711280) (lf 3020136461)) (node (lf 16308936883) (lf 8264961085922410414108) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 123159530176596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1908937) (lf 9076689871766028861448) (lf 1908937) (lf 1908937))) (node (node (lf 14295408787) (lf 10469531676) (lf 14295408787) (lf 14295408787)) (node (lf 12953526453) (lf 109961766567966) (lf 12953526453) (lf 12953526453)) (node (lf 103367511432038939215151174) (lf 85222083657748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 8707745985290935238668) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663780156267462668) (lf 864790095440904244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738356228145) (lf 7379508373079091216430) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321741) (lf 1130511269615927332) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 91269531746326) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 140751984918616) (lf 13221666949)) (node (lf 15771984011) (lf 14228676692) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906183) (lf 8265042170506912530496) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852630117) (lf 1130537662861443182) (lf 7852630117) (lf 7852630117))) (node (node (lf 2080497671) (lf 3277173) (lf 9076689898154307928120) (lf 2080497671)) (node (lf 134702591025317) (lf 1008892084881031196) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034097864) (lf 1130522262853320712) (lf 15034097864) (lf 15034097864)) (node (lf 139104127639725) (lf 7305550241306580729868) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836371463) (lf 86866653634590) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564843) (lf 138549069316126) (lf 1564843) (lf 1564843)) (node (lf 8191327264458147414166) (lf 1130512368188047382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798700558169410289718) (lf 90169483231246) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 999903581552459926) (lf 878307492667850806) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 105564793733166) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 1130531060959739942) (lf 1826911) (lf 1826911)) (node (lf 3522835) (lf 108862657576996) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 972867685371478052) (lf 13355786375)) (node (lf 130304812884133) (lf 6715326497336932417564) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 8265105220901695832128) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041038983332) (lf 8707529810309797806088) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435940877) (lf 3383707) (lf 8560262135479863541828) (lf 5435940877)) (node (lf 65424633258007) (lf 6641602572536254922782) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610133) (lf 1130522263121756172) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248936173) (lf 9395634188) (lf 17248936173) (lf 17248936173))) (node (node (lf 100615985488007) (lf 900814488306475052) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 7084369473998944649260) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 13153894427) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025498824769596) (lf 828740400520232974) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10773348927598900822020) (lf 954868679756505152) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 117659421818926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 70925010313305) (lf 138005084799024) (lf 70925010313305) (lf 70925010313305)) (node (lf 3440927) (lf 13153894448) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 114362363281476) (lf 1335431)) (node (lf 100617059360903) (lf 1135017065582231619) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 12080234548) (lf 1646665) (lf 1646665)) (node (lf 1153045214430691536) (lf 936857584546742342) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 80396297311661228071944203) (lf 3408225) (lf 891813885987192880) (lf 80396297311661228071944203)) (node (lf 1071952929991475342) (lf 6715398554930970476572) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806791) (lf 1135023662652096588) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577781927) (lf 1152996279987863560) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 900827138327379996) (lf 9003056057440805912656) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 100066161770526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1130512367651176462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 7969741114352389636108) (lf 16577880243) (lf 16577880243))) (node (node (lf 237595) (lf 900815587818102830) (lf 237595) (lf 237595)) (node (lf 516151) (lf 954857684640317484) (lf 516151) (lf 516151)) (node (lf 1827027) (lf 16846323828) (lf 1827027) (lf 1827027)) (node (lf 1729453183732547648) (lf 129752305074196) (lf 1729453183732547648) (lf 1729453183732547648)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 118761215164496) (lf 2483200005)) (node (lf 127554490237064) (lf 123156241842254) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259970569) (lf 1008906378532192310) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 1130538760359821392) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 3178861) (lf 1153035862406725680) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 864776895462899740) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 138553498501216) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960235) (lf 9002947931467330224136) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295474325) (lf 774706001822973982) (lf 14295474325) (lf 14295474325)) (node (lf 499763) (lf 963857187447865374) (lf 499763) (lf 499763)) (node (lf 119311441748167) (lf 1130511268542185492) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664330421) (lf 8707754992490189996044) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990878240020267148) (lf 98966985867316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601592) (lf 98967723868206) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8389369941) (lf 1130531060825522212) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 108861718052886) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543577607) (lf 3293515) (lf 135255500439656) (lf 1543577607)) (node (lf 26941055131661) (lf 14362001475) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035269) (lf 963875879145537600) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 7305541231908302716936) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863536651) (lf 3342711) (lf 9076897063737167347768) (lf 43433863536651)) (node (lf 6936804533563976614036) (lf 963856087936253980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1130537656016338952) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 9445372553860781031436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (node (lf 2056371) (lf 7822203208151649861676) (lf 2056371) (lf 2056371)) (node (lf 9076798001593970114710) (lf 1130533258909286422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259766) (lf 107761669537806) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 303139) (lf 107214598160438) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 109962840309806) (lf 1630403) (lf 1630403)) (node (lf 6510338079) (lf 107762541953072) (lf 6510338079) (lf 6510338079)) (node (lf 3227927) (lf 135250937036836) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 7969885242734605287460) (lf 11208417415)) (node (lf 1062944631225090188) (lf 7822131141761518780444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99740291179273090748661770) (lf 13422395464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274567) (lf 9127198728) (lf 7047274567) (lf 7047274567))) (node (node (lf 3288440841) (lf 3506559) (lf 7969930297422576746566) (lf 3288440841)) (node (lf 93696104730989123407855638) (lf 774706002561171486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 1130537656284774412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248936145) (lf 114358605185036) (lf 17248936145) (lf 17248936145))) (node (node (lf 12416376981) (lf 107213927055404) (lf 12416376981) (lf 12416376981)) (node (lf 12953559221) (lf 100067101294636) (lf 12953559221) (lf 12953559221)) (node (lf 123709622493385) (lf 13288824902) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664527069) (lf 1107963581577953294) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12148056197) (lf 12885426211) (lf 12148056197) (lf 12148056197)) (node (lf 1026930679425286276) (lf 7379517383576880857140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12987084341976450695256) (lf 936849887965347896) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3178789) (lf 15570108464) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548871) (lf 3326245) (lf 17180917808) (lf 548871)) (node (lf 8412526040113556504708) (lf 1135014321366990912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47833655336967) (lf 105565196386356) (lf 47833655336967) (lf 47833655336967)) (node (lf 141302345490649) (lf 1130538758749208632) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 4899020807) (lf 3178841) (lf 972868784883105830) (lf 4899020807)) (node (lf 61026184060971) (lf 6420241642551826022428) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535388872717) (lf 9298122893429356281928) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 118756383326216) (lf 7986798663) (lf 7986798663))) (node (node (lf 1225023080049508360) (lf 711654507528044572) (lf 8560262136579375169606) (lf 1225023080049508360)) (node (lf 101717107859607) (lf 7084333437505344225310) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 10403037198) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753462198504) (lf 134149814779916) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12416360585) (lf 1008900880973979692) (lf 12416360585) (lf 12416360585)) (node (lf 12685058205) (lf 7896071249239915102252) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 14496235547) (lf 778333) (lf 778333)) (node (lf 9335178535360133824700) (lf 9076734911060837531662) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3391797) (lf 134153572876356) (lf 1335443)) (node (lf 11208532105) (lf 116561319460940) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852103) (lf 138550545711156) (lf 48933703852103) (lf 48933703852103)) (node (lf 843843) (lf 1071965573368102982) (lf 843843) (lf 843843))) (node (node (lf 13624270987) (lf 3162467) (lf 936856480001851440) (lf 13624270987)) (node (lf 4362477615) (lf 9297942725255005323292) (lf 4362477615) (lf 4362477615)) (node (lf 61028197556239) (lf 963886874261880910) (lf 61028197556239) (lf 61028197556239)) (node (lf 1621353597059760200) (lf 8560172030501967134728) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 29139004465157) (lf 85767142006812) (lf 9445777919608686968920) (lf 29139004465157)) (node (lf 106115288719541) (lf 8265006123018195828766) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106488855) (lf 1130531059349127182) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415221) (lf 972854491231944716) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269907) (lf 1008901984982138926) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 116559775957036) (lf 12953575599) (lf 12953575599)) (node (lf 2056403) (lf 17181139072) (lf 2056403) (lf 2056403)) (node (lf 141304157438144) (lf 7305793440084505690132) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 135253889826896) (lf 10000343173)) (node (lf 3154485291) (lf 138546787237955) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 8265105215404137693238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990819) (lf 1130537661385048152) (lf 1990819) (lf 1990819))) (node (node (lf 94567463469188) (lf 3244399) (lf 1108004263508508720) (lf 94567463469188)) (node (lf 64325255864357) (lf 105563585773596) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223439) (lf 1130493675550572552) (lf 6510223439) (lf 6510223439)) (node (lf 68726792478797) (lf 9003056017858387312648) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108525670533) (lf 878307491057238046) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834534455200006170) (lf 1008893184392675358) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135804116164807) (lf 1130533258775068692) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 8707836057283482812428) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551816850382935736334) (lf 1008905279020490804) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115624304824) (lf 9297978763947629002798) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305045) (lf 1130538757407031332) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 135249997512726) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3490125) (lf 135255903092846) (lf 4764852231)) (node (lf 59926672416781) (lf 15033983072) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769540) (lf 963875879145553984) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 9076437670186895654920) (lf 15638241445) (lf 15638241445))) (node (node (lf 86871016292486) (lf 3391869) (lf 9445624786226239815748) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 116558702215196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 16845471756) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449927727) (lf 9445399575458545303564) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429708439) (lf 1135014319085289502) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 810742496027377708) (lf 1548349) (lf 1548349)) (node (lf 53332287332425) (lf 11007123492) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072827) (lf 129751902421006) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 963865983540903982) (lf 55531042086981) (lf 55531042086981)) (node (lf 6375989279) (lf 138002668585008) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 108862791794726) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 127555697705016) (lf 1106053)) (node (lf 10847144907794593103878) (lf 109962102161480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497927) (lf 109963242962996) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345474257) (lf 1130517868833275972) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1122437) (lf 3391835) (lf 7969876236634862157862) (lf 1122437)) (node (lf 61026049777679) (lf 774704903049543708) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 117653516173388) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798375) (lf 135249057988616) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 878296495806578716) (lf 9076843028238220197958) (lf 1543675923)) (node (lf 135802505322663) (lf 95668115193886) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 747682759824424974) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753327947984) (lf 7231862344203410636812) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 101165137297544) (lf 13087637548) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980091037) (lf 900814488574951468) (lf 16980091037) (lf 16980091037)) (node (lf 680011) (lf 16846225512) (lf 680011) (lf 680011)) (node (lf 1720445433782452286) (lf 9932505108) (lf 1720445433782452286) (lf 1720445433782452286)))) (node (node (node (lf 872488965) (lf 3277113) (lf 118760544075846) (lf 872488965)) (node (lf 15637733513) (lf 1335372) (lf 15637733513) (lf 15637733513)) (node (lf 48933166964745) (lf 7822284278442500816950) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 972891879123910736) (lf 1925349) (lf 1925349))) (node (node (lf 1946263563) (lf 3342691) (lf 1107993268392067120) (lf 1946263563)) (node (lf 3691421747) (lf 7822230220953321111580) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 15033172046) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1908967) (lf 7969885227341442498568) (lf 1908967) (lf 1908967))) (node (node (lf 10182981059645083369476) (lf 1008895937198424092) (lf 9076897081329353392216) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 900806792127774750) (lf 12953526455) (lf 12953526455)) (node (lf 65426781003799) (lf 9932333076) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329169461) (lf 7305793435686459179020) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164980977407000588) (lf 13087653934) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819226783) (lf 123156845821996) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956932425629850) (lf 137999715532836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3219847) (lf 7969930269934786052116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 130856380121176) (lf 11074117765)) (node (lf 15772000427) (lf 14227767331) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013063) (lf 900825483691229248) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852597349) (lf 1130538761970434152) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 3342703) (lf 1153055653616320560) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 85767142080540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223433) (lf 1130511267736879112) (lf 6510223433) (lf 6510223433)) (node (lf 13429720636300764741676) (lf 78074720927756) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 30238650327059) (lf 86866519416862) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548443) (lf 117658348077086) (lf 1548443) (lf 1548443)) (node (lf 122609976533143) (lf 1130493676490096662) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986896983) (lf 81373390077966) (lf 7986896983) (lf 7986896983))) (node (node (lf 86441664369572064459407374) (lf 12080144436) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441922744) (lf 7822284274044454305838) (lf 140750441922744) (lf 140750441922744)) (node (lf 14832803997) (lf 936839992360697894) (lf 14832803997) (lf 14832803997)) (node (lf 3375377) (lf 11006246948) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 140753998184566) (lf 9597689991)) (node (lf 90673421238059478307651596) (lf 16912449603) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769480) (lf 8265096213702441074752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 7305577260705321746440) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206178758790) (lf 3506557) (lf 8781587035567761784900) (lf 783713206178758790)) (node (lf 65424767508519) (lf 123155772080156) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 1130512367516958732) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040911023) (lf 9445408582657800060940) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 864785697394393132) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 8264952087519248678956) (lf 8389140541) (lf 8389140541)) (node (lf 1549291054346960968) (lf 1269808) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 70926889558125) (lf 140747018862606) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 55528894275589) (lf 107215269232704) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926090784102505085681668) (lf 116559910174766) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038111) (lf 138004547862576) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 135251071254566) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 135252279214136) (lf 1597573)) (node (lf 15503581351) (lf 13423108168) (lf 15503581351) (lf 15503581351)) (node (lf 1035937878814244998) (lf 12080218164) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564942040) (lf 1130534361507938372) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1006739467) (lf 3539291) (lf 9445705834526858215462) (lf 1006739467)) (node (lf 131403384938639) (lf 94568469331996) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 963886874261880908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911047) (lf 891787497708060680) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 864776894858919964) (lf 8707836094666878156880) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 8264952079822667284510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 882790748645785614) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662547) (lf 8707601870102859120652) (lf 16443662547) (lf 16443662547))) (node (node (lf 118759605059720) (lf 819750800632234030) (lf 118759605059720) (lf 118759605059720)) (node (lf 4362592287) (lf 963864884029259820) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 16846274670) (lf 1810635) (lf 1810635)) (node (lf 8658067521) (lf 114359142055956) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 134153707094086) (lf 1409392645)) (node (lf 15637880969) (lf 138551552344140) (lf 15637880969) (lf 15637880969)) (node (lf 44535120437257) (lf 9298023804341949300790) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 1071971070926241872) (lf 1925351) (lf 1925351))) (node (node (lf 5167620109) (lf 3260777) (lf 972891874627551280) (lf 5167620109)) (node (lf 12282388627) (lf 100066027552796) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929432590) (lf 138552693194836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925227) (lf 9445624753240890982408) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515701) (lf 9298059819944828796958) (lf 1515701) (lf 1515701)) (node (lf 103366625961301253300994070) (lf 137998641790996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 9445615748240659480588) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 103914386137229) (lf 864790088998453300) (lf 103914386137229) (lf 103914386137229)) (node (lf 70922862534705) (lf 810743595539005486) (lf 70922862534705) (lf 70922862534705)) (node (lf 8389402717) (lf 891802896575283236) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 10066722838) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 129757942218856) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1135023662652096579) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 109964048269376) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693637) (lf 1108019656671526939) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154370575) (lf 3211639) (lf 7969930289725995352120) (lf 3154370575)) (node (lf 134702591025301) (lf 10469605404) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1130531058946473992) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 7969633027961332547596) (lf 16980484325) (lf 16980484325))) (node (node (lf 47832447049751) (lf 107212987547678) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 6715398563727063498796) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571222) (lf 1130517865746268182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 91268994875406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999903581552459918) (lf 900819985864613942) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 614467) (lf 9298023799943902789678) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 1130533259983028262) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 114360215797796) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 7969822192339821985828) (lf 10134610055)) (node (lf 130303739076749) (lf 7084261378811794538524) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 117660629778496) (lf 7181279307) (lf 7181279307)) (node (lf 1892455) (lf 82472499068936) (lf 1892455) (lf 1892455))) (node (node (lf 3288457225) (lf 3408255) (lf 8707836088069808390212) (lf 3288457225)) (node (lf 34638307581975) (lf 7084324430306089467934) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135043605) (lf 1062926485121359884) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040960209) (lf 101164465455116) (lf 16040960209) (lf 16040960209))) (node (node (lf 118209782210711) (lf 900827139401121836) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 819749695416352812) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509769) (lf 13154607172) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020102025498287898684) (lf 891790796242944014) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12148121765) (lf 963877535526600768) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 123156980039726) (lf 117111478853765) (lf 117111478853765)) (node (lf 70925010280529) (lf 138005219033136) (lf 70925010280529) (lf 70925010280529)) (node (lf 3473695) (lf 13288128560) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3522863) (lf 118760409858116) (lf 1597575)) (node (lf 127005875364007) (lf 1135017070347386952) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 116560312827956) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 1130517868967493702) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3473761) (lf 936849882931986480) (lf 9597722763)) (node (lf 1071961176664260750) (lf 7084333436405832597532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523106831) (lf 1008923970718318668) (lf 44535523106831) (lf 44535523106831)) (node (lf 15503777959) (lf 7674674271766769500168) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 89620667269148) (lf 9076843033735778336848) (lf 1220629)) (node (lf 1515577) (lf 9297978755151535980574) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834291348) (lf 936833944174329870) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16309182643) (lf 8707610877302113878028) (lf 16309182643) (lf 16309182643))) (node (node (lf 253979) (lf 95662612439086) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 963864884029276204) (lf 4228243487) (lf 4228243487)) (node (lf 1827019) (lf 16509747227) (lf 1827019) (lf 1827019)) (node (lf 17249050849) (lf 134150351650836) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 127557308317776) (lf 4630683653)) (node (lf 1044936279761125512) (lf 123151745400899) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333810761) (lf 12214435894) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990891) (lf 1130531064315183192) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049483) (lf 3195245) (lf 1044953867785797680) (lf 95118293049483)) (node (lf 1482805) (lf 864776895597117468) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 1130480481410842632) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726091) (lf 9076734907762302648328) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147925125) (lf 810737553727979550) (lf 12147925125) (lf 12147925125)) (node (lf 499739) (lf 1008893184392658974) (lf 499739) (lf 499739)) (node (lf 122610110881991) (lf 1130512368053829652) (lf 122610110881991) (lf 122610110881991)) (node (lf 134705544077493) (lf 9002902897670079692812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 990895282651873428) (lf 98961147322420) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806492703664705601584) (lf 819750794927980590) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 6241820701) (lf 1130533259848810532) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 114359276273686) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 140753058660456) (lf 2617319431)) (node (lf 59926672416811) (lf 14362894422) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455598217) (lf 1008911876090331200) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 7969624018563054534664) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863667727) (lf 3449251) (lf 7674737355146901635140) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 1008892084881047580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 1130538755527983112) (lf 16309199059) (lf 16309199059)) (node (lf 1135037413930598572) (lf 81373255860236) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12282159251) (lf 10603749406) (lf 12282159251) (lf 12282159251)) (node (lf 1400987) (lf 8264925065921484406828) (lf 1400987) (lf 1400987)) (node (lf 1777753) (lf 1130534358420930582) (lf 1777753) (lf 1777753)) (node (lf 135805928128694) (lf 108861181181966) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 319523) (lf 954863182198366262) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 95662746730542) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 138001863180336) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 140748495257636) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 8560181053094384680996) (lf 13355901063)) (node (lf 1062952877763674252) (lf 7895918118056491204636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772246155) (lf 13422411848) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 101164197019656) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435924489) (lf 3539327) (lf 8560226107782356140102) (lf 5435924489)) (node (lf 101717107957927) (lf 7895981169550786134046) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974708232082422267924) (lf 1130538755796418572) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248919785) (lf 118756651761676) (lf 17248919785) (lf 17248919785))) (node (node (lf 14563860629) (lf 94568939372588) (lf 14563860629) (lf 14563860629)) (node (lf 12953559213) (lf 9297978762848117375020) (lf 12953559213) (lf 12953559213)) (node (lf 15101272277) (lf 16845946950) (lf 15101272277) (lf 15101272277)) (node (lf 9445872513900345131228) (lf 1152999578522746894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15369412773) (lf 12886237248) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 100067638165556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12987084341976450695248) (lf 1130522266074546232) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3195173) (lf 15838576688) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p32510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47fc365826f11da205e4688816a4c719f435352618ce6081a283c5070b5d497e04f80c2a4bb1c543a1525b8e2a19bc3a143058de21c220ebc34f069217b40eb4301860a0c041b24223875a0ebc111525987560c4a92bc86111d221b28b0d161052507ce0ee803904d207ca92ac14905c1494e04f80e4a4a3027c06347638ece1e9a3afc75f0c721d8a927c1e7249b1a74111461d87b6171c200461b8c3a164c30d483991fe0d1c4238838a4970bf447c882b91be20aa924c3db0cde10042e785130785491e13d8283049a0312922c75d0eb60c442aa430b861615520e0c1a30381490e2f68614a483027c062523f8352068c06244df89be1c8291ec09f01cd48ee0f4824d005548e61778210a46f0e9c1e35235803a1922919c68b08170f54205523187aa01b4206522f9006235646588d4a45b0ac41b2522b83ce1a643245229846209e23ffc7ff244f238c3e3482391b2208a912c6a5041e488e07688b090432384410522182023c1a90fc01b0042039a90ec4430852334290dce05058a352290cc4f911d621e646f8878a42f0f6c231804b07fd485632487690e3616ba473c39507751eee47387bb113a17f23b8c5b70ee10fc61e983f09dc700e40208ee2a4272384429521183ba07ca38bc7690e2d483e1e98651086a0fc238bc7170b5d48361628653007a07d2416c65108721a9a191c3231012238441640a584960294072520ba41604040798f60a4173b3c07d8efca4131cf43c1520788ea16d424740cd82ce17bc0ec40c9819200440665205899a04228b6c3ad22d947ee8fd85fca407067c1cf80df03991df61ca877ca4031ce43998648a3ff0de43658776a3fb17fc8fdc3bf092f2284451884283ab06940ea44918922162c24b51f98f7a1fd28fbc59b0b26075a3c2c19d0bfa13d40d843d18ece1e0c3c287150cd219221e7c3d106920f3a3d7c05507f51eb600687af0f5947d605180c6883701fc20d51f38bfe47c63c791cd91e6226a20dc3dd0aa21a6c20d51b18cca0fe2001c06101fa000c7fb47d78ca607ca001c0fd00ba000c7db450f87ba1f5a001c0fd01fe3fe41ee80fd00be018402c8fe10d3e106c8f084491fea000c0b691cc8a0b141428785ae9f1f0ae41b2482f85620c523bec36f077d0fbe89b8ad701722a5a043c8cb105d001622491e080071a7c0f383dd01fa021c02d80591ae23d646b782972386478420d90011ffa113c290854f0aa215247fd90052362122c00180051ffe3e3c7e7811300a619b401583ef014e13a427885af20061df416d874aa3df0f6c0f28057005547b633583f8a3d7479435351e9849609e2461c8e11185479e6968d2b0b5d47968f188b2909f19cc02b83fc825b2264427400389e6000c000812c911322248f1c8e30ffd470e22888078d2247823ebc543089e1062002c6790ca2001400091c30d4e02e445d81f30f6f1edc40340ab835202aa1f7c0070002194433c86a7235a0fca096c56d07de222447180b70fae04b2445c8cb111510561ee8414a3c30f7420b51df8d2e1a7c14d51d587ba4752689d1ab1a2547760fc802a8f871fec2ff87c31149473e2ee85e717411fc68e787f0a3b71b8414f51d98962475e3df87f6a2cf226c2ff486fa2ce21ba8d8c67b2361475634f8416a3a7079c11151438b96450a8e8c38b037d473e47a889a828304d40a0802aa39b3fdc8e38fe0837f173c0df51cb87ba106a8e4c3dd0d3e106a8e3c1e70d3e088a8e2c3830799470e33c91b0a373068c8dc486b91ea21aa426c12f109a1f6646587d89183236446051c18e2a1d02480c8d9120146fe3b38784a37b238c424487f91ea21fa412c82510fd46ee3f3889c8f7f1efc437481591d22052441d15711391ef63de8882a353068c8d451b9870207028dbc84f113220121f7c00700020fbc2b6884911c622228dac82911be1fa28d9c167032d46a62e891a8a363001c000865107e246be35391ad9092238c45951ab834a06a407351a9871e07028d3c82911be23aa412c8f510494696125829aa34718b43ae51a18f8223ba8cfc0ad0d8a46528cec6950eb9466e1bf83c6a3330ce41e3519783d207ac1b25195849609fa8c9c34d0535464603b80e6a31f45dc1de518d8f7e1f4c084518b907e1f9e47487e6a31307dc1c28278a30f038c0eb5185907e209e4748826a3070f7c1f085aea303136429c517f823e1c8c28c517d856245ee125838506c945e60ce85c5036145de8ab883ea2eb0e1c8b9c13b078545c61988196a2df17143ba516d834a05940ea516b8cde0ffa8b4c7fd01db238440440eb81d6006407648a791fe0eec422c7c31089207e3e1881e8f571eac453862aa2c345843c7516791a223ea8b2c33122c7022c0b48196a2c323ec40ec8d11039457e61d8321181d206e47a881aa2bb044c015515b834a075a8acc4dd0a31455e47488e6a2ab01bc0735153907a454647a87f0a29f23f43fcc8a30ff123ce47a88f2a29b0ccc8a5c37d078d45261c2827aa28f18ac45888e1114d451647988f51079450e1c581c0a28317642ee8b48a27f0e541b6819d05460efc05a884303661f063e087eca27b067405a81b32277042489cc7e711d21f4289bc0b5016e2e6a89ac5d90bfd06fe0d1813d037d0f0e0d181be87830f0c19d83c0a26706742dc836d036144c60cf85dd072e072a301c0930331180630185870c01) (ReplayFast.packedGroup 6 0x1052977cc8502ae30ea972c07511954b26025927f8cca0ff293ecdb71b7216ba911d223230d49968c38651007e22cc8de83f2a48b193c35152258cfa102a904c0652591481e33f820ea30f1944352513d91621a8a83ed23320f74a6494f5079890e483a46dc8db246523d633583fc91d30eac18a48e3a5de1a2c14488da91c31e941e748df8bda456a0dec5cb0379236e42b8811041d236646c907d083e41ea46cc433084e41e2469c7d90019234634f841891971a4420c47858b721e1208dd183023522be34e9244915b10c493e48ab86ee44f2451c67f24492036036880c91430de49324899885a4aca44bc05f2535188e0348622912b0f5493f488780da221a3ebc1dd0fad224e3b39208912312fc90341b1833a06c20e3c19f038d07360cf81cc83e307740f841f583ba07d20d9c19d036506d60ce81b4835b06740d641af833a06ba1f6c3d307d90fd61e983f4839f067c0e741cb833e072a0e4c19f0391082e0ef820a881b0f54206420f83be083a106c1df0419223e1d79186908f10e49724111908e04423fdc8470ff51fbe42387ee8fab228c3ea48679146228241dc8a310cd1ed641d87b48f9720ec3e547b991321ee23d9c8990f65215644c88548fc322643f0409d91a20272432c8d110c91f4e46887d29053237c41447cd91d21f323d8c8e90f61010e474804290c323a4430471391ea1c4a409c8f51025223646588da90e72364439447d91c611f2124c8e304911ea647087a88e27234c389462b915e18aa42ec8ad0c55216e455862a8b23225c2c8483591221642419c8930b21204e44685908fab22542c847cd911e164223ec85b08f91ee642e847c868f20d41a347b190660d1a124c813049104463ea8110813b1f3404e40438f72010a006c7b100191ea63d4800c8f671ecc00647b58f6a0032977c68b00da127c20548218346208295fc067257d4bb62e59242a4e715c4939529f80da4a7a18dc3dd06354abe21792ae85cf0f74173422383ce088a930c1e524c1137e3b484de83e719640f9523380da48ca771c03d1dc503360d280cca407179c90147af87b61eba8cdc3a7233547b61ed91eca3630f6c8d8450f80fe143a8a1c1a3228504760d3811c8e431da4390425783d2095a240c3df090106ee0d181ba837b068c0de41c38346070a103c1e5040d0fee1ed83fa88030f6c20046c38ed61b0a3c1c7670f051e063b387808eff1d9c3bf441987ba106215ec1eb0579139e1f084e683a706940e941d9834a07620e8c1a503a11e1e3b38786a2df0dec8b743fd87b60ff21fcc3db07f1235e34d88d6a38f02048e3484f87b6213a975c35b06aa0c52204c67d07aa4a4420452e989ba154a416c15d00550a0e21c882c842319fc0ef92d7042109f613e834d05054b9e22691e0a50b10e494252e5807e4a12971c07525c31a5c8f052df88ae0f742a0831aa2fb19ac95c4837875645f23f6c7ed068e228c41b52dd913a17ea408c83b10214b6e2ca855285ff0bfc1b252d98d2a1d6a912c1df05164892416c03f105a46b494252d7a4461a9a96ac65124c54b4e27c92cb913a21de4748876a50b0f4c3289284a3930f54965411b8e2e16bc08d84e68a2302048e44117822e16ba283c5110a0d0fce1e983f2a5a3193c35352cf83be084295dc1df0cfe4aea926c38906c901f603e81e706224932966c03101114b2e293840ca51b077c94652c98cfe4a6a963c07b23954b1632886790d494ace3279262a3e7153495948dd8d2210748f0445580fe115246bc3dd00fe154420c48a98d22105e1ee8075082d1f8e2ed91f280131a0435c875511ae2374471883b11521f8c315800902b522fe47188be918f2364463480d85f214cc406929ea5871bac467c8111076233a94ec6650a164a72418c8f510620d1a94dc1df25354b0638a875aa57f1a0c256840a910f0bb494f485390a62384443856c8a3f0f743488459082d146e28d85950a3d4ade03692b687ff0f6c1ff48218b9e06f2404c82110114af61d2831306960f1a311c6230c3e4aee1768210a5730f6c02883fca56f1a1c94c923983be48e293bc6b90d9d115634883dd08aa49da95ac28501d14a6694c8854a567151c2d7484991c621242ad52b182da065a957c0610d0d4ab638c8364861b0c341878364a557238c454862aa553077c02f92398d1248e2953c3d3006a0fca94ec3db2539153e2a785aea54b1f9c3f95227a44e2122951c0350ab54a8634883dd08aa105a94ec05525394a7e0ef868b04214a7623083fea5370a24107468787aa1a1c292840c917722ec408527585da0b241919274a533226440752978c9a1a9a94ac6950eca4a4e31f86f0a5231a9c947d21311614a36145820e8ab70f4c32d84f107e515662ac859d0ab54a2e04091d4a51315d4943c4dd0aad4a1627983f2a50719bc2849216a2d70f6c8b5528185f249d245dc83b11761a8a93fc6870a66103293ed26300c222e493dc0890f9322643e4431b8d3601d420c431986320d4c18d5279808a4942906c1dd241949d60ef9274a4ef150c20c52758cfe01a4108441387ba104a406c15b101a1f7e46587de85cf01ec20b42e385ce0d2c17152738b8e49c62f58614a4df059c2f78556a4db04f42e78518a4d70dbc1b4836b16e549a68368fdf05963e8a933c3970bba47ea3a5c5c70afa18523a2c74b0c621d12932c5c10172)) (q (ReplayFast.packedGroup 6 0x12c43df8884a8c717bc0b381d4a2c30a941d086e922c15186109925904820d6c37c829aa8bf16e4a2791bb0bf9517626385d928b716e4a279459a37617faa2bc0d9098e07343f88600a8ab0734a29c7f10bf951462ba9438a89f0ddc05a81b2a89b43ac75d842521fd512e109829ca893086418c5447871e1e0a9cbc5c1272e502aa04c5d1281150ae2e8942aa88b04ec171544186d60a8ca2054438ce2081aa16c5d128590a86198821904710a7615083550539208609e8820903f0e1c40f51ff8b6a4f4c8ff5441848e09baa1fc4d9102550f61098318a8771d148675439827a145aa1bc5bb26c550d61d5943384264bae975829aa86305ac0cb542f8b9645d2a16c13b28570e3c1e154298bd615e430a54158b92505240dc81b0521509e05681baa84b1cbc16654238f260f3aa10c131283f139408e541d874e4662a0dc38104e550661c191bea82f0e0c3d183cc839f17a41d18753039d428e1be8335079542861d185e90f1d1dee850877b2145207e09d81ba85270a4c40f84b4a7bb047c9ee41b586ee06d439787ef11e2502aa0ac7a3237d1c6e38d84e6839f055c3c8914f039d476e06791daa8270df42ad53a58b8e4e92a08c2130535503e3d083cea81b19c43368786a8171b2c2e08778a8130e3c8df53c78b8247fa8fac6d723ea4f1aa03c38f037d20ae397882aa80b047c27d540388ea124aa00c21d24b14ffe36c86d30c914ff61cc878c84e70e9413953fb86ea1cbc3ba53eb871a4faa9fcc1f705b94fde15882e0a7eb19ac1ff53f3a2ee1dda8d3c5cb22860f0c02680bf026200aa415c375234e1dd23fac82b0fe94fc62bc861aa7d717249f553ef8cde0ff29f6c4e1023921f63f7887ca7d71e7c9ea53e98672022c0cb53e782760b829f2c1f727c61dec13d53e383ee0b7a9f0c37f27694f7e26e8554a7bb1c8c17053db8bd615e430b53d982860b829ebc07900554f5636d91bea7a723bc43385f8a3af475c25a53d18bda45b241cc753055e20e29e7c3a30f1a4f368a781cca7971a6c20948fb81be179c37484b510da21c43df87cd0ff623ec0e7852f0f214f262f2847527794f1e38b8746a78b02b4362827ea7871ba43c753c18672466a9dfc5e702ae10148ec81cea34f469c16653bd8f1e21bc25a53bb86aa09ea9dcc58d09254ede43c84f8907320e43c853b5874e0f329d9c5e5080a1d4c2b184d90a694ec62e59300a75f1d4c3c653a58bd64e929d6d36109194eae9d0848e836b0dc42dd80bd025606d29d4c339079d4e9e9d081b4a74b15c430b481f903e21c29d1c493274321943f5539f8d36105a9cec74d0f194e6e41d88eea73312042d7539791da21942495395874a0c9c8a55393865a0f3a9c8c14d0e9a0c5a9c7c21305314e362e591b8a5cb172c0e0520580fe10522adc3a5065e0f2a23dc0b901ae0a940e69205068f1f4c3fb42f78cbe4d2a179c45925c90986020935b236e156a0a9c04d0296068c0dc85ae813b07741ea87c70f8a478c076921324224a7c205840d04c2096c17b82f302a60d1c3d6847b0139457603b915ca7171a2c107524d8e8e1d04158924ca63f01e498f4003800602229c4c6530d494e1e03d92e0a50b00c4966922725094c1e27b9306a60b14841749304a70b19cc22d92b8a70719fc353538187020f1a9bfc0310876153a9bec44b07fd14fe339853ea6f71c6415e5379910214d29bbc05107f54dd6329934aa6e719cc02b8400a6e300d4044536f8c7e18bc3a3453f80ae0ffa29ec53f0a7a16ba3ecc7d903e94db622492b8a6cf19449b3536b8a161eba948c679093a4a429b4c65f24220964928445d8cca117495c516b80aa45aa9b3c3f307e24d962dd84d926c7124c9b0c86510654a36342928ca6b70b1c9ad535f80fe201a9aec65f07e14d4e3489352a6b719740fa535985620c5a9abc07725691f663ec812ea6ab13cc996535388a20b9a9a8c4290d494a46948840aa69f46bc1f8534d80de027c95a534b8072098c9085349807e0b140fa534780d20bb496753458a864bc29a1c87910694cd60208423266a07d29a0c2b107560c5a99fc5930aad4cf631691e0a677050c8ac533982c2047299bc3a722994cd68f188b324c54cce34f92e6a663167430a532f8082197c2a782c50f6f21443db81f48a9f13cc1f945498a92153a996c65f242246dc1f9532b86aa09fa429c6c10a4e214a994d20d264f194c8f5451f80ea147a3ecc7d910054c9602086530d4a22cc8f192112647096493c52238cfe488a990c05f2599236e345806d0516127446d52b58d1601b407692b5041d4bf633e84290816484c45892fca63f0a5c8e4c69923a541e632891af20f11b0603591c884e70cbc1e3425784e61b0412b531d8bfa4c6e3e6889ca6330ac416e425384a6192298bc28d0dd54c56289840084af028412b531387520f32907c485241d4aee03492baa6231a5c8e5530f8b8e145a471c06511c5488e9119208a61b19f4205865125214c2e4589262a61319441085079807641e296cc71525b14c1e32d83f2a60b4b3c94c840ca5fb4bf4352530386920c7283fc67f0d1641fa980c38107854bfe1d481d0a5fb192c1fe52fba51e1aa283ec2ed20f94be6159811ca5ef2f9c0ab8bbea5eb1a3c9604fd39faa107c7e948738b3e1852355c87310951aa6355861f0d514bce2f681d2a2d7144c8b552f180ea) (ReplayFast.packedGroup 6 0x47562e183bd231651fa8e5c1c128ee031a0a3c147038547161d1878ca35f0dec2e287e722ae06c49ee916ea34f0e240a1873d05c1464e1099258a30317849d74e4386d60aa41dc4e378bd2454447981cb05e21e326b3c5c31acd38be3cc85db0bf9389e1c591a69c3b38443248769056a45ea708c2170dde4692706c13b066e0b8c16e8719056619243778d6e9c13175c2dc85fc99e733d467985ae9bfb0d546f8c34904f5042e0e68347021537a61c381be825f025c01b812e9bcb464c1e44de18f4247126eec5ed0f4a18626e7c5fd1b9747343c64dc18ac246026dbc3ab271d36ce23a85bb0b2136b60b283ad062536361ad834b03ee09ea6b7c29b053e027c9eb4d6b8b8a06ca6b3c0b70365350629587cc9a7707dc1214d358ea63212695c04f04ee081a456c0350ca222b2691c5e723b20722111c69f239617bc11181d4910b177c26c88850a6d347e01986531159346e02f92069a2f19448d792a29a2b015498a4d0f88ca22a2685c0410cbe0fca0cdc1a70352066a681c2bf0e89330e96b820e91bb194421c88a28f8b35dc6c484211af916b60c6823a805b00b466194d11acd168e020865f242100b60168d6680b7007c91a402d9ade003ca5c804f00a200b402d8d910b46237468185ad299a08b468780611a2a345c68580891a261f149098dc09a2f003ca5c804d1a69345607b8d149a27340493d88049a1f03dc68d4d0380b61bcc6c848dd91ba364402d86f3001e523c07b8d0e91bb168c6c8805b0b5a1c043798209001e523c07b8d1b1a3e236c69545ad801e52e402887010b5a109421b8e1c8b5b38242158e0c8b47003ca5c805b1b22168c38092a1009a01442d688dd0206350246ec0511c22017c6c892cd0f8e1f148de80ed251a23749bf86f31c8523760278d910cbe52d22d6c1031c19168e02d800f238635ac2d1805b001e52e4027804d00a216b4081822d11b9340632f934891bb38346a08fd71bfa4cbc71745ad801e4a822d1c00f11ba016e0428d911a0e016c20e917d1b1a10c421e8e09247e003c02791d483370794027802a80b7363468380851b22068c0d4819b07ba344c02d802d006a00cc01894c71a76032c68194d880b7344c6838d010b5a341c0cd805b1a020f742d194c700a2345a2d1cd070336344c02d8d011b22069c0d48d1723de340c7eb8e371bca373c32985a29a2f46ac6ee8d0b81ee345a681c66b26d93406007923e8b5b16b46d691ab1a1516b6a6b8d9080b7016c6838085247e013c11e45a380be228a02dcd1303360f746838081298e01346b780f700b646ac680405b80b61a7c04080f70b46340c33c88b924ca1f242798089235616b202dc3dd298e013c0268081292e34d402d8de51a1703dc68f405b8346526c06482591a16016c07b92851bd1342e68593551a4534d669a80f71a0136b637b8d909a074b142d145ad80b6340c68f45a38b5a168c2cd85a92356479a689cd67001e040c07c8d129acf48fc6834d3b9b6634ec3368277040e0b4c120419b9a0e066c6b3802d247d359e0d181a9018a5314027800f04b236b48f187d71acd36b66d687c7011136b60d481a500c2017c02d8dcb292a346a0cdcd071b6e37846f88061247e00b433e80ad0336068c028804f294a37746d69291019209643eb87fd100a484c0968e269b6f16b42d1859b0b5203dc0818db726ce479c91f94cd801e46aa9b3c67d03464d9c91f80c9005a014402782591b66194ca4353678cfa0184056819b006a4b1445988b1237a484c713c40b081a12a425193669b6f068c713923f299a0324016804f1c1209646db92c523ca1f5aa6cc2771fad535e37b8de4a57f19441f848978d16225a6e0cd0b257e3702a6ac449109d534e0b68192a5ef48fca5c4b09851e12b497b8b08a9a3003c02294b8a99f119496447d98cba0b2c3ec54af8cde52baa66c051247d532e1af834f034606a406280c9009e09eaa64c4250815531e0d381a903ce020401554c583460322a61c5830af2104aa60c5e9039952fe2e2837b0eed234e8a983bc9083205c420412f91a604ba683d4b91ade339407980fd1a0e01bc66154b99ade339407994be85ef010432f94b905ed52fe8d58d06a97b19ac025845f07f952ee21192d4a97346dc1f85327a64e4dd2a47c35f06ae523aa5bc337047152d63798dc09c2352d470884371c5d52d621d84411c19523e14d948ea96708a414d54b1a2d24a32681c05b00ba348c2878d02a3ab475411e54af88b614241fc54ad860e090a670cce1198552ae03688a299c335bc07e8ce0a953018420654a78d7a48aaa52c6510ca6377402b8daca94719ec35354a188b60ff2a4fc061011152763cb8c26a937113c9705499883a1aa2a4bc1a9034a525614b80eea9271774a2a549180be4a32a47c1a9034a03baa46c6b508d5522e1b69489872e0ef2a43d1eb0fad52163eb9483a3c622cc351548192fa02dc4874ce18352069407b80e719c1224e2e68389112551fe05e81b2a8fb084c1988240a8f712fc2da80bd03664e84a37547983d2079c14c5477a3520134a1554758bb606742dc87cca8e713742b98516a8e3094414f546f8b6a500a368c6d70da219228b0c24701b64582a36c3ad0bde05dc0ea546b8c7218b43a35249a35217441c783c3009a100492486d70f0d51a62dc944ea8cf0eb40b281d0a8cb17bc0b381d2910b))) (q (q (ReplayFast.packedGroup 6 0xcaca69551d81b246323b9c13b0ee650ac65e54419c862104a205517aa36359aa8ad2a51acd543e05a8ef4aa0707f416e53c38ee632f29cec09309a9491e1c481f70db6491c6c691f7827e0b728e7c36d1acd1dce19b8772a2e717949e14c9180de01dc0c84adf830a07524f0d15111430e5ca6f481ba9a223fa3b9c77314b2206c3b989e111422b7c3cb939c95bf04ec1d791731bd2518c0478ade91431dcc5d782a913c2206c3b980930d6a090c0fe917307321e5c1b783bf107a45448e788a1192145ce1c383af103e45cc92891f6a7f305ac2078558a73b0dbca8b51cf9602473ca8a4adf8b0a06624f0c7970ee6206c1b7839913c20ac41d58adf077e0aa41099193062a36b40a6874d160217a49c8d1c523b7453c0e54adf875620f441f915111e61f9c56f95430bd22d7e8e2939103952b7e41f87e7107a23cc1d5816516be2b7a706c7e70552256a4f0c77313c229661548bae93c31dcca8e495b907e0efa498c1eb2a091dce3cb8385103624c409d877305624fe23b9c13b0732092c1c2836f03ee46243b9944504f60b7406088e511e219a436981eb06a623cc4228e0d077a278471b918112b6518c52c4bc38732543a498c38512620ac40fb821323260b740bd8238956b42848ed94c092630e64125838506de07dc8c4827b015a1b1436986d9005a541c3bb88e511de23c43e088451ad62ad41de8931125e38dc70e83af15012d7e18b85e527392a568d08d6a90372f0c54a879729fe2d7ca7f836f07320efc41f9157102a20f48a882b129d6206c1c3813b26ce54d416e8723160207b43ba824704d616c4a81481b873253fc1b783bf107a4544a75883f0fce550ca7f836f07320efc41e88f305620eb46d6816504120c5c3a6878d0baa0764067881aaa8f04ec9fc55218b6245d25f1c76b049e0d925e1c797152a53fc5e18b5f96be22845f14bc397862a54a7f836f077e20fc8ab95212a6a539c5e194ff06de0efc41e915129822c048b08b46aa6b0e1c40f91730b2616c43ba872326ce51141a99534a9d717a4a755521aa422a563cb8a9517ed543e47288f11c6e534254ac36f054e1df441f9157152a04ec3b9482d82c620b254ac36f054e1df441f87e72a1e0a9c3be883f22ae0dbc3b9c38503ee1dca40dd4ff06de206c3be883f152a2e62aa2c2a72a7546368c687f6aa872c04a4b8a80aa8305749f64adf9742525c56f553f898a1014258477385ba0b8c6c687230d8a1dcaa9ec1f7047554ee0758f58a4db15d426e926caa7317143bb5537873e0732a9ad15b009e4942a99c1a7056645eaa98c5c506f654ac0d8550b81c6542aa97d3c72736535aa96c0d7073e5322a95d1a122dd30f603e823e956b2ad46b38c3caa53080c9205527a4a6003c9285525a2b6027ca725523854e3d6240dc3950efa091c40d883caa432fdc5d78aef0b8a44faa8fc74105c1531609b81450055324659f8c910bce5312a8ecbaf06de312c57783932a3934ee35a8d3aaa3b525ca8dd18b077d54668a983bea9b31ad4a6c551796a232bc1cb80d90bce544c1df5255870e4952a62cb3f298a3242a8acb01298a2e82a89d1530399535e2e086cb29ad54469b98242aa1f047c8bc8aeeaa1b0d6c1a6835f04a5542e070802aaa1307fc0498242aa0f17042e28ad4aa0b0acc0155503815a070aa80c05108e153ee1e194fb0381094e8cb825306c92c6e1cb8393163553fe15382a916bd53f6027925e97870e545e154c5872e5312a7dc04d018d53e60e083c3009a4942a7bd18b07812a568ab87e7278e359c54a54f585522282a79c1f7047953c62008470a417482c77a8ff901ea3d62052c0a524a646225e1c393178553be07f8ef4a9db0ad41b254eb81ae07320e3c157038d1d86318862d0ec153a64608800a9cf539c5f480d91619539e06b80db168d53960ea915b29c701dc07454e180a21002a6fc0d90bce0732a6ec1490385536e153877ca9b3084c0498240a9af02e4a01c4c1280551fe365947ea9a321141de54398b0250e2a66c6b50e1153262f181cca98f1f9c6b354c581b20732450c36f278e22844788341108a0efaa5ac3ad06c952960fb8d8d05b9527e0ab85e30395525e2e2944ea92b5054383548f83fe1922a3fc0b904dd51ee137849328df20ec40c5457870e0f0a69dc0931a7508161c2820528a3092c13d54158dda1bbc32453bf87364efa23dc39f08f537961d38de49a2f111468b540b8cfe4a5a9fdc5d928ad4f9e1bb947aa7c7017c04453dd885e527a948c42925214cd632f9334a6a319f49a85079886a41e2911c43524454c2621c9308a61b108c98653d78cde0fe26e0c5d71b81088e0408222a79f193ca5153af80c25322150c08b05414e3e26e9450a71712fca3751618bca45829bfc5e9279d4d9e1c393e6800700bc001532d870a4f8a990c44526414a6e020932c8a9f00fc2a741a180ca4a6a088c1a1022109260f0824888fb0f5c23e47b987ae1ee28f7c37723dd47162f491c4a3030e748c04d6b86f635aa9aec04126b94d56036938aa35701bc8d553498b7a4fea951c43b25454c1e01f9306a62b0de4a05489580d6225296bc3a911bd223e0d2888ea5430e040df4d2b8cda34aa68ac66f1a294a161c19414a4c31744a2348d18102234291fc05724c148d61d49462a40f47140e5874d029a155a8f7c5c328fd479e2f6857f0c2d) (ReplayFast.packedGroup 6 0xeac10983a30bd2464c9c8831485231fcc3fb87b1103a0ab4ac98290a6270e049895515aa2a537aa3cc023003a51e2b0dc6e12c0158662c08602ac2f0e341b24dad84260cc46d65615a2f21fcab09c1fb04f958463378746ac1f07ec11d555d8d625572b06c023003a0392b05c021003603a2b04c6c504f9509638c8742a36b0dccae691b528491c7e38f84e50579578e63c95e31895581e15c8314ac0b084c1d5954eac071c1c114829cac03084c1d591a49f133e2485e80f71d8157fe7b780f71d2157f60108013018957ee8a888f3156957e62f085e5195557de370878aaa2f0db4a8b55f5ab9a46849a455f186f657c2af9c08f048557c647b88ff29a345e4a6855ef83ca079c11d55ad8c5e1bc2534d5ad14d157b623a84c1096957ae02280c4a3330ea48cc55e9856e0c5aaf3c3a92bcb0dfc1e655e386423092af0c74d0bde059c94455df812606523dac23b0f6a0902aeec0c91de9576e38a875cabb31a44324554386960c5a0bbc3ad02ed4bae38a946b0eb90b0e2e6874684d70b0c13543c9874617a41d38213065a576497587f90f2623f41e4834b069a0c54aa1829aa5d70eac109832d2bb21fe447e91c521421d3437092eaabb30cb41d185e90ee6072c067814d2bab57546db55d785360cc4aeac35b232545e61bd9178aba70adc8c9544385360d341e3524b819e36da3dac0492885049e1ce875324964602090c121024e1ed2ae8c21d0531573e8a888f316be0d6c55a51798fce455c8bc82c922dd50960959424ab9b0dcc2df812b0361572e41f95c987260ef28cfc37b0b8a1f9c8ab919e956b0e8c55a549f8736527aae3c62d0e85467e6b5919f0eed1fd63f381b085fb055c2f182fd0fea072aae2c6630e85570e1d383c8ab83008c00a80c4ab7f312cadec753197156ee95291eeab7303e473e559594b231e2a9dd595107952d61d38de0814b54ec05294b52b6f0e24a0e426d86d609b2adac36b04dd569e00c800f018d56160128017018547de0fe91f6aae705d43f2556d873a38dc3f2555b8bd20e8c0e554c187121cf42e68786a2970e8c71b477387465302052ccbd2b0a0294ad187a72ada401a052c333197a56143b982a9014a569a3b9d585014a31a462f95a52a5d0296a5a80a5075e452a052ccbd0ee60ca4ab98773014a556c5808b270552569aaadd4b50756084cad2955aaae74e543b9c773014a2ebcab695a68ee70ccc3b9539b89224e6c9e3556d855231e23b9c0a52ada1dcc5c48c33164e317c1cd95a30f4e4064ab993c6aadb55b41c39237296955b6052956d229a52d405283a72adb1dcc5c48c33164e2b14ab69496ab6708d417155b18cd21b7a8aac29b053a09448aa55af8dc2033c14e55ad8f2e27e2ad5c1e903ce0a6a17dc7f505f54f3685083a30bd24f32a3cc0e728f10bd610b829c82eb23cc0ba86e1214105d61cd819f22a223cca6082f5019e20c4122829e82df05d40b7802a85eb0e742f491c505ea072aa76c76929d956a6026804f05c5540e0269502a8832fdca208bae8d57003c07444d18d561342ad3d54d2b4b568c65e54b5866e52d2ad1c79718f156861c381452a05567e1b583be945b0b84acb87170e8128a65148a2d005552d605294b50f262fdc5d79161195d2d7e2f483a322a223cc5af559785ba19c417054b58ee652d2a7fc74d0ab952d61e78c7885270e8406d86e90bca130423a8292a91f0ac4a5a5255a9fe565c5e941498292495417182b5291d56769b383532145566e11d824300e6474aaccc0d726fd04161a38104ab2f0a9c1528b88ab2b23cc8e2559384120c52ac8c3990f2e0efaac7d177077d497e929800f24bd56368bb916eab1712149ae41778bde05dc0ec55898d361d72ac3c69d0eb954aea959496ab0b02945d7558387524532ac0c6db0f0d55fe36d9450aafb462c1de557ba07a4114278901caadb0e6cab6410da27204329dec5e527790296052953b8ee631e2a00c16928010b461ad82d104f54f9606b953a814b0e140528333078e0ccc1c2835306aa4f941e753bba7760f22abcc40126e6014413c48c3870a080c461557787520f2a39dc3850e761b743c0555b8bd20e8c15883152ad24e463a6814d272106be05b81ae814b1dccaad80a5074e31e2ab6c7e522a255b22cfc59f017e02aaabac37b1acd55ce71b88e4aae31ba47b454e786f645e2052c77318f20cccaad83a52ae2471c1d4835506a60e1412c81f7265a09ec16e86691a2a0f3c37f8703048601cc05291d30c72539c3a08f651ebe3d547b08f5d09d210a494d5571aab60d541c281f704f655be11d86ff079d029603780a4a3b70e8c2f491db214155b6a6f8c68aad7108c756554f8746553aab4c2b10625556e3b98c790666556aab3c0c504f1559647288f32301558e7f08f59051e4002ab0c28b20cd557e3a082deaabb1abc324555b8ee60e141e38c78aab31a3c3ae55578bc60e8c8c0815723b555560228278aa9f092c14c91a5019e1b84aa794c0aaa73c9c74c80f11ef5554620e86a6a49f01cc92751c980e64722aa7d14f214145ee1d7917a840b1b6410248c3818209e245ec8c3117953762e794dca45f48bc398554d8f4e401a923c36f0ee944de3b18da88ee71dcc9238a5915de491c89b53c38e9a471289bc0c9226e3bd2923c337248e4f0aaa5c167032555260a182e2aa871d343708790aa6b)) (q (ReplayFast.packedGroup 6 0x499698f829727a203aa5e4c0c91dea2f2406486fb0dee134c25d86e12db20184b6e96e10cfa03dc7818ef30c9a502c66188b1054a484c5c8926524615b8637d96df81923c02b6ec4311e015b6e3379158adb3032426980f71df64e1c7674bc98192134c9458efb01923bd426986f70df6032478084310cfa018425d86e101ee5b64781864d0d4a22c490992252952499415482a51d9e134c14b88e117915b6678180f7086219f403086e10c9a1a944589213244a52a493282252db149962ef8b8f151a11d42e195ed033a21b43f388610f9a06bc24784d924c95b661548265054a3b4498f8297065a2f22b6bc79927f95b561c081ba919f12844674cc38cfe330ab69c7991c5e125cae456d1872e17748fe56cf81b2131cb274785907e210c3f3915710ce1e148b750f38bda0ea40ea47ff806a195c1f9473184ca1ffa2a6c54d27951896312873086470c8c94f50e7a1e6441487384332215233e1468685041e233c98b511b80da0a2c946880990120aaa879d0f321f6107c88d50f38806109c87952318d1648c2879d0f3084244128dbc041236d546ea8d9132aca7594c9fe56cd8b8e1452b65c5eb27bd372e2ed8dcaa7770dfc9dd51b7a36e0fd2b64d1bb0bf55b1e2ce8616ad8b4b2c2fd56c38f461e0ab60c5cb038545662e3857122b14f66158832b27b15afe1bf8272abf30c841dd55d38d22104a0d7c5c3035d568e3ca95a2ab3b0cd4ace54398b9e50e2a6cc33129b14f7601993dc838f0e6c0e3557d8662574aabbc5db2bf155061c09576aa0f04d4aa051e78b6e541a8b9c3a122e50d7e2e391e6869f0d7c01686c5069e09fa04ec06d01394da602093689adf56ac6b74839873a20e247dc3a311f551861d59460a3e30db4abe50c38bb647c42fe4ea59d4a10d4761509585be45ac16e5087a12a430c84356bd86f21dd2b3bc377036534d669a8c3aaafb55f40d9533982664ce2b24c0d72c9159ae8d093c6aa6f035ca9b56378d3e1922aa9c5dd0fca1f9c8a8889d039a03ec2ff4e61ac6e59ac73080fd1d9d399628c85170e7e4ae272fd5531cbe399407e8ed6ab7356e4b3b8e6102063d82b5dc2550d85345e33f8d16ad435a7cb5056b98bb647f2b50cea52d423b0a72fc0f301ee397ab29d65311f9372e6e585fead6f0d4c1a482dead470794b515529870a09eca94827ead6b17443c356b387321f8aa6ec38729b9137e15a84dead6310f4874548f834a523a8eac37723a95abe36d94c0a98b53141e156ad8f861dcab55d4e90d995aa613d804f01895a9e1f086450c761d742ae56a586da06cab4fd69f21ea109488356a383d209eab50c4231d5d5a7e218843d21c15a762da85b318b55a6e2da85b317c156461b79590ab5356a492856998d8a00b299cc4e526712a1eb4c8a8b054e2a1ab4cc2a9054a2a7ab4bc16d2ad13d1613282631e895a5667a80fd19a95a4e2e891a9013e472ab48c66507fd5a3e3a98c76ad1b454cacf568b86da0dac54b56898732563ab43c3a5074e471a568c5b90b6a16cc5685685969615845a742d1870a0b42b31c5b50b66289a6e7c5db1b9d05161c3814500a206eaa77d66329dd5a0e1c3893105c20b7c0f294c4ac330cdc0a19618acdf0794b375681816e29cab3fc2a9054e25a2b3ec56525dd59ee31a86430dbd4ce61599338acf3012c1fe5677ab7203dc07d8e84aceb1cfc16f4ad98b6e16e42da8ad889bf1cdc26f5227a44e4f8ab39c5b70b7216cc574567198c22e2c8f78ac6acdf079c11c566da1fa44542188eb8a9c319aca70566b81ee03cc72c5669acd259ac77e80f11d0959ae07a80f91cb159a67b08ecf01fe3982adccf592b723fe2a29c5dd28a6072ab33c0b9016a29eab32c3972a25598eb318efd01fa3a12b31c10102063962a77cff929de39f2b23d64718ed598637f846aacbf106431c84e6acbb014413e565b82ce15ec2aa565980ee01e4ab44b438b6e16d45a156578b6e16d46315655870e068ca82d1972a0a0d92a9ec3372a793fae14682891fd5594e43385fea12b0a341449094a1870a3c86156518c7218b43a0555f83ca07acaaf48db8856236aac7c36f2b1e491aa5bc1f7296d557e32386352abd41d6793826920e9593e2ee83972c9b17fc3f881ccac9731c42b38c56ac930e7ca494c9d8b6e16d42d98c9cac8f158463854558bba0e5ca2a551f85c21c54acb951eac8b133c2668c7cac871c1411e56418bae14d29cbc6cb06f24e5a55ac8f322a2092c1d58ab4ac7f006c007814aac1319143198746aa730dec3f391571ad654e40569608ac7b04f40e1563b8ce21d0a9c7c5cf271d344e01a8d128fff02243ff9210857b0cb419982bc80b7583402d8648ac73030409c81baac6f3bd473e80f11eb11aae00886aaac6b06040ea40e58022003c073405b80b600940725633866e07f40478238ac631c7415e562f855e0bf61cd82fca723179406d9390ac5b17348df5623a85604c4b119466aba7057cae948a7914e46028bbc36f06424d248bb88e6ac57055c093562982d601bc0cb41478b9e0e2c06081468217035c08554eb874253aab13c5ef250d573e1d595ce859b0da4166562586d20dac5b75623a8ee542ab10c36f0eed51c68d4947723964944a3852158d364852ad6c62d2b59587e19c940eac3b57ec4725593848e0dc43d853918dd257b23bcc3750ef14a4e31c9292903b) (q (ReplayFast.packedGroup 6 0x154420e8231044e1e745168d5b1c9e33de6fd8dcd1aaa382c67b92ba9c9f108c6bc479d841a154420e85a10b4e1e746e9c55725e1357621c843f1c1d1e761068a8d0aa208c4113879d1b0a35cc6d18d4d1ada10d433d92bb1af203b494188b1248a36723cec07507ba0834546822700920d842d585a106b20d742d381e529360a6c0c4811d03aa00ac07580ab270a368c3ce8d790cf633de0768651227908362a8841d19ee08342a19204841b154420e8cf711ae01c45468231044e35747278dd30cfe4b841064e4f887235e2106cdd31bd637fc7248e451c260bbc1458651117608326aecd5d0aa139361778e0385162f1267bc55119ee2a32682cd051afd37666ec8429086a382a6ecce1f0846383a6aec41d1ab7012433983fc9a6734cc211842d1c2534ce71084391c1534162168d8a99ef35fc20e8423109e35e255dd4bd1ca52a3611a8d8e8aa308d455d8a8d0aa2388a546cabb046a33dc07682271baa37b4909806d26aa4a7c918928d050a0ba47728521252a39322a8cabb046a33dc07682311c02089c6ea8ded151a356c3b48d051a4e0a2403281a1041648e433b82e90aa2393a682c235044e08c455d8ded07ba33dc0768e011baa2a346ad876b06c216ac1b185a106b216640f28ee70536393476e86850516083468282ef242a393a682c66d0e112a363b58069268e0bb4946867704162a347264abb99ee484c0768231044e1dac1ac835d1ae21aa445991bd1a660c4c6ec867f24123b5c70187690b42169c6a88d051ab201bc7768d63157635542aa806d0eca4a3434a8d5e95771dac2d583630b4216640f283dd0d3648545c0866d0ce2354c6ae8d611576355c22982e69ddb35642d085a70e9a0bbc95b8557041a355414593111abd3b5e904867f1dae35446828eed1ac60bbc94f820d1aaa0a2c22b93871abd3bb696f8d5500da4d54918928d050a148494a8d5e9daf19fc3b58e0380d24d1c940820f251a380c7038285179134ce11386a9116646f476b86770cfe34cc5164ed799ee35c407687691dae376496782e91dca3bb434d85518aa21d92776d21301da4a3496782e9041e0a143af876b0a4210347764ee5846235cc67b80ed2472368a6ecc2271ad934ce11383dd0ed61da40f28b810c9237243388dd9260e05ec6994ed79dae106c7724eed979238a2772c2271afe01b46b64ed7844e08c476b8ee51ad93b9e1ac82311da20f7411a876b0ed20d442d0859903ca1a5c9c3864908a619b438783c70c2a1d8a772cd7305de368a76ec45301d6518c9024ed98d2e1bc276bc093044e08c41ae8359062a30ea768c457268933de11a88b10d52363a627c62d0eb52f2634a86f097031dac3b481e507b619cc3244abb8caa13c424283ec951b0a143784a2d8cfa19fc6e649019c4a52f470f48b59c8252f4718479d9ada35c49048d088adf19443278e1889a31a2c0d091690b451296ac5848509a10c961c196c2810f1becb6f8bc90192021c72c41b580da330a043c0c91dea1bec37b86fd09a617c497184a5151a46ac7688cf7036a3d3479e8f1f1e6a01b43288cc3050a03ac2f6856f010d06d60648cf71da246ac32681b51e823c8479b867d00da330c3528285116622c407591bd242617b41928f4b0adf182c51643258a9e1b04773817b1ddd06d632680c919ee3b442f88ed71de6021e064867f0d4a22cc45888b5116e46f44808087111606d41928f2f1e76153c0c38ee4864b484c33f81811dfe1b0477441b581920f3c77f8ef70ade0edc192879d1702313c0da8aba9daf19340648cf7235618143058ed71df628b603781890cfa01b43528cc311620a1490992b501d648c40088021014e14842d68183046215fc0ea835306920d648df8a2d0b5e081c31884e69daf03247794cf79da233dc76b8f1b08463c6276bced71df619fc326842311763b6276dc26524213b6633f8183031a3bb49a38f2a9daf3b5c211842d1e653b5e79784391e753b46427804b07fa0fecb6c866f0b8e08ec0c396c70a3133de79e8423085a3cd4b6c8f46951b129426992e301923bd437d86f70dfa2a3467b8ed700960ff4768864b1e7a3c7c33e8ed29da34b8c76b884f0c9a3b44786907f1da53b5e77d84231df13b4632692e304ca3b4478d867f1da53b4633e842d1da23c74769c8bb24113b46302818303a62e8c06c8b0299ef3b5476c8edd084610b47698ed7109e52bc3058ed10efe3b6c13296e2951b032426984bb19ee194c788867f09561a9476c88b304ca478c5464f118ca63c7c78d82650cfa47ac5464cf789a633dc78f8ed91e2e12ac42786511e6933de3268cf71e363b54255c065095533de767864d00ce3bcc255c2891985129626992e301923bd437b86fd24ca089c79f8f111de219f406484bb0ca61a9445988b1116e46f48f1921311162a341328cf71db2019c912840d094a12ac796804107e64d949ae4f2d8be25b7479a8f4700960fec274856e951b2e3c5468b9103e248442d184750b860dcc01e93a7091d3c461138f411e7a3b5478882650d522e4445a80db0456208c79683b705553cfe1138f49085a10e47a08f3d1e223cbc132804b07fa0fec33785c71e7e1dfcb71c76f17653d261138efb08465b747a38f4b1e66012c1fe83fb0cde171c3bf8f490ede2eccb70c2651e255b76b6e804b1df15b762bf83fb1df15b66025857f07f5) (ReplayFast.packedGroup 6 0x52fa546c461109d2256226884e9093230436647658516346a346d28b0d1919b6033849f2449199e90791ad25a918ae01d8e3e8a1f128c409440b80c24b32184c7690d3a0c243ae42d58856361213bca8d19a2108c667420da43a334c2188e1e84030204a4d4121824218aa001c2d5000610749458cc0800733040018277041a0b5411481e50d3e2f2433881fb0402102c6c786a911721f246a6805d1bb5102e6c78035081603f407b850f19e24944690450f8a1e367435488b3237a4a8c67a92511a49102e6fa8de70a1e1aa46f588491165000e6bc800305aa07943364277841a0b5411481e50cce09dc660869f17922e04325840b0d4a22cc8de88950ec933060018d7e912b00d4907427780060b540f282770cdb19cc5e48d7e84ef083413b866d020637ba13bc8950cce000c16a876b0ece07945e48e0b20f233bc13b8e2497931dac3b483dd2c6d225600182d504521dac3b481e51c46392c1ee869f1791199e106800305aa08a43b5876903ca19dc5c08667112a388c72583dd179319b4324489585aa08a410686771702199c33d810300061dac2d583630b4216640f28de31bee37bc1ee866d2429199e33387658206377a333c61f006a12141f891bd11661aa4205c1031bd908361068cc480631a643b5849f0de20a5c6604003841a331400182d50452363a017c35106b218441e38762800710c435482d500062e0434e876b0ed219cc1ed922b086222c490988b90f9200c401792af1b4500c6218867d00c222c4909840b093a365a017c061011200bc018866719ce362c9c2817f1a85199e3338cff112a338a333c667112a39249c28e3c8ccf35649c28d56800722b45e48e19086219f403080030cce52a2001c85710aa1f2c45c808900064a5c0188ced1c2a34f416dc2db1a55199e29082d5086201843338d530622386c9578e130d5222e43e48089006205fc69e43118ed21a7418887648ccf14843b488950cce386a5e4cd790862018476b92b2942b1da4333c69d0eb50bbe3b482ee85ab0b546b6456f8ed2562216ac20d05aa3312177c69b0a821d6a16ac66705aa03b445882ef08622852177c2d501da22c4333867f05de1da43b3856f1a5a1a8c5e484430d5115be67e856e9aab194421e92a68adf19fc2b7427784ee1b7a2b7c56f0d450b5602f866705aa107421e8431109e377c705928d0d1a385a68cce391c3e4e1c6904bc98c9e38eca6a8e2a85ab0bbc3b487671a5a199c16a8d551abe017c33382d51ae203f4458928d2412346c1428e171a3233b404f8bc92502354c03b8d63256a382a6b1c76b1db12f2670b876b1792386a6afc05f0cce0b5476b8d558ade4e0a67ec7690ece34b216ac2d51ae133ee03d80e885ab017c9468cfb05aa040c71c42d599f6199c5c082ef0ed21d9c34a80fd1abe3554a0593cf05aa358c695963b19f9358e3b487672c76394a16ac6730ed61d9c16a81f70dbe394a6aac6670cfe017c9678cfb17021a546aa8d5f1162484c3a992309abf040c71e4d5597021a5c0818e1e9a5b0b54b1d4cfb80be4a3433392091702346c142867f142a22c407e8cfb0d2e1a546968d1d1c5a33bc940809f29c63552696cb810cce19fc904805f251a285445888b90f9203f467d869524264b3c177820d246234b46af93850ea633fa6afd2091c925a546929281013e4d5c6ac4d2d8cfe1b0499092af1ac605f46a54cfba42619cc6968cfb270a4db404f8e451c524ad436080771abd285635486668f3b1a5c711468d8ed60d841ac8697270e0a64378466785de08cc6c742ef85de083412042ef8d5e0bba2a8d15f18ad0bbe0f286671dde1a347008551041a1dac3b4835906ba2e0432482ef1c16373401a8e4d0f3a3b9418a8a151c593b963b48f169c9b1da4726875b02da1d72726cdcd1c5a4aa440787c927c50bbe17784251dd9372683d923085df1da46e4868b05de386c3ad875d0a421514174879d253e4a64a5442ef85de3722346cee51c02154410681e519ae199c3468b811e191a366648ccb06c20d641ae868f0d1a0c5466f829b1c9a336a786ceef19a233243b587690c923c3466f8f110f3a3c5e2a2875a9e231a2c03687690eb64c143ae4f0d99920bbe1ac835d0e9a0bbc18a89e89ddf1dac3b483dd2bb13b9e34a8cda9c033b9c6fc8b811dca1abc7004ee7841a09041068ccd1dce37ec21281e50cce1abc3b587690c923bb635a8a1a9dcf1dac3b481e507ba3b9470086672bb13b9610686a104813b7602f8ed791721f246ed4e3f89160fc2718c5090e81376e21e9370951b10c421e8e0a945b193435149d99c7e10c466a4551841a090435781e506ba0d64189820d0482199c2a8876b0ed22e04324824107ba0d741ac83130d6a27645168a8d19be38b42128e1a951b27a417782f91aa128b66648dcd084a372250ac2ef13d127662d085a707ba15741ae83590626276450a87531c0e376c1768d628f3b1e7466a8e21084a384a3cec79d199e10bc705479d884210ec66845518ed25562106c2270462154420e8a8d041a1e749cf8a2c9abb357470984351c6128b6516835d06b20c4c2d085a71c9f15543af4cf79bfe10b46fd4a2d883a4b7c516853f06ba0d6418985750ebd28b61ae8359062628b42118d531b9237e41768ddf1b920d843b48359233a0a6c7018e16945b28b467b4d5b8a1a1d023cec20d151a))))) (q (q (q (ReplayFast.packedGroup 6 0xaac4e48237079d37966be82ab083e40f26a8d0d3083e435a155cd7d0c1a0f6c6a88e01046a08bc11b8ffb0556434c84590d920ee3c6c03687fd01da4a3437d90da85573fec78f860d1c0208d46a88d7d002e00941558de5210242141db86fb2106446c12c8267018e3c4a6f2cd7d055601b47fd8f1f1c0235441ed8de521f644ac78d87fd01da4a3437d912c9bcb3fec78f860d1c0208dc11a8d51076e37941328a032776263a6f2cffb076e0aac78f860d1c0208dc1178d5114061bec6f2912910470a2c4d742ab9ff63c7c3068e01045e08d46a8801f07b6009484790712126425c1328f1b076e200441182ab050a1bec84380e91ee13c7e3828e009e3709942d14eed84ca1342772c5ed0b5d3b6e1d794629db322ec10746838d063c7a705c593078535466a88701209538068258d519afa0f6c6a84ddb879e280a6bec3dd205d358e85b841f215123661ee83db11b23f5a6a8c423203d28a61318f4693932724874842322292726214841f21e925b688c841f21f1252e96584fa909b5a7c21784450876438a3e2c65700820994b558eda8cb710842168ea68c1b183432d842f08420f6c740466788723ac232dc60d0cb60f741ed843b2035196e1ee8e828c1b0f741ed8609a03e40bc2128e8689e300ec49b44678076119c2e5893688cf1824233861b20920f7481d860d00760fd427883df07c216bc2f685831426252c24f849d2799119e1fa8a1b007613c4304860d1db2119a306c60907ea0f741ed80031af236a46bf8d691b0a18346cb849d1485183602086f90dea363c3338d928c1300ec1fa84f109a624745068a132a5e25dc1c591430c120d840018da90e0609ea304c3f51426172c6ed801f07be0f8430485af1aa217b47b780d91295181e1b0800304f513c60d1893687eb0f741ed83f480770f741ed84f100760fd61fa860d0c0e1f146be841f0af918361ee8d7f0846107c7868d8e8c0f196c1fa83df07c2182442686070c1a16ba426c3dd1dca3c3467a460987be0f84304860f0b5d196e1fa83dd20763bb4210857d20a90fd66b183dd07b635e4815901b1aee109c76c901e80770f6c01d83dd203613c47058f0d204210b432d8601113a1f9ca7384311d02407c1fa9157297e45bc391818d2012060c7dd92751fca0b2408f82271fea54e4171826712d9196e4e4803b07b60f7480d84f11c163c34810842d203e10c4740876d03123e4c32d818d2011196e15f86330c8a0f6c1648743204d0fd601d83db07ba406c2788e0b1e1a4084216901f08623a046b587e70fde227447881890c0245bc7c9818d13920b24804403b89e2382c7868f1b084a1084211904b1d120634807803b015a35ac0c487e70fde3e6c44e88f10c0245bc16489c8807713c478d84231c163c3481f842120961094744818d201e417c014801f002e0094780803b1e4206240c18f9b1f86043c32d8e0122f221341fa465b913a180451443f5a2ae38048b7865b07e93c86245870320ad3c6e27883dd1c163c34818843914ce180444e8f1b14653c361ee8f0d205a1c1481d4f0d9e1a109479590491d22401c3808235045e1bec8328fdf1fe241a432b8f209e573c3421286f90e0a1bfc8218e851ff2410411a822f0cae3f5c7f48f21808201b4a588eda9e1b0f6c815870520393b96219841f205d382e2788f0d1dda0f741ed86f90dfe3c8421b8e0b083e40cc7418ff7206a195c11a8fd3008209947728eda9e433c341ee83db20363fd481290230856127434186b91d0208bc7f28f1f80da0a2c961928c9e1b0f741ed8f0d203610a48104f0d883e10d48184eed87ba0f6c815841f20753b96a749276919f01944674e4d887a55aa6fbd66b23dd369e19596969b073c64aba4a2783c2078c3d844f19dda13c453344ef89de204a278ce4d09e215f66d38d831b0a3b6482444f1943615f47868e4d0356005c01280c51bee3b942788a269dcb40f430790549bef37dc7724f1d81b21dca772c0170356009450d80c50afa3934513ca27016e134c77e4df7802e06ac01280c51e1a39342788ee507be0f846798f430c123d2a2beca1b1e3a15f46fb4f1d94ce3bb65198f0d1dda227478dc7e722ae35ac24594be9ddb39342e28eec9e3302dc9d54f17812611b2786cee51c9a358c53385c51ad61f9c44e8eed9c7e17fa772c0b71465358e7728d6307b618243078d791aee460a772c3db203939367268a1a9db3183430391829c9b393470d858314cd3b5e71f85fc9c9b12ec233c3dd07b61ad42334e4987320ef24e4c0a5139138fe2ec8a429c4717642eb8a3a9c3728cc25f8a429c17121c2428a949c031f9c8ab94e709ee45ba6fbc3db07c2171c6fb85170e46047ca984df787b60f84b664df599ce460a6d3c6111b4e376e30886050c1636a48c14a95952a52fa278c4f109e654c26b1c3db2055357e02295008e6319643984d59a18e14cc7e443038cf60a0a17fc30305fd355e02e80330111354e1c093b49aa3172c91e8d438bda185a69ec73d27b10bde24382f68c57195c3154cf599ea412c81e8429205d34b65a78563169534966928fbd0a5240e2692c5270a4a3f1a67fccff1f2613c47cf4cff89ea13cc81345198a2e4fbc28c4cfd8cb23b6a67accf5207e10b48164cf5887e109c8184cef8b8e1852676c04107e50c962e4832499c713a49b94cc18d8235425c0c37b231e) (ReplayFast.packedGroup 6 0x254630c88db250a1b143b38f0d0c0a457a46dc8db1e1a063447048db9e1a25f446d8025002e0314302801f12a233848c1497d92fa290a4d0c32f11c125f64d084a192fa0af41ee902d1ebe128481a49a1857a37743208633003e009407793e112ad25f615e897d093e12747b4497d9ec20af4256904292af1b7c38548db834625f48c185ed1e1a18142f58d5307020af431d83dd003e191438683cf079a08dc1d2875b23a627bc81c801f004a03bc15e88db21963e2c07d912291b7007c01280ef12ae3df47c38e6711b63dca4abc4ad12ae035c4d049ef93d21d4c52f497d870214ae1ac83cc857b190431d82bd14ce14ac4be87a5231d25f615e8a6713de25f423349ef94e20af4533852b0b9600944ead3eb071e53ea4bec7971405251e7908a028a5714ac4a382bd14ce1e94786860b0c0a3b948c1895186b20d441e64947857a299c29587a50c8218ec4a393e10de1251e4a3852b0c8218cc00b802501961b7c15e8a670f4a0f3c387823729dd251e15e8a670a561e94320863b0706472a295c52b1405248e001827892333c342c185c91e420fd46ac452b8a560af45338f0d0b0628cc2658a1a8a57009400b80c5057a299c786857d0f2e14ac15e8a671232248c51b80b527d625f248cc2bd14ce02dc05c8f1e8a573c3477e860b0c0a33946fa42bd8dc2386c295908b14261b8470d82bd0a56422c4f789192356176c3f185ff067644aa295c2bd235614ac6ad90928a570af48d586e11c36176c50987e30bfe251c4f789d5113614ac0bb886b019e57b44f942bd857a52d48d642bda35a386c37093a90f260af44a884b58702507215ed3a90dea46b41d384b5002e00946f2838127020af406396d5030e53ba6f2cde527510af61d481a500521914894824b0579431e5198937131e4f9c521494794261f8c1d189469ab7421c70d91ea94470cbc8cd4a138f325aca264cd5b144613245094d5b897e130c5064d4186a645324fbcd5b05b912d637e86f7241e467425d86e1096a0e8c3f149d587320e744ea452b8dc2226c44e88f310d61e3c3c58343073227bc4fb89f308ea350425744b58bb6431c37e86f7241e467425d86e12d661f8c2ff89ef128e0d0c1ce889b113a2754479886b0f1627cc23a84b5095e1f34067852b02ee27da2aec5930ab9431e863837d2399431e90a86fd0dee483c8ce84bb0dc2176c3f185ff074622743f38a3312c24c4c49b8ddb23de431c4c75215a33a12ec8f5c6e123d5483e8499409211547ae5198a030b6a5aca8e6c6fd0c8218ec8e5d3b50de114761ed83e1027a14728ced19d235546b6320863b0de146ae3cc8a02a33b190431d86f1296a462a8c7cd530de1281e3cc8795140d462e3ca8a70a2bf00b48c1513d86724e0215ec2bd06c9259e1ca83be9213259c484512d86ee099c0d9512ba98e2272894c00306c20d4413d5119a31a07324a8d08b0bb61f8c2ff833b0746227448494c712a143e62dc836d2da143beb6495cc925716e42d9892a92cf00ec4b350ed88623a8a873d31b0bf5436e432889ea1b31e6c92350d7892e0ef2869d4691325431e1c687810db658b4b0450a7897e17fa84bca4312c2480c4d748ab8b7222aa849c5b70b6a28da847c5d90bba255a846c7f10bf5422e2dc85b51245042e1cf810aa10f1e84a0486db0ba20e3c01291caa10b1d0c6f48740a1070f742f7816728da5a9a83dc5d1071e41eca044781871a1b6c3c0507f871a4f5283dc6db239521f6ae6887d09f93e6667f8f98a0ef1734838c7a120cb1b6ca0c50258f42224a7e9c38f0e85070e1c781c28a3b173c28e432786fa0c9a7e4d01b0a6640a27cdc4251d113e4e19a83ce9ee317bcb2d4d8d9b1a4cb27a6d18b03610c9e158832705c13d2e1588327074a0c4a7a4c1f705c50b96172818b05bd3d060a6874d0ab113ce82a902b09e63e8a79fc89d22ae4d2279ec4cd0bfd3cde3a68f358bb65b5a796c78d1e5747342fc4f218f2e29c278fc93b27d6243a786c60d09a6186c3c9879f1aa3119c53843df8b921d9c1ef83e11aa13b9600f801725ed23ee23a84c111f537963c98ddb89e229c26acc5c90b96247650f803b123935460d28ee4939334947e0496d9ab242c246cc5eb0aa9183650d82ab8c1a25b41558f1f11c10aae15588d9085a10841ed90208c1b107426a860c91b3183446c8f1f1aa2280c38283ce91b3236479a496d9aa2280a46cc2ab08723792306c2ab07ba18344b68421087210cc87f460d855627241ee8f2d11b2183411b8d511bb523661ed82ab084e1bfc87686f921de18348538d51046a08bc46c908d04ca446a6a8cd510f260aac79584271e423cdc786896c9e6f0aac795842d1e4235441ed870520413cd61ee8f2d87b6406a795c3db1e420f7480d4f219aa21e4c1558421087210cc1ee8f0d20613c7e11b860c9c030edc7fb4de587ba40c26a8c2ab0c1a0f746a882371bca108421c90309bcb0f741ed9021085a406a6a8cd5105560f7481d83db084240aa6bec5ed1ac7172c30b4d5185560f746a8900b07b610848044d51876e0f6c6a884211fe935461ee8ff693930f742108433205925b61ee83db12da438c21f90de92db10b421390ea855718341ee83db1afa0aac4e4822f046e358c6a88de5211e25b487383b71c0125b687489c90df21bfc4b690f70d07127435c86829c03280c30683db1afa)) (q (ReplayFast.packedGroup 6 0xc3b583610ed20d441ac82370df21bfc35786b1053609ec324863305aa283c4b9899b0dd218346f9463399a633246658cdb0d063362306c0031b860994728457d808246f48f18ced0e5e07d228ec66f17911326001876906a21d9c1ae866313ee5712250c4c722690f861cb836d0b7206cc3f3955312b50f7e26e85710a290f76a6d915329d50f6e00b827f04f6027c8ee42bd849636dc1d58365232600b403b86c5005209ea12ec0170756092c15888372a6606a41a7950300565964ae8419ba9c258443c34029802e066ca5c40258f32318200fc01f004a3d0c2428f32804b122424590e8803f445c7a3848721ed005e00f89130052097401283db0e9a0af41ef89570732005c533879907ba0f8452a85b328a605342ae91748053097401283db0e9a0af44ab8399002e299c3cc8029211e24ac2fe9453113622940a69151108a425c49b83f5140638dc4f443db87be007c250425d87be255c1cc801714ce1e64014908f07b65b5c6e788fd10ce09749c78d5a804b0f7c00f8025094315d430640258e9a009400b8a6712ae27a452a89d10b660da419096d2804b0f7c1ee816d0ab215d401284a0898745cc8a792028943255c1cc801714ce1e6452a8a43135e16cc524402587be0f740b685590aea0af44ab8399002e299c3cc8029211e29544e885b306d217f444d88a5108a00921fac32b26810f7e0148961003e255c00b8a670f3200a484783df2dae23f44338a5f07ea132430043f5803e005c533856514350f7e52f801f002e299c4ab8799143615941ef8d5928a90f7e4f7801714ce007c50d856512ae0e643cc8a430986037c30089af1136229455a8845131e0dac012c3bd063e573a00fc3df0052007c01280e70942290a1efc01714ce255c3cc8029211e0f7425d83df0bfe226c8a888f307ea15ec6a882bc87eb255c00b8a670f320af489883f52d9e28ea1fac957002e299c79a83990f3214a49fd8a4287bf005c53383db07c2598ca1c908a857b00a44b042ab8a6640ba12ec0172cc6299a065c2a92b3d005e786857f1bb6255c00b83db004a295450d83f51bba24dc79093eb0196263c51983e5017a3be2014c02904ba299c2bf8f0c84bb0aac3b381a5005217348c185ef12ae0f7c2dc825d057a18ec3228799073238bc24b8dcf11360c7c3ad8a4313de23cc8b983ad286626ba155c2ab16110f7e49b82ab8a3a00a212ec55f0556286c35a891c805300a41ef8a6723560972233c3ad02ca0cac9ac425d88ce0f7c533892b210618cc2be83ad22da05942c9893714ce24ac2be89570732242476b88a5108a22743f3889b0c7619143ad819d06da125c0d983bf063e0c5c9ac82ad06965824418878704ba1b6ca40463388ce0f7c49d457d92ae0e644848ce087bf06944ab85ed07be24644a3857d2305119e2338a67005246ac319846714ce420c1ee89dd121240ba4eed08314be119c533863314aa420c7118957057a16cc2b084d90bfa413c6c3931d1136128c47991812dae277429981651f8118ce23390830b0a18cca158189071e1744a1683dd07b6582493087870e065982319c4672106299c0148a070c7618cc322875b0f4e1d04837906d13de29c4158832b26cd119e7868ddd1bb6119c1ef83f5143d379643c88629bbb1e4ca1785cb0afe251cb0494469bb7160c786451d9bd218cc32281bf1fa61472287c5e109b216cc2fc889b11e621fc3c6878b0a6a0d0c2874d5ba11638ba256d043095a40b26acc5b51465125e2dc8e2f092e280a6a8d15111e644c47a096d694931ba48614a0386da39222becf0d057a0f74233857d1afe365c24e8a4893e716642d08618928f00a44a349578052280a411c0cf13e519062998ff6851f0e9c8d2405b851e3df2014c02906fe466402d428fa1120a3c865405b8c7619046a886450c66016c00f895723a60af441189f3135d208e00f863b1aa2255c8e982bd1eae3da44118f589aa34f0401449f39fd6558a4c9c5db1e79255eb5f802892772c2453349138abe1832487c795278d242652a856114bd13c6197816512f9042e8368fdb0e06400c1329060805300a427889570c7618cc00b8025018e207c103833928360f3c382959a80770ce4a11402989e2042cb0f83a90052299c4ab84bb231600ea085c339078e0f3c3c983831bb500eeac286410c7618cc322805b121239842ee80850076244c48782a5021500ee2dc803b28b2434a278c4f112ae1c149d444f1867213c41e7491d87ba0f6c78b44f18f260e9c19c802914ce18cc00b87a1266e081c121809327022474155855f09e2264c4f9893a99c327bc6e74a7194e227443978a54895b12b47b04b09a316376a4bed54304e5255e0148a6712fa13244ab4a37ab761dca4abc957208200a453386410c661b7c84390c712af1b144be802914ce0af438587930f42255c155855f14e228cc4c78e3f23fd28361348263217127ce2ed945e92fb1ad415e86410c661c3438487a10dbd25de1d086e901b64ef24abca0d12ee1b2c50f49518f761dda46dc0031fae09946f3402980521e8c3c98d50805300a42e58025002e03142e48f0d0c16236c00f802527c203a490548db857a1904319895681df10a42218ea0805325442f588db07be00a41d29416805318ec322875b13de52d4014801f02f218ec8e9802501de0af41ee8fc72072419c7b68b091fdd) (q (ReplayFast.packedGroup 6 0x10b421c8cd10a3a333a244c2110d4200c4001823a87db0c84ae4431da73e1552184c5a10b4e15bc72742ef8e8a496c28b42d5859210b413b42c99bfe0b1c72342779c560b1c6fd42119b1e084401886b1002e000c3b587692cde192434982388423363c0188da900060d441ac835d078e09dc16f84c9042109de6c78da9006209dc00b86ff0e0a1da43b5955d00060d841a8827b137226f44b589c1097a1b8a13bc7690ece0afcae2820d03120d641a883c7042316842cc87630e0a1852106c003041a36c46e282c91a61083690d82c7059634e20d0c003063a36bc67582691bdd03fe59b8a79162657d459840678006371c1628d4a806300c416a8d8e80630b5400181a10062021411e403180620b540d083ed0b42169c9cf8181031a374a018c0ff1b4636a401880671ae206841068211085a1bf416a82ef0ebe09dc2a2818113b109de2d085a70aaa184438187630766063413b42ef9b5200c40338d050c220cb43b142779992336c394911a84231bf413b8dcd06c20d6417740ff9b5200c4033821101fd0bbe14d8e2905162d8213bc0031b7209943818e2483b3000c6dd826503b108460c68d04841b0d44381860683b322d469940679ae2068401881d91afe35b43b4876700da08343a982111876192c03383290e85083697d923083b3000c0ec8cc9198e337c66886531e2252ac77341d98006368c6b681d90ca619443268db5297a36fa0eccd7f1e2252ac34a8d96834308ac0d08cc481ff33441ea867b0006331c32981dd04ee10b466a80ff0dfa1c0c66e8cdb19b21c4451686b9228d06866d480311ae24a2c11583090006068413b8445086215f47108db91c5a03fc0ee86530cf61bf43818e2b1c5238943888265145a1ae44c69146836b154c64241a1861206846d18d7f036a14cc0c28d4c83430c240d041b5800635a46d18d7f1b16194c957928f294506860018d691b4635fc33d9389251e52a207fc7690ece19bc71840678006194c3278dc4806335c40d08031009623d401880ff0456019a07fc5a106b258d2033c1d905aa0684319857d06c20d64033828505360a6437080cf270e03fc1328e4b1c4a375c32981b481ff4f3457c406785aa068401886330c1a0764025857d01fe1224177820d00ce0a244718b5904ca3892033cdd51b9a019c24f92fc8913083431d40ff81fe0c745c78d931b0a1224673463b9a4e34446948d1d0ca609940368cc315f2130c5c8460d83b20b54018863300e601bc68480fb05df38cc6e886530955076616a81a1006215f41b085a106b20bbc039807500e201bc30681d9053218ec144869901f61b8a34ccb5b01b22bca31dc63b1a4d0bbe16a8031000608ac2d682ee8c7734842148d1c8c1b37546e684291ba10bbe67a820da5c21c2207fc5a106b20bba018c1a105aa000c31d80ff0c1a00c47eb8dbd1b7e331c6dc84430c9a4d4438488b1047a484c33686991a1900c6001879d041a194c11e86a9116622c48f192130fae00040198cd319a24a44912803119b51eae33e93888f3b38cc0818cd681ff000c3ce917d0f563f5c66380ff19d11eae1318cf1020632fa3cec6e302061ca234cc76b0d320a5c37847298006331c1328cd88c770b5431d46e391b638d231dd28b07d90c76001863b063a36fa31dc26504c633e2306c57d0ed61d9c33586de8afb000c1b0835104f245f430341a185aa363c0d08da900061dac3b3857d1fae383c32f86f51c721b8c31d92c511661b7c334860d1c7518ee31d8e0e8dc7000c7eb8e0f008209643eb91e311664b1431dcd5d087a0634669457d834236a46bc86f51b2e18cc33c84350ca21dac3b39389116622c48f185a304b21b7c3348d9d0082478c0fa91bd19da07741e987670afa1ca464086e30f5518ce0018d6887db000c11e42efac6a494a0d0cd7905aa000c31d8657034219d417783ed0c663f5c46d8041290918ce1f68485086a31f21f6c01700060d841a8827b0ed61da46de8e3304ca12145c78979083e1c243ce864885df005c001836106a209ec3b587690cee19241778dbd1c660994242897885df079c33d867f05de37442428a0883430b5431d800306c20d4413d83ed034219ec33f82ef0c6612145c782651b8e0c246d546339c7a0c246e842ef886a37646ae82ef1c790fb6001836106a209ec16a8dbd0c6638ca0d0c65700060d841a8827b07da108c21a843d1fae236c66980410fae1ff440080ed118224242458cf124f234840d0822b1ba1242646d9277045634640d08dd087db195c00186451fae121400187670d4a4d3c459803f237a34c41f682d70d0713a43a246458cae010413294868c77000c3b38e351b7e392c020865f086a18ec3229187116646f48f18ced03ea13a468146458cf619fc83183091bad18ee00b8e4b00061dac3b486751ca618ec33b867f0c92079c6eb463b800636fc32f8767230e22cc306c57d19150b5611682d4863b099c67442d59b520b5437c8705063a000c1b0835106b208dc37f829b04f619143418cdb1c8a38e4306844112e618ea341c90900063f5c6e886831c69242600181031992331c66c8683851609944b4863a8c8b08dc6f58de71996110450b863a863b0d841ac82ef053635c41ae835908aa0c746b686830c8a368a341c4551a9919166cb82f91c0518ee3588eee8c6709942428b9a85ab36a400b87051afe) (ReplayFast.packedGroup 6 0x13a42898ef902f6010432f8e590876489c953460d83ce27440f583150c6a191c3068767210918360d18635002a07a400e81eb004618341b2838f24b906de4e8891f002a07a400e81eb03ca008c7838d9b202a36747ed80c3137218ec80189ef06ca06dc7cf82c512d60aa44da49ef83ce3fb41d683ab2c1a27747b549e9927e035c4ca49ddacfe0a244cc49d1802a008c48f832d018e27424ecc5e9123927464c589ff05523bd24dcc1a313712416321863d0de2583449289052ae2244248fc98b123e262c321863503ca1b7c134491f816a02e4056891e878359941e049c183ce07a4af786f3053509a61348fd904c63ffa134c26904ce3f3a48fd1a9123d241648280d9124926f61a4831293730e941c09196935f24cc4cdc0b51315263e4ff879b14d925ce190962e92d3023c0fc823892c31cf499d482f842620ba2a2c29f0a8a0a624adc65b1d41255e14f95ab0b41254637a856e928f006400780c492770ea4a0b48d391a6072a49bc2b106560b82498c5c3016e47c2495c5bd0f9924761cb82a72a3254da46fc3af11bd23fe1cb836d11ee23f447f87e70ff221140d9877301e60efa48cd4df098e5472489c5b5099a5b42371c3af0dc524268a992029203198c8e047f19e3a1fc425048fb833e23ea457c3810b964b9445783c291b7175c34348b5815a041a24cc499093a1f3447b878a915f43cc02692d6911f0dbc9f983be90fb0db405a8e0d2ced1eee2ed85b30f2a1eec9a446bf8f321afa416c56109b217ec400d2cb09f91e761b68f4d14051d8e08f87e729cd1d262f6888e87bb1e5c1ee472985525642000c8b31162478c076921100024b3a371c5ed11be005c0ea46d18fce455ca73917f0ee91afe1cc8dce812316fc095887c811b0244046802a809b027c02680168d3317242f6838f07864b94a3b88df03aa027c00b4695849637c48d2468d80f61052343c5b30bf904bea73812f1ad51a0e26c85d70a6d19ee06c84750982348a33bc5eb25d1192e35f80a30901005e00b915c8c93005ca62463b802e5a0a319c0171261189600b95048c1b005cb2a416f802e05ba303c017105916ae00b96228293005c0a445a1802e542a129c01704a515f600b950c8adf005c6b74569802e38722a2c017294d147600b8e268993005c9ff4489802e5052204c0172929050600b814087a3005c3684311802e48ea177c01724550b5600b92008593005c1e84283802e1922015c017005509de8f086370901098603a92e68437193c31292d0842319ec92241d983b23a0c2108e8083b310ec217901a80cf0fc4a1b83f2806316dc2ed8950805f122401782110d4200c40018242805f36a401880670422000c1a885a106b216643b3835d005e07641e3876303120b741e1857f0af2060c50a81d51a9a0c5c97780fe83b34a2c6bf84291b0906d602583fa80cf122494584890506019c2d385ab000616842cc927d04360764130874d0369098624480670b4e000c2d08769115e371a10dc0030a4214942938dc70622353a033c01700620844244826103b2079c001876b0ed20d442d0835d0b4e194c13b866f22d6192416e86770d3a1a9c2a988b323c6019c60581f5043600f45fe87531a95019e00b82110ca600c424481d90ed21dac0f3826104ee19bc32486770d4e22dc44588b1242622cc8f1876700060d741a8916b05ba1d2427485a70b421a742a987230506019c16486870a4a000464384090ad21f5c10b85b72d7a2f6c47288f322e50b266fd82c51a7d019e0338e0684ef00c41088653050607641648277041a19f493188b11172484c3e486c11ae60b1c9ee8d6102f63372164c00306ba0d4401882df03b2303a141c26103b2084401880030b5616842cc85a71b7637fc32984c91c42498c45991e3241a35148b58e4705924d6c0f8803919e645f4141426183b21224108803104c2384c94580031b76194c3b487671c424cd493182bf059222cc8de91e319da168c27487490cd20a0e72082651bd509860ec8489042200c426486331af209846fd867d0ca622b49318283199a22c469c817b24263302130c6530ed216842d3826105aa15144568e2b05de010432987690ece46f48f18ced0b4607d427482bf0e9219a428e8e248a8b194c3b38cd119ba4cd493182bf116646f43418cec85ab0b546bf42ef9166528c4578e2c85ab4cbc13086530ed216643b385a70cfa4cd493182bf116622c48de921319da1b0427485451a920bbc3a4866905a915160bd8d4c89934a2c24442d59a8e34dc6a5867b0c89076624482110ade36a401882110912132439180030c9e0b546dd82c92516388433e94831c4210a435089d9000636ec0f881d91bd50b5626487230006193c222842d087e4a2c6dc82d519a2387ca5e8e250dfa38a433c8a2d1166478c0f8851d84ca378a264c1e7099237fc67b8e0508722f243378df88993147426481e70a8a10b421f84390c0e15f4306863b17922404699463b8cde19a470a460d9c762aec70c4607887210b40f3860717921834337868d1ca918363468e168c0f005c3b587691a6638ac714866f245515f62a2842d000619e49458d331c5636e48b58d3f145a479490645459c8e15142b7d28b1a65151600b80031b76194c0f3876b0ed219bc8b586491a8a19dca41920c8a3b079c2228431087a391c710851d1c2513260f38cd519ba)))) (q (q (ReplayFast.packedGroup 6 0x2912096c28503ce07a41cc83bd107a20fc47991570f1e1b8414d83af025a25342e09620820b1b14142831f076a254c08288f722ae24bc09689c092a717944a983af138104160f381e90f1e1b84082829a925f58842e08a2e922b27dca444911855e58aa482c8231209242e7b4828b1ead205e034928d20ce4a0482c46098b8647c2166c8170341046e19082af0599030e061838f0ba2008ca7d86db2d4504161d7895c81eb0db41cb85dd21f20efc07a95128187182408d801503ca008c0828625018624444d78ef503ca005401180c3135e3bc448582a904ca27ac48a93e713e1242e485897912de170c26691cf0f3224962ed94589223005401180c313f224bc4c282a92a1d18961c6957e820b005401180c50c12046c4ca81051336269c49285d901b6266448889972cfe0e4c3cc8624924b27c44bf892513b60e4c2dc879910f9269e4d380db1479266e4ca801d004626bc0748ece932b07a40f2838d0db60a02304c023132a18240d049958f420e0c2e8906529f524ce1d38816920b3d5c7b4828b1eb122ae1b6951a8ec70a9406d88aa8c4b16e41b691fd10fa131c4bf43df87320f7a1f9c3731acd0f7e3cc96b88237008c2e489d502350d5e4f283211399076e273939883af15e4aa5411b83b61e7c9f595c10b920074011811b06ae1e0c3bf81d70c3217b44da41d783ce07a400e80230dee0a6c07481d707bd0d5eae081db02360d5c3cf93eb0c6a079c00e864700461d1c1af80e728f20f7e482899b07e50d5e9f58767002a07a400e8023071226c4312411ba7d604143cf85c90ece190c0f3801d00460d248df87830902046c1d780e707be18641ab861a87bf1bdc14e43578c0a482a08dc357003a008c07483b125e651942f6835f0235076eae081e903ca0e0c13c81a082430db42e181b0800b04840ed8933066e18d43238743000a283c4ca8a6c800b15e42f585c707be45640be93df000a33ba0edc6350c8e076c3a18121126629b450787632a62047c8ac899594a257d44e64763926604840ed876314da283c31a86470e8600540f2802312d6456408f94e70fde23c4a5f86c50552262c062827c8ec729b41cc8a0f0b8a18d4323874306da0efcac7883f12d61f9c4ca41db94da076c49981e50ec5076e09082dd0692518c1c281da83d707a40f58d951b2e0d92481d5390fe5235e26c8090905f0ca441747638f2e1714b4495910e4620fc3b182e283b751e4b3f4121926618f4323875b11ae0e645078a5b0bc2285c2f08a6d0b8a240c507839906da076c9e8895d2912234c5c089dd0f3a47c441e814d02aa19548a888f313de07348e290a1139a025c3a8874f0d72048250bca6d03ce07ac18f8319062a05341a483ad05ba25744e6961503950b760f581e505b9235e4998a0f03ca29b452d89e523021d4c47b88d70fce525c4c54a0f8f2e29b2504c5ed002a07a401380231a86490c37e895729c9281e269924293ef20f48a888f313a127be0f381eb03ca0cacab4834905bb0b740a1955e93d316dc86c49ddab1a0ef24e8c7732b5e42824dcc14d0a6d2656a73811f22b11d062ed878e866716dcac742df8bb217ea0e1c5d1038506864ca833303ca06841a4899503d60b7416f86350c8e503c0a18740932b06844ca83a912b926560d08995074e26aa4cac9b903420e944f281a1072227340cf8994937306841c885e90fe607341d386430c7a079c3788822839f1ba406f81ce932b0abcac9898a84d31774a9b41a184d21d9cb3d82691316005401180c7034109a600a81e9003a07ac0118269070614344ca836492db34944b64269931609a453686cb145d25ae53689cd0e5e2942134c02d232e09a40f381e5067208e2134c269067257ba134c381002a008c061837d046e0f3c37f864703ca3c0c8088fd904d257144b582c720c126d6073920a9363005400e80230346265606194b8902f07a40f5837f2d465a641b2460986fe00540f481e50046559a1a0c8ed11e2205c42295b506820eea0ecc1d90c11258e2f6801d00464bcc0ea83af01d124fe1c580c6824f0534093491f8642247a474c1e703d623a248fd5392b950bf63a982fc800b18f400e800491af17843cb93fd2a7223da31dc2af23691836306863b1f5a10dc7d3463b884a10ac7d4460d9cde39b420f8e70836f067c2f381b68a270534aad43238b7606de23a9362825b258c1d789b0820b079c0f581e513a204b439181b7020a0c4c191817b05c50c8e19189cc820b0c8c0db8085025a1c8c4e8891f03ca0e941d683ab2d6e26d449f89e9132a25ac154810529d50c8e09689d1123e00540f28023018e0c8a286c1a30ece0e3c8cb43239de20b1c77b41b793a259ba096c9d1123e06dc09683a5075a0eacb0683490646079c00a8023037e1432191d60d06920c8c31a81e7002a191c01187470276143606183f39de63b3c4ee8ef48647583431a80150c8e07ac0f2802305ba1d0ca1580c31de23bdc7678edf058a27a2096c1b713a2247c31a81e7002a07a432381eb03ca008c1748315062618340618ce71de23bcc6728ef7249a13a4191850d0a123b7c77c8ee30cbe34043fe880501da04b494f83f31df6107446b4323923e005401181b70c1a030c67281e90c8e18d467382e913a207ac0f383150626493477b8ef303ca3bc477f85131dbe0b140b6860303320c6c1918efa8a27) (ReplayFast.packedGroup 6 0x1dc02a916b20d6193c02e856d00723a3c4278fdd00664d6c8f188b303e24fd4831869920ce07cc931903901024b820f9c4450862110c82990390402411a0f8c84f1fba017403b916b20d600e4747803326b6478c459880311aa0b1c274850b0436111482940398ada00e41138fdc80731cc4829856d00ba01dc8b5906b0c9e1eac03b916b20d60b1c9ad81f100723c248be81f320091eae8f188b311322732398d36b00ed1a8e1318fdc8adb017418f86a1109e08ea02ec07722d641ac327901700ba3f740f2853f09d2142c118822520a640147478fef088a017c9c188a3116222dc83380ed1116482407e8f6d1e124e1c0268d250ad9017680b82631fde08ac7478033200a1a8c03b817d1f8e017407e8731112d1a8e336822b1d1e10c44e6466d84c63fba03bc0772009194e3368f6c8a5b4a2c7f740778a5a024c03b89b48a5b3a3c296905d00ee3f7432987c911725264427465380ee3f747d08103208e53544279039083a102a03bc6531eda14b482e8fa1007a1a8c4e0906300ee22cc8f193750fae3c2412c805124a101de747905d00ee1eac81c407780ee3fbc82e869f112a274c34f82970d7a1bc24e0ce8f00ee3fbc82e803d03da33f440291e30f9222cc3d590390d3e22549c48d570cf23f1c83394ad263d225620e82e68f5710c43d546a380ee3fbc82e889523c622cc4e086a32071270603c9332912b4dd43eb93231e11194e296905d112a3f7432989c101ee3a3c226845f2072411c336928f26a1274e833867927111a8e329867d0d45270644a8fdd0a5a41747d0803d00ee3fbc0798f09138227369459038938319f4329917d20c6520c67e489581ee3a3c11380f71d1e14b482e8fef2412203c42a8895207219b4823845f109d238e4719038936b213c7ee45318a62401246ec233202d14c60818531208d14b62968fdd11ba2a3482948dd8a5a3f74a67855f04660662296c2631fde4014296904708ba3c2411780fd1d1d14b61318fef200a040c1178e8e85ef043c3ec426380ee40120f9c26520c501de0f98e8f00ee40e413190291a1e417433f865305ee3b4c7b642f783e63a3c03b903904c640a4025844d05ce18b41fe426385ee098c82342f791ba3db40f98e8f00ee40e42969067270e107422c82f720ba3c2433f93248a5b23747b681f31d1e01dc81c8685136a0bdc784932520ba116429649b580ee40e40f98e8f00ea107421a880720b9098e46e8f6d008207cc747807720724d4c48f905d20ce098c3eb87fd23c603b44598817258a3f1c21c8ed120a5098e12c826324f23c2246ec077207207cc747807503da082403280fb208e247c83391c320ba16b446e90529363247c833480ba08e4d4c34541f3901607cc82e480b901640a432f805f0cfe10f432288a30206418c83389af8dee411a405c05f00ee40e40f9905d0cfe202c946920920ce3db49c388e388920272405c033101603b48f188e326ea33f420e88979e1245f4831468b81ee3db20f9c077207203dc7b69353013b040c823407780ee02740f98e8f0856109482390290a631174191c0fd1e1107ce04e80770d1607cc8148041083e10848239053046e405c191880b23c622a2191d34703063f1a0f9d4cf00ed027603b806d112e3a3c2989047064640a4a5e845d20c63c240f9809d0ff90c8e03b88971d1e100c19148978206411c0198077112e1ff4454ccfd0e02418a44bc06d013b03b494686fb20cd01de82e809d0d164c9c03b409da0ba07b4104809c80ef41740f6820900ee0276218842d1d1e16b482940779e12194c345806d1b3e22a4747803311c603b444b8d1b1eda0a1404f80e900ee3f1c04e808891c7194c45886a49153194c985865981da4d349048f6c8a631a2c4718f6d0a6241743299351264e22c49a68f088a63238c7b685311e1201149a687fd26d240a4232917d20c608dc32c8cfd04ca405c01e81f11f420b1c8b5906a8a630bdca6790288a5b22a4191c3230306414c11b817b135e405a191d039046e3f1c32f8d9f202e221c83e82ed101637248de91e30a5a14c4685935d1e364d2c2608322935f4cbc7d049a782f63e824cdc00f08292666365939a932f0e3cb5a4995865e1d7a4c2c10f05e2056a4bfc24b1b6d25e61b691fa92df28347924763898e1d8a341c5610d0525862ba896092a706948bd465b885e196a359c4351c991a6633c8a2c8afb1acc2be447b8bba11ea33bc5710ced14362868698929b0e2469e466d885219b2499c66324b924be2f481c886af0d541ab491f88a64b8a2b4c2050ad1242e290967c9073178441c4649870e1922411c7972d111c862ef953e8b0f0de4a3f457d866e54221dac33723ed0d5e1b0857c85bb0e946f0428f85721c82145c3970195071686b85fc820b262c082828b06fe5a8c4d581e7038a0ea4b06828f0dea208c485428f9fe20a247b7428b820a27fc15389aa83d71d9cb0b41c58d8a00b48cb81e71ada36a414586f503d5041608289ff1316079c147893322521bd46d44105931604140e241e986da247a0e2c1e50c4a18d40f381e90c8e570413e827906920e1414d89cd0dea1bccaf7823d030e1d0c934410583ca0e2c082836f06d218944e9812d866e0b72082c1e507165a8c3128105038a51e41d5812d063e0b741ab412d83ce2452082c6c5020a0e6409683bd0b0e179441f91572c42)) (q (ReplayFast.packedGroup 6 0x35f2013c17d004d00760618001000a298c31a8647018e1d0c2e581a103ce079400e8349037e0f0c08c896b219e009c0c581872c864bb2013c1e703ca08ec11c870503124bb200ec5ed03ce07940ea8a0915be060c11c40018186001406380050342046431e86350c8e1d0c5368027000225ac00b926d0eb5000600281a1003a0ba431a86470e86046401389ff07320dbc08283bf200e0004085898a8003079c7f0868903ca3f3c32e800504b20e2c00096a304221bfc7fe4105820a0de43a682a302160ef418f88e91355042e41f9157278e28ba013c6430c6a07948018fdb020a099412c86df20c100764f2863d0c8e1d7400b86350e8604640f3801d004e0794100900320da07cc08287a702f2042c107c5cb2851080631a86470e8625ac4ae926d2aae296a0f9cfed05f23f120d0c33903420dfcb5181e703ca55ba002c1e703ca00140d0837f04b25a8c01d81051ae2401c16683c50dfe08ea002c1f313fe030c00241f393fe030c03b81df2a9907c62f6835f0afe1c1467741df85520412096c9090ef9046650789fe822b177448e41118b6e1282011c5b727a64d2200ac5cb002a008c1e1893f037903761d785ed15be35f2063c3870259027626e85710aad02261d781ea80ef263c534406783f6514202fc70d0d7a1c3a01ac57724e100ce1018632802f005c82e8033205200d42119039083a017c32888bb002e41740199029006a10f47478435208e108c81c80671fba401448f843920a601dc2a18fc7102e0b4a03bc01720ba00cc8148035087a3a3c2119039083a4bc2033c067202e00d420e80332052005c82e84232072017c21c9053087a3a3c0c181891f8e3e8490687fd01da4d1c2964067802e41740199029006a10f47478439031a414a01ad00500ce3a3c04e80771fde019c74780332052022407b8f6d00f222cc8de91e303ce36846d180350c563c6c7848fdd013e48f402780e9075e168492080c7052a0e2c1b28119022a00e670581d4806b12ec03b8fef00ce3a3c0199029006a022407b8f6d00f2005c82e88b3237a4afc6aa88b12426079c01c86511b3e418c37b90670cf2037481c844f20a6153c7d080fd1e1248f4026822281bb16ec9d794a90952128c26c80fd26c5022600b86a920b901de0199029002e4174328938300ce3a3c0199029002e3b7482e4067812600e60339005116203b403b903900723a3c00b905d01ee3db49c382e720ce1a7c3b28fee80ef00cc81480391d1e005c456905c80cf00cc814801720ba194493186a72072017e00b905d0cfe14b201cd005002e417402f90390cfa00e47f7822704563f7480b80672652269a033c2271fba3f1c035801720ba19f401990290c8a01043288d9f29764c3445988b1237a478c909935d1a164dd42d1840d08ea136478482590bbe49e4329806680bf00e4296405d856e507a01cc03920c6005c82e803320521944802805d207252ac83389af002e417433f8033205219449a888b120f21964784405da00a017c02e8f6c80bf00cc814801720ba19449118065208e228c4d8405da00a005c82e8033205219449c3906711464b1403488b31f8e46f476890530a9e269a01cc2631fba079400b905d0cfe00cc81486510d4a22cc45891bd01da18ac7848231200a405c90492bb1eda3f1c02681831f42211c8294017802e3a3c01c80771fdd005e01c8fef0d46237401c8fef00be00cc814803500ba005c93d880e80bb00cc8148425086e044481c401780723fbc02f8033205200d400b808910a1005e02e8fdd00723fbc02f8033205200d400b903903be3f1c22a807f20a6470c951904720d607c430f8657041e037483141f1806640a41f8854f090a121c7d0906305b63c220efc017207200e47f78033205200d49a386230d0a0fc483386f320c61214088d04726a6044200bc0391fde017c0199029006a005c42b80898f960222088c1f11ed9005e01c8fef253e0bac9aa888700ba3f749189233002e418c37990672922401200bc05f006640a401a81df0cae1ffc1f880170f8e4f8a06ec0391fde1bccab09004802f11d42ef8fc703ca00cc81483d31b3e13641f385bb106a1ef429c854f1f42044402987ad012a037400b8f6c8223136c0888db280bb19b401cc033205208bc74790050072109421b880b207100e602e8fa104523f741178e8f200a079c07e8f0904021f1c8f181f30071080607b8d57043507ce019902904523f74802822f1d1e00d4454405d806640a41178e8f045a405c80282291fba340440287c901ee3db402e903926a600e202ec425081500e682380391d1d00ce02e8e8f006641740f9822f1fdd07ce019905d00ba3a3c03bc2350d4500ce03b81f30066107410090390cfa0174747846320a60b1c7e386c110aa22e496842d3844e3fba163c05d1d1e05ec03b420180ba3a3c687844d0066417202ec05d0a6241720f8c0f72009017602e903903e2347c7ee41f1840207c47f742018d46401407e8f0903ca01dc10082d31a56418c3268033083a40142558f6d009a3f1ca0588b1242619fc9b9850b20a61b04471420184021a84042824084373f1c0268f6c840307c43508085048507c6802805d03ce07c419141f39a2a41aa0f8d0390cfa00cc20e81f11f8e07cc8298ce310a507ce019845b013907c603b804d0d1501760198449208e00e608190048067) (q (ReplayFast.packedGroup 6 0xf5c5108921146a0a0c6a984a3129e267c43a80df0dd221ac25c46a589fe16ec27a856314151a8e3d286488cfb192427f83d307b20f549808381023e156c27d887510fe194c29a819f0ea6250a090c12114b9194e1ec83d70bc2204a2d5c3d907aa194a27fc64909fe4a8452944ff926a19f43248a530b5615fc3d2861b097613fc518467d8c92048487993d1029a294c52e89e706be17842a787930f7a23e48c0461f8bc2187a2c3c5bb091e379427d41218af20482285c4f50b0e142c50545878996131451044ff8b861a8a090c649024217ac3d28d6282430f4c27a812109fe1e9482a902b274a46c41fd905f0096111474844ff8bd619f427f8121146213d41eb891b143a37dc4ba837f0f4a4ed450889771339142e2608a1089ff12ec28541218bd61e4c6b184ab146217ac91a867d024216ac35189070746161c27f46a387a60f641eb819d016e15a227fc4ff124e291c1e983d71b051a869508a248cfb17243d18616824316c430b812109fe1e8c48b85c313d913fe27f89390b8628d2324c1211401187e1ec83d50c3d18d63cf8892813b17ac04e4121824228c2294c5292389162601785ae8ae3104c20a862d001e0ff225ec7af26ee5b02090c589097a04842b84589897a04842c485ed0cd9162625d895f07321a8225ec5890c6a192441091d1015a29bc27a83d30f2e19f44a4893d133212f44aa467d8b8213d41e983d907ae067c2f487d5106623bc43293c7091e25d425e89808c9313d449a86490b820f641eb819d0cfa17a42c887ef239d16ae2f485aa8d43161c520469992ca161c52345898bda18d40908cef0b8e185c3c984bb0b1224d45378a4123a254bc4c64685a8ca059c94484dd0cb3155434d82e68c931a6450e463589ea286434286350cb2172c32489288cb304842f6866d14ae1e5c27a83d70c2a12ec51c86592a5e25dc4948983134a0a561c59143017e0f0c06082948cdb172433646358d0a1a843cf86850c6a1a843c985bb09ea19645378689126a50bc4e746a1824213d46be865912691a6632489388d170fec1fc800f26791a261e983d926921cbc90c46358d0a294c31a812109ea0f5c34486590996518c49a83af1afa26b4520879312ed1a163428a528d13158c52e468587ae0f644af819f0b7617a43e687f31e3a290233ec6491291161e06c85868cdb1e7c30b46598c922862329c40b26f1192626585888c8f18bc2404643a85629ba090c1210c85140e17485028c8b1d7c00b46438af2257c2f6916d0ebe005c52e875313cd18f69a184fa824317a409087930f2e18f40cf855f07a60f641eb85bb10261f9443a84f90e4629bc9f59261131a47bc49a41218bd2067c1cc855f09ea0f4c1ec862907aa0f5c2bf81210b96190c409840b107a217c43a88f70fe642843b9863d09f6047c2bc81bd078602b49bb8367091e406c1df88cf11a23f92090c57f0242170c2dd8928824315fc2f4819f0732157c1ec83d71026102c2a187e5107a21d447b91c507a60f6449a8a53024247bc50195cd09f2047c4c6831f05e2273c391838527ee279a321c4f507a616ec2e08a570f3e50248f6902a8c7b15fc529463589ea2862319c01107f9188e4cd83fa89eb134c27a43f787ee51ca27ac58309e9140e3af8753002d13d627a86230a0628c42c484c1148118ae15388e68c47257c97689348c3f102c44085368c0f4f1c36588ed10ca12522d5c5e512a916862f685cb0c3116261e983d7239e170c78c458787aa0f5c2f391d9039915de362899689eb13d42c184d30ae31e7c30d456d87aa0f5c26084b08ad34d84247454f87b20f543a9853a8a87067c1ec83d70b221fec0e5453989a600d2298c36f291114b615395168a3b0db4a8a450b8f4a186a27ac503072e29042f384f50fe6537a281c4d30b06186c3d28a0089ff17142e0892089eb29bc0cf840b09b7170451844a387a60c9439184a3023e4ec449044c9a76e20d2255c4bb0c3512a62f793de894713fc2c48502891307ec3588242890f56943cc95a50f2a31ea242c24b06960adc13d9195009e00aa22dc3ab04260a6c48a835b063e207222ac2f70b1625da227c2eb089b46ec1f9440d8b821e544c9440b87ae0f643e64409871e1744a3843f188ea07343f987f710c21f4c3df848f020e109425843db990a159c65943d180f6232a1e2cf4512dd030e6128cb50e5e32f2020c04101850c8e1d29193287a084c1ad874d2bee0a6a17cd1410bfd04563cd811485ef0e8426386e90fc50bae2da899285b70e3cb4942d586d60f7a169c247054a0a4a166c2a5048e535ca3785868593029460642c785c608d40cc420b871607020fac2af10550196144806504150136165922f03e90006000804c811b0004046429580021b8a141c001115d0976000825c84cb00041ed426380023bba111c0010c9105be000816e843700043034211800216aa0a4c0010291080600085a083e700042b441e7800213220f2c0010911077e0008408828300040a041a180020f4208cc0010a39042e00082d4820b000416440c780020a0a015c0010055030e685865f0f6d01de9568782804f164c0ea401d89a6186a00ac4f5007a0bda002c36907bd00060618001000a06842f880772a99001600281a113fd00160d085f10009000606181a1003a00044fc800580ee077a000c001000a258c00a802702fe) (ReplayFast.packedGroup 6 0x2b424a898c868729742b08a52864b0dbc3ca83990bb616dc1ec86270c4218a41eb88130f9a20f444d88e511ee5644a6d840d02221ddc3c782a90dd622f493b41b98f2a176c2db83d907ae06e495081bf23a22084936834906ce02b439194630eea2394409819f0c0d06e63ca85db000e157c52985670372059ca31946506920e441d78325068601ec074809f03821654937874d0f1a23dc47e915710ce4d2408889c286871e542ed83d907aa0f5c2ac874d0f1a23dc6bd892a808b027c0c88c91008a00aa192d46502ce04ec40f93390322027c0468a188373157c0dc91750b2616544af87950bb616dc1ec83d7033e0e8c3e688f70fe6481a0dcc3250f2a176c2db83d907ae204c0dc4325833e257a0dcc8e52692273a003c007088e0c9452e85b70f2a1db42ed812107b20f5c0dc895f246a0d0a0dcc5b70f2a06e2225c05522d64fd44cb4325926a190c1928a01000e297422385db023e24d409e923514a6257c0cf863c867f259491a8a04864b111c3cc83b30bb624d4003812107b20f5c225833f28560c9452b85b306874c743d38da4864b50ac090857506490cfe3cc85db023e04ec09e8343138a1a9c2d5833f12b20c84a3689de86870f4c1ec834288970f4c1ec8a612856501c08f8a4b068716cc4a58686864b1e9c82a41bba9c2265a0dcc3d907ae067c2ee931c82b30f541eb85d9095d04de2728171026e4be2005c3d507ae17642584007926a111c003800b2856175c1e983d9023e04f43538a2509f621dc44e84f50bf5002e00384cd2856047c09e91a9015a0c945294007837606e422584470bae136c1e983d7000e27b426687950bf247fc44e897110c20e2ca13848e800f175c005800707b2189c310862907aa0f5c1b786990f3619f427f931d067e226c44e88a5068621ac43f9157108a47ecb2085370eee536c17881590fb61f7445f88c70d9e13342b196b301e612c4375444b888e06e4b6a92a10376136c22584db0972132427ac4c7144113262eb83d907ae132435e894e89934c042c983d507ae13d41d4915b029a033c4428a208973175cb6a80ad07a60f641ea83d7099a123c42f886310c221fc4098879113a1a0c0cf84f90bf20534391872f0f2613d4ace89408897175c05683d307b20f541eb8a25099a123c42f887f102614dc0cf814d0b0d06e60dd84db07a60f641eb811f027204f409d844b097202b40dc86490bae132451284cd091e217c4308813113a067c2fc850b12b1132632485d707661322324c121149a28ac19284c1147d112e09d813d0242112c52689c713f61e5c324444b827a04ec3518139023e136c1e983d907aa0f5c2eb86a513ea1e6c98e8d871aea112c6bd46a58bae0f4c1ec84fb10ee22743ca84cd0bf11a8e0908a2b13da289435189be897304ec09e811f0376048425c8a2b144a26fc2eb86490c7a1e4c0cf9313129d12e61c0813b027a047c26d812107a60f6425c8a4d138e13ec324872f10f21e4c47593150ef2261c36286a4897346e42c984db07b20f5c2eb84cd0972257c35ec19f21cd12e61d481d502fa4e020ddc12107a60f6451a8a6b099a175c2da81bb023e04f452b96c509f506ee0908a6b0b6a175c26683d307ae12e42fd889d10c2123c05c8991071606ea25cc12114d616d42eb84cd07a60f5c25c46a78242187c52685bb14551a8e3cd8648892b0f4c1eb86cb092a2194476890e8c0f0f4c1eb8945127a253c3cd86068897112c1fd46998f3616aa344ca47098e1a6233ec5b707b20f5c3cd82a9263a0d0c8fd44c98b6e0f4c1ea867d09921cbc6ba8d871af63664337937c8cfb0f4c1ec89b72602047c4e184fb098e5b12329c3af04020742324c5bd0d1113261e983d907ae16f439784c88c7b0f4c1ec83d70b6618f230fc5b314a516ae1ec83d7033e4c7219fc3d907ae17f42d5889b067e204a2d5c3d907ae07141a1931c8b0f13d44ac456387a60f5c2da84cd0bfa436c247454f8f2a29ba285c793262513fe2db879b0bf913d61d48027260112e6056848f10c24b72251c7990779111e0908a64864b0f4c1ec83d70b0d048632484ff07a60f6409085e1064a06742df865310ea111c25185630c3e16ac27d84f9029a1d4c08f812b0e4643cc4a183271281128e2f0840b1102192427a894921e605342a793d113ad111e09085e109fe0c942df819d08161fcc32987e50d46192427a8447293e57344eb94131375111e192812109fe16fc0ce865310ea2164285864907a60f641ea8563088e187c27d8085029a047c095818f066a273a192c4a302421784351850b0c9213fc27a832509721a9c50589210ac6172c141867c8d4f128c09085e10c9213fc27a83d307b21a9c0cf86bd10be218c43f88790d82172c14193011292047c2b184fa8d83192427f84f507b20f5448d89070ac626e487946bd8d46142c32483d307ae123424786cb015a4e3448695e7120d1a9e25181210d46142c32483d307ae194c42f848d091e1b1436580ad271a24341bf86a5a656579225cc64907a60f5c51a8939271a0a0c0568965091e067c329885e864b04842f0850b0c9213fc27484f507a60f641eb92850d8a47b41928563141635d49d643258c920c9439192850d8a178427f83d307b20f541eb84f910ea21ec43f865310ca14dc0cf848d029a43cc4a744a382421a9427f85bd0b761784351864907aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31dc3cb92470dbe23922b6c5c50f2e23fc8e2454f8ada132227ac0eb1ed50bde65c84c905ee167c27a854f17560a945f9454f97ea0ce41e787930b6e0a942a741018bba16dc1d195531ad6040407996ac8b3f32e43ca82f706fe50743eb452d86de45e4a4442f78a5a132417b8c7705522bfc5d58b9f0b6e1e6cb6742f785ee14b463b836f0b3e2d3464f8397014a308465585e701b2537c3fb91510f7e20f4af686e12c02311c19087970779167e63b852d0b6e1e6c35185db0a1617fc44d91510d9d161e09d8f488a5b13242cf856d0a5a161c350c2a91759161e63a8b8715861e54a2e8c668a5b31dc2968aeb014a1e5c1cc9577184257c43c793fd0dc25804ade8c468a5b0ebc0d2879515da14b42db850b09fe227445287e7108a55d46099179140514b615f83850a5a161a2b6c56d18ed1036aba91bb0819167e264859f055231da2cfc2f7175a05761d7824b07161f7401c86530402086c2cf915a80730574098803885ef13242b682f718e918a61b981b2899332ec26486290d4206ac3be83a70f4a57943a54817928e48f23bec77d169e4f945fa477d899218a43d286a103560ea4af3835f214603243a187d50e8a3ca2350caed099218a4a1792a10faa1df2314cc770c521e5c1cc86a08c5331dc26488170f2e0a1440e86a3105650bc31491d10b821f54ac746298d460dbc31483be905724b453f86e315a520766508797195a54bc57682951759205e63b9591107a23cc3cb8bf522e632b2405c57f19dd20161a495248b8316f42e08c968a0330c43af968f002d132626483b30a011f563ea8c2283371ac40cd947c899332e463b879b2b22210c43384c88fbb0e2cb1c47d7995a2fd429d8ca08a03140463b8cb9278213d625a84f48fab1cbc659477da5421df23e5c71b0b5d1f263dc86868f8f198434347b78b6e17fc44193c68a03140465c47b381d6181c7b747ad87524e023d5c4fb1959181e3038b0b01b62d123d4d2a528d11e8e061877d8e8a400a3bccbf5175a2d3c23d8ca08ecb0bac650474b81923bd43a1c743017202dc5494743972e02d456947318276064a09cc13901825b522fbc4c101b217da371c5e9072e17041b7888f2b1e0efc36486c7107a45444798f1d27fa428434087110d811b7e8a88b4f072e1b3e5a794df195918a641e91510c5253d46478f1d167918a63148afe8d831bac46386888d7b134c3a546a78ed23e3a352c1f722910fc606c84c107e11a8e1cb8b4e8d43545c65042958b960a5234cc6990ff904be8b98adc800f001c097400d800e003234cc0070f51002600380088d13001c42d4687800e217233ec0072555198600387b28c93001c3d646438f2e53d231ecf1d195918a678e8b9e8c4f16f439787788c4344e4083461f98a6134ca46460781ae03645f343478ee60d1c08345f7a31a1dca2fad3770f5e06f2084c0d702121f3c3e8915110c24ee4a9b45ab8bb232b2111c24b07160ebc0d2820529da230c0f2829f12ae038c07082232a6516462da82d585520b52111c5990445161e60d81f3870a07cc0fb86d328a115b61538bf485ef1e542db8bd105ee319a2b1c39910f9153e17b8b9e8a87311c3af95bd002d14ee9c8886f22e514b68cf889d022114063ca85008a17131c65645018b6e2fd417b8cac89ff176c2ff44fb898e11521f0c4cd0bf504561b7811481eb0f8407a80f30202593a27ac79515da2eb46fb8ca089b7467c44e44c9822232b225cc3af11be07540ae8200890b079c24244af8dd212fc9e4448d8ba241c2225c5db097e11d490180df0dd2475a223c1e5053d102e25f86e914250f661cb82a32d1a480a1ebc0eb1edd0f56158832910390f4e12583ab106e553ca769129043e079a1a1c5c50fca239489694be864b1e946a941b98b860e8c304956d2d49001e22385db0372001c2dc83d907ae51d444e8a41214e28c20dcc00703721fbc192834314621e4c8f7898d20e2173452995cd1f26273a1a1c54f088d0cfe9d0848c864b111c3cc8a008373001c22385b9033a0f641eb85db0b2104861ca852c800f04840038a648337023cabe808b005505668c2811a801747e429d4007926a001c1928343064a187c00381b9064a002c0ac81bb07a60f54a1591a928ee04c40cd9465013e00ac03d901a8337176c4af819f081612bc3f9889d0f263c7417c84cf1421056600381b9064a002c1c785d10abe0f4c1ea91a9285a05642258793067e257c7b884e30336406a19fc5db033e0e8c2a1840b029a23dc9e1855882b350ac09894772352176c1e9840f0056027c924946512be067c20584af1eba22743c980d913262882005ca570b661584530800b02b20e641d1833e82b305643cc8a05246a1a220acca470976176c1ec83d712ee26cc51a81590f9a067c25c415990da15b406780d928ca2592005ca470bb6131c6c0840b10da056400586e901b226cc25ccedb12c912be8d4940929c21b149308723015a50ac08f83d307b20f5c81585f50bee204c9b18875144a0f4c1ec85b30a01112ea0483d307aa46a4a70901a8377112c9eb81bb038512563318661132d0cce0df834928c50c960dc940714dd0b2e2ee85b706de1e6c1cb85ff077e03ec0e641b9800e0f4c3ca81b914ba158424a8a250d4237a48e8813d13da0c944df897b073235d469782a9247e0ccc1658d64892b16dc1a191d11042) (ReplayFast.packedGroup 6 0xe3436d800502ee19642ca84e30f0e1d1ca35936f0cc60c12002cad110de180444e88a510b21f9c42280050ffe115443d48998f4e41b244bc5f109aa17c43d39048912b176cb2947d78a7e09f23c1c38d0b2a138c3c187d7237d19660b385ef0cb249ba044c24b0111223e2dc88858b6a2b5a07cd0bd1efe03e474e488398c202dc5634881809e490243dcbb7239e2a6a1efc85907be0016300889d0fce573400282a715490f7e559836d239e0f7c1538bb690b32b4442c8c1117720484557486f95a2591443785db0bfe22743f3887b054e2f6455283f3176921ee1ef800506da2aaa42cc859000921be267856710b221ba296c7f322a220f4296487990f221ec2118f9a90f740c421e8e8290f3406c81084311d0121beb258567000a307a431c04b00aa064231dc3210c75217619b8d3a90971774b26416182d6058442546d58daa4dbc4cb485b8d8617fa42cc2a717dd214eb678bea90a3301c63d872f18e1212e06091a890930e6444d88a52296211425148478716068c1b28be304961bc2419c833271d20d62ca933e90674fbc936482b8c5a1a3c200846c904f1ad4a79481da89a1acc87690de82171d9c2f784dd2c4e12a439985af0d361d74085817708fe33ea100c5ef01c208042729398902b0bac5a042cb91ca23bc478915110ce211416547ff983a310c1f6c36907d91f7e08887aa8a9f05ac2a740c1817e03023ebc6dd0e8d1f0e36d91948ef305ac2aa80750321103e15b81ea80130e2c0df8009026f16cc2da8c9a80131f74004942b026246a405f802b026e1de4b6785f10f56226c8a88773081e033c2bd81890f65103e2ee85f11aa201ec20780750f671354adc47ab85d6324a004c13700121de23becca519160f9465b40098d861484b67800919611de61c581bf2d3a1d963f88c6a80131774b5985ff2c9e226c44e88a501aa455c42288f3238a454489889e92c4214c43888655229600223a5c4fb16911d0e0fb86248deb120431f86370eb91b7e36d89968d9f15cc26a46b786de0f7a0b8c5ef075e456c0ea817104011a8626384cd18b115be2d985b5167512be2bd93f8826f1f741c581bf026e2ca45a08b4b073213342da89930fc6227445286e1104e455c42284af161e092c3508b550ba250ac8d4942d0db61e1c08f81310ade2c6439183ab02362c72350c39906de4d243ba84a316321c8c18f8586895f0a9ca6d83df16aa0da4a168b18826f0e2c0df946d28c60574a328391019e04dc36186a10b6612bc36786b7285a2fec27d8cb08d9f176c2ff88a5108a0da48fe84a3054e0c845e246c3898e133464944af98c22f542578c6a826f17c43b687a70b6e518c1c887dd28ca05740b385ef071606fc361813722ea04ec40f8595017e0114015855f00f653fc6e746c38d421db43a2906d0e5e1ade5de86a389f63072350cbef09f632a232bc4c70c3f133459c460782d64fa22f3cb4b0e5e2c622a7c1610055150e1cf80df095d082e6a0951e811b15ec015808d286102ae05f80ab0b2e082a28ec07b005514069cf855687b70e2caa3427fa73e4a1a010c51d05ee088c83885cd0b2e164c2ca84ff0db613242a783830ece156caf2835504f609fc0fb81f9128e0314010815302f22bb419c8ca10a02157c0ca809307b5147611184ff2bcd140626685010b5617ea286c3732a29142e2ee87c304d1140644e87e707e6308a27fc2f70f42088a264c2f704460e0c3d0855b05ee088c2e890710f4250ac3af941905b652d4264940f03161de42a1861b0dee181c00b87b30f123da217fc2ff0d4e079414d44c985ee1744111930107520e0c3d0907105b60f2e1e5847382fa4bfa111c2f704464fac23984ff0a02132415486a3172e2a4c57f851d173d13265928c6701b21322280c4ff05ee088c9f584730e86140465093eb0e86142c8e786df0fc9142e53f85f715b9140662e8b250bee319a27fc2230bda0bdc9f584730e8603243cf85c927a23c2c30c875f010e005c3c48f04899331745c38ac3146e2c92239c2f704464fac23984c90d422d3c5d68cad09263282264c79f27d635f4a1582db02fe4bca249c0b90bed11ce17b82230f3e502436293eb18ba2e1c05c8c6708ea13042398b250bce036478e83470fe61fdc04288610f7e124425883e30806109430f44738a1a0eb428043c181b20f02204c3af0a19088e1118cb8857749844cb86f5081108a63c9907e8447088c3cc8c768447088c63b87650732229442286a12b3e2eb2111cc7705ee0e3436d82230a9e142c27f889d0fce13248ca80ad2d4a2bb2111cc7707321d9444d91510d9e31dc1cc85db05ee142c3b2889b11e61e3c370889f0fa6227443086db132e068c1c682590ece1db43a58625049646541d78223009e19c44ab80ad053e38441b2829b0576033c1148ca10e8e031c08387090b6a13a435b86c309aa11cc20e8493091e1ffc32b884910951d2e3d58bf48c7b1d0c785426b902a0da41ca824704d6564a060c0c1005500363ef800c8a9f16e42da8ad289932fd4650812115d90bde65d84c905ee153c2cf86a118ed17061d594108a9f0bdc2a7859f8f4a4ea22a7c59f18ee153c5768b4f0f2e18f43f99151120620f40fb852d1845153e17b854f11be4f4463b859f04962bb41cc8797194202dc4988a9518920c8436295291845167e2a782f7285e0a548e887d50b82)) (q (ReplayFast.packedGroup 6 0x149e080aa8ae7087c36944ad805a341c242c6c529950bc615c821f09090a3631891a283d73e0484f80f71d3d02ae3c9800506fe15cc1e3835503d6503c146870304f6024c0fc84bb000a0dfc1e383a901d60e441aa857b032e05342a788592282072c055915115b2459a146c00506fe0f1c1d480eb012656e20f5c1eb000a15cc1bf83c7075203ac12c85f10e3e591426a83a507663fe48068f611f7e01947f496872392493c2569043002e0a341788bbe80cb0a24176880900c907ae0a680050ae60dfc1e383550752503c07583910f2617c438f870d0a9e02ac56c964509aa3fe47b087e3051a07ac587471f800a15cc1bf83c7075203ac2f887b28e1b07e4aaa46d38eb20c62367c4e30eb91aa647a916b0f0d1a7602580470a2d0a3e271828e82e74a2c9cf831880bb05cc02e428f8eae0a3a349c6f9048116a68be901c8b373dac80180f71d19162e00185ae895b131c25645738672001213cc36504f258c42ab40f58b5203d22a2d35f0aa513de03c806f048113b67cc905109ee407a254c5dd211a09a213cc5a70e3e0d920f5c5dd0bfe226c8a8955a835f093405540f589c61c7c5f180c680131ac4b074005800a1e4c07a800904f21b6c3c0907f0e76224ca0487350b62009422f84cd158e31c45ea8c6b0bb64e4423a886d0f7e51d43f3889f035e13b42fd40f5800a1e4c13c838d0db61e0483f94090b2a166c2e6946b26de0024254824b0c4a1f0c012804f0ce2133492080c71b6e1c6407a81eb0722301c5638b290a1a31aa254c009000a1e4c13c86db28121a8401284a9180e2f545638b2918d60e8428644a9800a1e4c36d94090f0241fc2e6859528da03d69758c07158e31c42ed80f518ae15ec937440d81b6035c5a44279800a17c424340f58b72159c877406d888a10e475140098f32001607a800504f2224c0368009158e31ec2068c6088bf0794228427980da0024568827908ab31ac3f88b2884f301b4350800915a203d40028385034a11541258205075e53b40f284510db6176c2ff889d18f6467c56340f584f2001407a845580da00245688c6b0942226c44e87e710c213ec5e68bcf153e11545e544538b9a2582228c24b070a09eca94960284f300142f887430f4d080634795da81eb5abc100407f870a529203ec4dd0aa601fc943406d800a03d4b5784e9001209642f8806d00fa1e9c13c9049200e10742288e9108be40ac94d81f71fbd114607b80fd1ede205c78542018be21e9a03ec4c7099a2ce43318ace80db001407a96af09ba0e1400485f1034a17bc036824b040a0ebca7681e5053e0a6ca9481e70f4e1a7434f86930aa61b3c386406d800a03d4b5780090be21e9c13c85730be25abc3d384dd040241242f896af0f4e415420e946d0bde1374290854508a212a481d807d1fe201b4918885710aa204445c84530d52417a229c6fb20d24a3480344518d36471c229844908a2576c7f88e912056417c68b906c8a8b154c8e385448403131c2668201159d1516229882684f317c426a9645209108061b68201021621ba100c83d11e6162a07ac20101ea1f4a100c7d30b7200141c280090be206943ef84a1113a1f9cb5280ad10f6092c1d794ed040a46543e191e90da615142e9800304060802019c03304f121ee3e9836d0b721f7c25088a5108a042c3ffc89d0fce473c5f247df834a1f4c0028385001221ec12583af040a53b40f2829f2a521b6c3ff889d0fbe32c243dc7d306da0e6443d87ff107d21ee1df82a717d521be5ef840d17d91ffe3f391cf19251f4e3e9800915a25b3c54187d300122b44250889d22ae00141c281a50ffe092c1d7820529da079414f95290d8a1b6cb108af08fff1f4c00484fb154913be2668ace800b13bc002800910de1ffc2dc8373094222743f38883036521be0028c6a8fff00240028ac689df001460344558b7206742ec80b708ea06bc2778890800b1b0c002410b854e259a066c4c7183900160048005019a03d62dc80f50216128444e87e7239e2d02085c5b901ea2d22066ca8315c22214b674005800a042c2dc80cd0942226c479845509ba15cc2c54455821616e406684a1113a1f9c8e784552b9a326a22ac10b0b720334250889d0fce473c60b40cd821606940028009183a11542b980cd1962103464944558b7232a449295cc8217069400280090fa611542b987ff019b0e342e681670db6033408587868fff15cc26e926f0e9a1ffc2db8af08fff21ec25044558ffe1f4c004886f08aa0334552487b913623cc79a486face6128444e915715ce4d2457847ff80122aca3e9c00915c1162e79b926e800b0024002858b098e133c6288b2f0cc62b2a2c5c0090b161f4c56385b90ec91f4e2c580051651162e00487ff072e198c2c593fb15c1162e437838d0cc60e5c2ee8ae1159a2accb6780d929be0da42c587f7123a1f4c3df8aa509621f0c21788b490df198c5788ae10b6e5b3a42ccb4908aa2c3a3ffc009000a2a0c1b685b91692128444e87e71ace2d02331c5b901e9179e2f38b548c0316dc2dc8ac887bf135482443058b7216cc5604005800a1374004857502ce196493784a90d364e7c8f08019001e17c426a80c52cd10016b228009112e03340028c6b08aa2f52002c89700120334002855f0c0222743f38ad107bd03361c683af0c4a1f0c44080cc800b17c426a8009112e) (ReplayFast.packedGroup 6 0x48e09184730d460f1c3c995e7180d14d63af86e6878f11cc00281230d4614d41d4837f2bce13fc1e38273132a1b9e00b85fb8ea62ffa239c1230f2a20b43c981230dce55042fd942b05b611ca416c82d024626644c987a101922164559499382460334416923505ee175c4cc81231326516c27d8b68933753f4a774999905a1eb619c87ac93272a248b08aac90b33c2c05b80b516cd20b609186a316ca45846014795983a2acc3b18b708f23517460e4713a8ba300a373c1230d46301a2fdc795184d14d627d8c02893307fcb3a447995b6517c5ce447798ee159462b43a18b72067426c85610742143a091c6a32b06048a1d0c4990a69048e42c85b9033a17c42ed83a113260014010899b13321e4c24387812d5e27f4391802518e2591c26684d90bf620b444d889d024623cc43f88130fce21dc3c88dc12c8211e423b8d6709f21b9c035833d0e2622024cdc74d08ce24824ccc5b90d42372a4c9c85912ee23d43b18c6a93231584a2f4859ab0621624c7c56115cd21662f88859090e50b45634859958e04eca2b859322da50b4b2b8387037e176c1d08859000a591c35089211e59216609d94570b2645b4a168387037e207c2ed96570d42260ca3282232c8e21642fc498da7222afa4c5d161157d216644d889d11e6455c8c088591855261e3a98ab69303140c626497789f631aa43dcbf50fff140c5e245ab8bae16aa097c91f025d1a8e3518bbd0f321a8c43d8beb285a2a942dc87ff094125d62b08bee90f71a8c5fd8beb098e044444e88a522ae211449a89e90d8a1c8c4ba836f10f6128a4bacbfb0b6e0b545b046a38f321a8c3cc897700422604a1696af054e0e5427d85d715c225d465449778f322604a16897689df131c2774977854e0e541d9968b0d86223c4c391fd08a625da2b3cba70ace2e4a4c3d68b15a2042c421886709422b8489f8ba293071aac9284981876617c424382a7076617c4aa649758ac225d24bdcbb328d22bc24bcc86709422e8a25fc4bf23dd158e2dc87990ac525de2eb822292eb16e44bc42df898e0b7a4b8c57529a525be0af95e892c701b44b1496b86964c0a4b3c34b023901b64b3806d1279259e219843f08823a9a4b2cebb2cda10b475649639d4a3ae24b0c05507f90a068f6828092bf0d541ad833106250b5e0cb82d7032125762e687331159256e3d08f9290730dc412388388e1717343bf870b0e721ccc0f242b7869626f209ac2b7026a4fb2420d53b14051e2691f82428d4b406400b8789202509ae10f92c0835b1f9c13581ac84db091c413884104d90a861218053871e1744a06805280ff0cac35281f700fe0936150824d0265256632c946487ef1d7cadf8016828300ac0a083f690731ba441c46d78dae1d1a453c399114d180e19b860283c7030ca1d4133826604fc01541e183c2078c418472188ea1c8492b94d68407080c0154957aaca4f1a4aac5df287d254e3d293e0929f1e94af3494b8d8a1a921e9c38507a5024639780908da30dec368494981b23dba4a2c34d04a253ea34bc6970825250e15782fc928306848df4245848a4f1240dc81b27f90a069b98280927f3fec7fe84391fe924f6875911508763aea36ec38d0dba019a34bc68d0d2d103e12583ab081d24e6b50884d12b51a5e34b928b053904262dd81088cbb043c003404d8cba013249ac5b72c4124b62638c8c913f227c55f492b985a10146144929a54a59c2194c3292ad10cee19d8d66924f09444744923870a092c491895291cf0d6c1a682e0890702b424188e6924b1d4c6e74921ad1e30d248fd181153a45cc570491b91e6245e5ea917318d5243e8c08b1c921b2c3c3748b48868720f41a1959e9213131c64a4323865a0c8a483c89d0bb11ede26687b685eb1bbc17a490381b231aa47ac799171523ae109823e91d30eac916422184420a72473d40503850bc600182f091c7309c9e38b70916f22dc63548dd86de0db454248db8dc21d34a1a48d5916e2b82469c8b71745233e1c1855a897f12fcb6447ed833a513c1bb87ec889711ec2258ba2918702e405b8a96917b1b149f348b981725a021fbc5cd07ed17662ec88b68d53015435448958f3222523c1c4dd0f0504063ca810089470e6425148b78b6a429a416c5d710591cc619a873087b70cdc1ed4587866e161a45ac56111b5140e2908502892f1e6424b47c3871a1f0a010c005004120be1d5882e8933179424c434186d60d02458c36d13b920b62d9882c915f0e5c469450f8ac2143a3c2c37b0f091f6601e87d880631e54018425d870a09722fdc5b90bf522b61c69580915316dc1b781c4914716e41b681c4913f47bc5c147c7804a112c63540bb8b6a2f92058d16f0e2235aca5f80bb01621b1c36487c6912f130c649488187d20f9c3e3487b863e3632437c5d91691093e126824f0901216661b93c716e9215e1f28f8290ab13ec6494827872a0a8cacf440b8b6a102a408c89d0fce59c2404cf2b22e51ade2db86b68fbf318405c8b8a88ff11fcb5d47d381fa39fa029c20700a6013c0e142f184960bc2242c02d090a0d3a3c3c04b08011d0e3ab96068e3f035c06c8bea8e1b1e545fd46cf8d9e1562206c40d17d6036458740ab8d62031a002c00501564ea2161c2c30f0103e67c480f9020603ec73446d39d2e03c4791466181aa034433042f1843a0bc401483648157))) (q (q (ReplayFast.packedGroup 6 0x23944bd96bd06f21c8c3bb954905c2239c36281ff056a0794a5987088393001c129892704a62b641be80290aea0c4c00383370bba050c2ff84bb06ae0de40e488e52d7a1ddc39186c52a920b8428d81ff056a213c0f294cc86af094c0e487e512f50c4e12985dd1136454418982f7293e018c61a81c9866e07240144063866e018a189c89b22a200a42ba83370286144c0c94217866e07260a183a706fa23cc8a895fb13a2085c1ab400784a6177447180070bfe053e2668b9a800f0cdc12985dd1136454400382f71272018e15883ab042655f4a0083132c6600ac0a6825124960722003c25311c60afc0148859176622743f3889b22a21774274865b0736072c0e68a971312018c0a7800687eb3134135949e871353742e78337028615d426e81950126399208ec387066e0474001931886af0d5c39b88e684a700a41c494dd0e7a050c19b8253234e239c1a982b52b52111a1c4c02903fb114c4a690250f8d025e2b28acc806f16e454b4029804e00a404b83b3006e161208ec337070e0ac4abe80412802568401540978e1a00a609b809700520e5c2ee81fd0abe0cdc1b582a923fa12ecb2286b50afa024c08e94f083fb025c014836b0552499a08ec1fd2be500a601493372a421d9204bc0370712025c2ee811d0bfa0f545d9836f10922df21c4d337171509ae8a9828a84a70cdc0ff9444823b157c014813b0c06159a04bc5b70b662ea201bd42d0053009c1298b0304a600dc54b89750bba0474adb802917162df41fa88d3173500de129811d152e17742dc85fd114a211444e87e711364544adb8389006e2e2c898913329160fd40a6811f063e09ac5be40378bba16e42fe889d0fce226c8a895b70a422e2ca2a913122665a941fa8063021e00dc04b815b0fb6262432443f586da2122129c3f50cce0fd4013884c80530e241958767009224dc39a82b12b2e4c64a0083ab02da15cc01482528ccf009c54143f587ea22dc1b58667116e177442488d515ad22de08e95b7158d0fd633188b684d70ac41d5893707ea09ac18948b7823a56dc2ee8c612ce21f9c44e88b690b30eac4ca48539bee2d023fac093032d04763fa89932ce60474429895b05ee0e9c4ca8858823b264cb39811d02eb1fc4570411d9326198c01381752c8e0bdc1e4811c82eb264ca2e86632ce6513c3f28c6b074e26541bb81750da5264e0138b0315062136a2e8b488feb59cc3fa83a7109a17742fe889b113a1f9c4c9945f12f60f541bc8175156d26561098da693272a5cb39884d0bba17f444e87f506fa0cdc5d991af056222e23fad673109a17742fe88a5108a256c14587f4909b009c437884d160526164c78aec92eb214c5d6495b952e198c5c54939a93e2df247cd2a111f1249e2ee88f998f61edc63048e38b6e16e454c48b995b22162451c561131e225ea2e8ca890b32df41cd84f31745214e2b08ba6909b517c541484b804e2c0a3facb8b28be2b1a386c027266e2ca2341c8b92cce2bea2c2cb4116aa2ca4a7a8b0289e7131c06c884a883b055c457414580a24fba099c7a12b850476b4285612aae3112024c2b1280204cc020c1a9124d009e38683af057e0124a168387103e06fc09d91750b26009c8ad814d24a249e4027814528c616ac1118c9d0be21e9c7488fa320563f7c020905509e6591c5d380618d860b52020d4630be2157c56f85850bfa406420e889b1a26010443f80610d0501261d787f505620594233832b2802496410f946322da519c2ce80e10266063c08e865300924b0417147f58e1a0ebca3187c78dda088a3c2c5b3116a1364969470d875e4532376c503156e1b4e5be945d18851b3e00b8fbf0a6640b2333c3d5156d196e3f88b768a171fc465844f98fea227224cd6a11272213432d866685df10ac883414985ea0e1c1ab8299053e1bb4177873f02910886377822086b7140c55c435786b612641ab444b8da603cc07b8e5c88171b3c2aa42f985f2102c4ad82f685f3102c27c80bb0246001422582f888fb1ad423742f988fa0be444d886b27222d2217cc5b5099a0be227cc40b08fa02ec44b812316810006000819681331e6c1b685dd072a209c1a1883f0f0a45443f380992261102e27c8799081602ec285865d8b6a129a285c40b112e02ea27cc40b01761f1c05d840b18c2150c63544a7899a142a205c1230176129c5a0840b1691129e0918b28825316e42d98a7c81772ef4006c0bb001a048c0948b0e88fb1e4c7c9412991c617745b0876d17ca1c343db40998132073205dc00d0eda21640918b0f17aa00342db88528133018c32e81b0801b00344ad8bfa801b048c0068b0f17f6026405d8793112625d45fa40bb97ea15845f7894d2aae2f1204ccbd50f32114c5f785b310a50036091800d161e2fec04c80b38f322f5204ccbd517ea02ec4d483970bba067c2fe945528a62274031815102ae218443b8bc5129a2fbc6e790c309b21d443a7931d01321aec25386eb118a11f4324867d110213e426680b30caa1242006c123161e2fec2ee852108a626a45ea8bef072e16cc3cc8dcf0bfa5154a29889d00c61f9ca168aa5114644ccb52810f130a04a404b800c91c700149ca887a90b32f543cd8bfa905b131c5e647bd8a66005a351c8f90ea61ef41d041238d46048c5de958317a91e5631c95c68dcf0e0c8cc447391ee0f1e8ab88e3182d) (ReplayFast.packedGroup 6 0x54bc6544061899a24b2006c023001a001c65b8039875e06943b3942b0ba208441c7813129f609441b2937b0575008e0068039024604b401184c9246a17c43d380070e8a026c2d98c7b00c22eca011c1230d8615842ed85b3004604bc5fd412d801a0b6ca3284c928ce00e436185610bb616cc2fc889b11e646045e28809188500e60068edb099200e409681490d8615842ed85b30bf2008c44d88f3230231ec0a7850f1961053e1d7874d09e231320a4c5610b661b0c3dd82d5176504b62b085db0b66001c06685f9078e227201cc00d1db6132426c85610bb616cca159477249204b401c887510ee05340bf817b10fe227429b85f9080612ec2349644825f20246584039875e194c0ea8131007216744b3412d875e50ac2e8947723520e3c08f813129f613f4128872324c225444cb409b8e5e41b2031c36900c500a60038b70801b0034014809b246a0524096812e8293026c0b392350052003409785b9000e158c5b58b9d098e128444a88a50e9a21141f6805f16f1026e014800d0136037ca2e8ca70bb6228ca2f409b813600a4006812f0b5605245ce8ca7114611e20a4c5b928ba12845d2889b11e646045bc8165064504be5c2945d18c904b62b180df96ba13ec5ce409b805200342b18ba680532b9c006c5b30052026c00695cd0fce227445a80df246a128463540df894232b2006c5db02460ebc0a4812f001a0594096874d029e037c17b414f8bb6001c2b088b528be226c5b4887f0741052600392350e262d92006c007001a2db4a2e8c1a801b176c003856128be2da40068b62825f001c111899116c9037e27f88ce813700a40ce85b307660db406f81232b9a04ac3f287e90fce23cc414883f113a0fb445a822302ce176c1cc879d1e6a38bc2ff88ab0e820c7c3a686810abe49bc26b88130d76126c09783ad062e0ab4418809b050e1bac46288c90492223412d87550e220b3a097c36d0ac6042c5ab40df8052037c0b281492b9a1f94479812f1e6905262d980070ac62da42638895025f1d3402f40df8b66037c095879d06421b4a06fc3990b66001c43e8b708053052401481230b66176c06f9235130a04bc2fe889d22ae4d2416e8099153104be01485db0b6626142fe889b11e604bc48f8aa2829300a41cc812306d20ecc2d985db150e13bc8fe405f866250f2014cedb0052017c11140298b663b6c4c286ed00522b1c2d98edb0b560ebc4c285fd02ca136444d887f11e604b43a6878b2c822b8424e850e825b0cbc4be4029800e00a41b481651db616ac2fe88a5108a1afc251874d063e50f2014ca8900520b5208ed181228a0fb206fca8b13162a7a04ccaa722c22b8a031c321114d017e91a8aec8053131c55640278ac2008a006c6a32301001e0138de900be003415f8007024600a45aa88531505017e0138de903fa009a014c2bf00520036031805f15b2003202fcde9004d003615f8007023a018c006839f033e037c09683790132017c563412d98f60f6465840998546209c096883d03c2026457040df857e001c06f800c823b018c01382bf000e0be400692a115b20e7c0a4811d09e62b820a4cad901bf129c5cd4063857e001c006839f004e0be439e94c1129a1b140318de901be052441382a304da20f40f691512a92527c18f8ab723aa30fa0a4c94d186a24a4a4f40df857e001c17c8027129a555c5be4063a04a009e15f800702460be42eb802700c62c0c5aa87b71681018e15f80270292001c17c800d01be018a0a4d5212ce5037e29089750ac211ec64d4063857e001cb24800c804f0afc003812300c6009ca168a8280c7009c15f8007001a018ca1680df0b660c145488827107a45449018ada81bf0afc00382f90a42009ca16898500c600341cf85d7292617f406f88a5108a05244138abe82930afc00382f90a42009ca168985001a0e7ca4980df151d018e0038027285a2b4415f82f9001a0e7c0a483a5056214844c283350bae018c2fe41498a422614568945302ae2ada08ec7a92a59009e15f800705f2175c2908123004e5a14a2f8b02804f0afc003800d05f216e401385b90356228cb24406396be226a014c00702462c0a013c52112ea5922003c0070052009c6f48a8300c6094c003802710a62d52031c0071095017e6fb8c60800f094c0148143066e001c08e805f0992018c0a4814f0b6e0fd45d9414f872e17742ff85fd029e072413581ca8393157c0a695df121505260318397000e017c26480290286047419b82530bba226c44e88a522a2455c422949f039a033c3af84df02920d4c9b3872313d20a2c5bf4063800e00a412985dd254223e45c5405f8052001ca6e80ad02864a842e7833704a617742f8857509ba4e3c936838907c60144391873f0e6e4944732814d03ca0bd40a486b5018e0e443d3870700be072c36284bb0fe621848ab84910ee23292003c2530bba00a400383972c32018c3f991510fce20f40e482f7042e032c4714217913617f42b2897b17260d0c56641c990b200a4129800700c6454441e8397019622e2031d619072e0ecc19b85dd028617c48988063039a05340678193031e0bd42ba808b08320bdc3d3875f0f7a40ea003c2530bba00a418981c9000e1804b0c84770bf9001e12981c905ee001c2db85b907aa555c55c4007874e0df41298313000e0cdc2ee8029028617fc25d82170fca)) (q (ReplayFast.packedGroup 6 0x77e01d80b30f32301a05ec825276502ce10d82cf0f2602cc47a800500421e0436d907f0e4650242e6879905a902ce10d83430436009405c80b3059e02f43c982bf04b200e4a0486c52716217c8a887991e3a2ca205ec0b3043600942da82df0be60c8c167834303be1e6405e8c7083bf00943c985f1068622f40ef43578f32591a0efc5cd0e161dfc26a87390e661ad40ef42df864651a43f3889d05be0d0a137c3310426464c18a87b502da4bd210dc0b3296a0b3a059c03b01661e6413780210bae00ec3c982cf0f021b6c83f8723281216c42e683570ac2086c55e83e1113621ac4c643579582316c1f987e510d64e4463242d5ac8e0b54563426f807602cc01d88f506e217c42438793054a091c1ab9409004a1b142da80b904de206441d940306850d5e01d88f506461d8c1a1c79918d50c8e3cc8ac68627261c57643058b9e58f217fd13b0c510be61cd850c85eb527c62142b5899a24220d9c0250bb6224c6388c6b017b0ddc2da80bd03661fac43287ef033a0ad2170c54f284200aa15ac2e1056a36ca170c5b9097d086e2b088d683a31054902807b03a1074e10d81d28123136404842d591ae31c2167c7930be24ea424342bba2ae073215ac4eb11210ab61b9889d29a2229212ec32b04b901261958048854715843c24281a6ee0a020fac5bd03e90a1e2908920806f17bc01b406d8abe01b2099c3830265069e0d3840e8113069404441cd8f3624d20bbc0bb1775057e12c815e82eb0eac17f40778f2e1b8a026c69b105500de2ba868480531da403b4023807a0132006c15f0052008c00692a1006e07341438177054617740ba84cd28b255d2151c00715ea29cc1f987e7120e2bf20bbc00715322c140bb8b72850f057c5cd40b18fce455c058426b9e3a2e8a0bac15f004600a49508a9682bf05d40af85dd0d86516a0bac0230052057c950888f02e908461e28fd682bf008c00681cd00524a845418b41017a0842014c15f174e057c13585b300522ecc9a4897911dd09ae135815f004652d45cd8b610a862e8a10bc373042d09ae0068b0302bf09ac0e6815f196e16dc3f88ca882bf09ac0af426d912e59cc3f88ada84d7003400385b3039a1d14135826d050e1cbc9a488e511de45444798867054617742ff877301f6400a151c02307020034a0d8b1d073a1d04a0e890c850f16cc2858b5484db309c58c85dd0f6e305a135c26b04da4d2447787c110ce51a4088c11115c109b60e68af128ba32c2135c0070f222aca10bc5b30256085a133c26b20ea099cb70426ba10228a4860400180020662129ca7f0ac229f210bc5dd09f217f20e6d61f0045053e4878b4e8047053c011800d0b6a11520e2cc7107ca315a0a7cc610047094c0a785dd004616d40e282171e7a0da42da83970bba226c4529151108a44c40e69489029a033c5be831f094e57545b041c58b6a053c01181c484a7008c5cd42178b6a17741f6884310ce3cf20e2c0072d9e2da20a7c14f0047008c2da8216838705b48b840cb8bb60712011c0cb004600340e18b41072e094c9368723194a16dc154958e84a7001c0e185f10e8a305c64d88990e5e32920e1c02304a609ac09e81c3015a0e5c64982a9123109ae12981372d9e324a129c00d168105660ac8252842308445aa425b8ac2326a129c3932bf1032e1b5800d0bb60aa411180cb05162474489883d22a223cc898949f029a3cd43a68be500be30fa065c3990196210c4338814842f133416a4211a78e1b2c476886527162d220fec6bb0dd61ee446641ed866223aa0eecc1d269232a201fc03f03ba1a6468041cb9e7e22d20e2c3990389057e0068b4a826b057c09a41c9a1421b8422d41778bba04b6266812c828323dc3f9889d028217f2011c00d02ee1a842ed81ed0b7207242ff889d0fce072c01141ed94ee2afc55e85b50fe105de00681770cc616e443786832d4a1f9c44e84a10c3e17fa0bbc17709de07b45678591151d07b644287f082ef29cc0bb84ef05a9072e2dc87f083932bdc59091ef0fce22742ec8b228357053445741778b7216d453d414f801a2c0a0a4d15111e60506294955a822f0c8420e40cd8296069c08b4099a4ba59e428d4023913e3162006c00d0046026495092350192033204cc00d0046088c2f7816725120ccc04c8141098e133435084ef0ac62e520a0cad90e9a176c2ff88951021026600680230132088a066c4ff0c7902662f78167251215d426e8555034a1d9c2e691f3013205dc09a865900f6029c0a040998bde059c94481a50aea13742aa85cd0ece47cc34d875d0c7e120405394648047008c0068821037e0d2ca838349027a4a84a0385f10f4e1b0c0a48023001a4a8406680990051033600680232542501c2f887a7104206fc1a59507069204f436180cd029305940a4858107bd033600380cd029e3184635952f18f5053e15482d5023a1adc2da8c40819b03340a78c01180654bc604414f85520b5435b85b51831052602281d0825f0754093c2af0642049a04ccb8b023a2df2011c6c30132008c0038b71089e2e6a096c44d0bfd026654b80238bae516c2eb812d075237840119181156e2b5c04c952f15c102660b283230131008e47b87e722ae008c4bd412d958e223c16a40df823a2ada04dc475272d008e56b93c7152d0036006802301be2fbc8b08ca8801b008c0068ba71936) (q (ReplayFast.packedGroup 6 0x9c09b83990282125a0b4c0d5004a176c0188027022a0e645788ad91152050635f90c3063e236a06ac0d5004a01240a08e09113623cc8c0815f889e30fa0a0c025001a00143af80490062261c00b4137806204b206ac025001a03541cc8031004e0094447961b2185048e36e960112ba079208ac031158d03560138031296a04b2021c025004e288c00640318062010c0138025001a057402481231686045406a8137099a133c58a885d165904de1cc85d7004e092c0128dcb0bfe1d4c44e8b11163e455c4a581cc81ab04540218399004e0094006815d02462d0c125838b01aa04dc58a40d58346035208ac0430092009c012800d02ba048c5a1811d163a0e6401380250cae0452091c027004a00340ae8123028216d42b796af16290506012800d0282010c1cc802702ba195c0138025001a05740248dcb02931d4c58e414182461d9c0218399004e0094006815d034620dc58a85b5026f133408a4123808601240138025001a057408e8b1d0ba200940068005004e0eac45687c32c024b6410d4115ac361f8a06ac13b06564c6400188e88087009c012800d02ba012402180d18a062c72021c025001a009c0ae941b165100c60218049004a555c01885b5187d010e01380252c0a0032018c043026e048c024812522ae0e8c01287f12aae00340138285187e3134175924700621c8c2c38bfe808704dc0918049024a21dc43080252aae067c2eb815f004e0a1461f84cd05d6284c44a964f11361a043a780d501a245440a4955b02a214bc40986bb0086045209bc123004a009c0249557026e01241d180250fe2555c0138285187e313461a82eb266e00c45ff4137a96a30d2091c025001a009c3f8824b075657ec44d87aa822b0124012800d0dbe30fc4f18bff0e7a3114012888109060b3c151410184960eac35381e50177092c1d586a7234a087c17881e704f502be10e954e80c352d4013c027009300940d94027804e0094006837f0a4202ec139887a804f009c05d804902460094552844f17c9009e05780bb0092048c012800d07165a6c0808027023a04dc5e08061075a45b408a8894826f00940248123023a00341c580bb039615845e386bf075a45b408ac74d0b26086c0e04027905a2f5c0138bce8203009400680bb0ba250ac456811f0e460b7c5f740bb81760094006837f004213ec2818273188502ee05d80250092048c0f7884310ce0bac42a40bb804a25da024c04901762c3a065c02504a6249453a40bb809200943a540af804a0b42024c0cb004a0034010804901760e8c5fd85b70fe200c41758be48093009405780cb098632c408a80d7004a4dfc3a6800d004209a4aab87f322ae1f9c32e839f033e2b5c0248c3f02020dec6b594bf06fe0cbc1d28245052104962ee8025028102be06580af074600945fd85b703f900c61ba85dd033e009444d889d11e605240f091570f1e1e3401887750ea21d3c35c872d0d8102be05792a10196009432e8c6107ba3292065c0af01960494012813720ee003209bc025154a198c5ea4125804a003406580af0bba009483b96af04d21fe447e8125123a198c1b48ab2824b009448b40cb815e0e3c0658025001a0c1401083a32aae2f945e285b5099a04d46e580c10e9a05a41989448819702bc012865d0bba003495096af0092305c1b4891c815f00940928137015e032c0ef826d16b9077e1018020819700940d980bb042e032a057c125026e59cc012964903be009432e96732c9209a43f987e70ff223f42ee839f0f1e1b9406b937f0d02455c279819f001a00843a785230f9a32dc4c78a4f1ad645bca5f80af0caa1f220efc0250ac206ce010800c826f04940ef82f7026e0094aab815f0366506c5e241b38176009464e87f1074606cc5f089a3179e2fc426682cb039a27a43f18dcb0d921b1c39386810d8106ce05d83a30bba067c01281b309b215840e5931d2926514c6e790c317ae1aec0a887510e9e010a09bc1df05ee0e8c09b41fd89e62faa092c125004a003401081fd040702ec552821717dd07f6012800d00422b4432e825b2c9104960ef84c90ba217740cf8025001a123445683a30e4604dc05d969b17de2f944d48bd50ac2136415182d5099a515444a90c3263a0f9c1f481250ea21d3c35d86610d0d04de012865d01ae096c09b949283df0da408541b3874617740cf80250b66158426c87f11b9e524c861931d0ea203440fe40cb8176009455381cb1541010e06880d5004a0bac44e85b50fe20e8c2ee819f06d247ec0658a2701e603dc98b88c50c9219f412483eb03de1ec41608042809300940d94041870a0cac020804905624c64a008202804f175c0128026842f00942b0821685bf16cc16ac025116a13642b0880085a34744006412d83be088c2eb888f004a2b1c0968c60859f1c8c2bb849084370cc44b780c102d251220efc025000a00320d9cc610cba2ca2059d19f156d00ee55c83f31881009601d8799004900ee16a82ce804b1e4c16781df0166009410d803b036623d210dc7810db60b4404440258f320092059c7990166048c012c02500762ca2012c21b099a00ec012421b8f260b3c0ef8893007602cc01285b5043623d400287810db61cec1ab8735281212a422f80ba84370b3c10d82d5a85a077a10dc03b064651a43f29151036622841a141b380760c8c3c982cf0366) (ReplayFast.packedGroup 6 0x73c5ff403b80f2008401d80a50f2e02ca01dc07900760084a1780df184d02cea178c170a76307201dc079004202cc03c942f004200ec58c40b3a85e301a052c079285e008460340978a762d1a03cc02100c3009402dc005014900960028c248043008402d802527a21ffa010c09700c20094010805b27a21e5c03c813d0165025e03080250042016c9e8809680c31484012802100b64f4414180610eda0afc3af8287022201e409e874510a230bc5c28c651cae20e2088c02500b60a0c01080610b9617b403c81110f2635f40bf92f303aa04561a494f882234d2448d88e480f3172c2f681bd100a0f0a030c0250042016c2e5828327a217b43b682bf071604648e887dd078600640b181d300f201ec03080970f2e02ce15380631889025e153879722ee30fc29d8c4280c314843af874510a20a1c84c8fcb2226149c8978583031624ac17690dc80b700145fb80210eda0094290805b0766121c3d382a700c21d7c02090d080c3519c03091d113062082030c005054e0ecc3b687a7090e0afc0f1405b80421db4012805b0f264c4c243405b800a1484030805a804300845fd8025022200145fb8021804202cc08a8097176632941698cb0812f0a9c8e885e1194a32dc04b8cb0822b0094088c2bf01bf172c2f681a3280e46a4a3b879f27d649848fa940881ab1c5c0d040b3804200949e885210ebe0a0c059409789b216ec9c8829308ea21b41a287cc80b7001404b4021800a008465e8025054e0afc29085d1071e501c8d480d50f2641fc93094f92b4e4dbca3594670de204148e9804100b50356002802507660da415f852101aa037c02095e30c5620f447985e127f9037e16d946681ab0014a15811f280e17441538369057e1484456872328d605649608c4b23520eb410d4021800a009406a8793197a001415f81a30ba20e3ca0391a920fe41ec9309409015a0284a3586c5034200a41d4802118d103560028cbd01aa50ac1c785d129f2009c1d487a10795035600285d120e2025e62f853b18d1009604b802501aa2c3c3cb80df1696474458191611691037e06a85e1004a025c3cb839926922394479890d0f1d035606a8097073200941ba85e301be15fc8e88821015a04445b0879729ea2f92088c0d7123a0a9c88c87930955037e1ee8bef0f2e4d24472915111422faa06ac00516a20014012876d012e0ecc24383750bc624745fb40cb93c220f204bc0cb2542025c06a8b4a812f025c06583810f4a156c95080d517de32a40e78c4481ab009406592a1057e1db43a280eb0e5e03462068f6a81972ca401280cb17aa318463582cd1715032e01291d1057e1db43a2885117aa035c27a40b3850e005a04bc027000a1484030d41b07ed012600280d901ae2fa2021c00517ed010600295be804b01045fd8043008200949f591a9015a2c3c5f58b6117ca0aa42fb4043800a2fdc020c02501d61034a91403b81ae5512012c0252c3e167c003403382ae1d4c7a94031800a32d2012c03116562f5c631802523a22e341698c6c8063501c8d480ad004e4fac3cf940900622c845838af705a62c8a018c6c500622f2c5e78bcd09b216ec26081b6806331840188b8505a63192018c5bb11f631aa013c00518f100966318c730b7623ec6364021800a317c5e98c6f1712130423a85bb06e20a94123947a801b00146344007997a00160128027006200340038385049601242eb8021034a0ebca76820503ca469414f80792a52038436286db15b201040028033015a2a54b5282b528b100ce12583850066248a002c041006200340108027004a001c12583af034a0e14a76820503ca0a7ca9486db15b21b14002803b0092175c27788950bfe1d4c44e82bb15710106012800d000e009c99b824b000a00841d7803b01aa012201dc385291e05941958467142a55a2010c00d009200940038027070a008402180410076467c47b890e807700ec020c025001a001c0138031008600842db8049070a555c059812480430124010804101a2010e012800d000e009c99b85f1226e0972020c00d009200940038027266e555c0208663186901061e9836304b90086012800d000e00140248027266e00c40208a8514ee0084b5783990252032a020c025001a0124aab8007004e00c424283d3156d00863b381a7008100360108025001a0124002804306fe025a021c0250042010c3f3889d05d6305a021c0430042018204bc2730a69018660b91cf180d010e0108031156500860108043004e0094006837f00c2012404b919f11ee46042278273187d025e012844f194901860188049004a0034578811106fe226c479918104e62ada010c021008601242eb80250b7200c40968399089e3294156885a8043008408a8031004e0094024809729b2037a021c0610086048c0248025023a00c40af80de8247010c012800d0092001406ac2870c89010e0108049004a0034021802702460094227825a808700940068031004e2b1c4478ad7099a586c509403b80622a0a010c0d5008600c4012800d009204dc704889b113a23cc3f391810282008401d4141804a012409b8e09113623cc8c0889d028245e424b8c348283009402481371c12226c4799181189904de02485d7004a00c409b804900620d6a09bc5b70bfa226c4799181156d0086013802500420dfc26d8e088087010c0b480250b72))))) (q (q (q (ReplayFast.packedGroup 6 0x32d46518bf70996042204bc0052882020e0028c6f17a62c9c62a8c5f01ae132c42b4059a13e3dd402c849f213901ee0f580fb0206398a03ac0050f26018c03d808102ee2c5c03a8c14810300141b48b5113b22fda03dc00517a62c9c62f807581ae132c7bc4063800a322202cc0050ef641cc84f909b1d2a10dc252404180820e2ca0e80410042132402c85790c0e046202cc063008204e401084c9246a44f4303835300b1018e01084c9008204e491a913d06a6018c02cc05905c101ce8228e8d0206400a037c16b031201d41e185950ab9018e01084c9008215ec91a808b01d61eca02cc0eb035d01360028c5f164e17dc63440418716008426481a3008215e42f585cb023206fc3ee8617078605ac3c9811f00b2092c031807b00de58a42ac8555063e169c180840b0c5a1a3c026957909321e7c041406380b2010401084c90bd6172c2bc8617023205aca1486fd044202ec14e808108150166020838b0b960f0c08f8021099217ac2bc86170f2606fc08c942900c614e438284bd00b201cc03d806f2c52126418f80839876303c64581f5190501ce01084c9008204641c581bf0b9617ac2bc86170f26018c29c94290e0a12f402c802f0e061d140b5801b2286068ca3283b104f209c412786750b5e138c07a84110ab2561c045808280b305ac2bc93d1066203ac1748059032e01cc2068f651eae3d749848f6280c74fac020c0050042132402084870f4e018c9368077818641b2031c38b0e8a051c182938f106602fc92d866f095e509417040418ba208a40028041004213241c581a3004e1b7c31287c3009e19c405f81012bc6501c002815d0e8e1c641708215184a2d441b48914808301042438005071606fc020874501862262020c5d1045246a405f838b037e1b5401084c9004e120403b804100c501de36f942b026246a4060838b037e05842e881a328da17bca3292eb0e2e01ec03785590e8e062c2444063800a2c3404b8b3e808300142f4804122a220f45fb81ef1849010600288a12a6e2fa201cc00518950086010942f00b5008601084b500160104010809b00c600e4a4e80770bc22c649e885fb08e64ff2052c583140d01de1428c2713962dc460b82a900ed00e60108041001614843cf803881370084020800b052a4fac6038b19293a1484057853480c7002c603403980c614d2014c5ed0971002e01080390f26354c01c87930082008429081170ebe0074014800b02ba17b41d781d506be35f42d080dd03a205fc25d81bd015a00cc3cb8c4d1962322c1908753080a4352019cc7b18d62e2c63088510135002e005879716aa02cc626400b986a0a1c5948c6b18ae055c2f180d9080a13149df892f0b1e002a014c04100721e4c08b801d004214842049407285646a4014926120f64fac08f8131015a02941c887232b4e027c2ea81790066049458e8b4b16922cd405e811a824b02cc6218c45187e30ec2dd83f0806714843af8c35165231ac06c8032803b160c00e41178042010401c879300c6032c29094d90d2e045c3cb811198d6315c2028110822f0cc49e885cb0afe47444109163128a0502088c74510a240da065c52118f632c4a6c83310d2e322c2028e012015018e1d585cb03460e3ca039261281219a43a386a70496251201cc021096a010401081290072032c088806302ba17b41d781d5024e04b2031c521029e2c7447b806322ae0aa49a48b0323a22d2a088c11116aa31342f683af025d044620493eb163a044458140cb86d200842f18117024a31340ac8c4523a22df462180cb0e51056639785bd2692208c47282a922a223cc5be89d1042a0462092c5cb071e4fac3cf94f91292310a01cc129004230d40928b2902ba00e45c58c6112ae31ea092cc35230223f43fc81248253008402093d1075600a4094815902be17840b193491696474458193c71681058e1cc836911ca23c447988450f1e4ff4370874d01762c0c15483bb063e50d20afc04100420eac014815906d202bc0af872929ea20f44f08c9282bf09ac3fc88fd039105669e8802116aa02bc5d9828b107a45444508cb0815f0eac0578118828348f46db4129804201041d5802918f605048e8812882834f4459483a30bc231ec638934911ca23cc3c786e1017604a65c5812918c102ee0d1838b228602fc05d41378e3a1bbc3ad40298b96068c1c7940727d61e7c4a2802924c21b5ca04412d96fa30fca978c42825354bc63541259206071a020c005184a001429083f728360102088c2a900c5010600280410a420fda06ac8a1195d010600280410eda044406a80c3194647445d7952f195d0446ad1804081ab009c020876d0042035406f82a90221048e15486cb01720d049e341118756084c19887a7219e1ed413787192b89037e0028bae81ab00841d581a30716092c3538009ac02084c198800903c902ce190894280830014010804102ba00e465e4041800e0014020838f0bc2009c5a88baf055202cc18280ad195e17dc65140b3800a067c65a84d9195e22843fd8db3194502962e881a324c25024a35864b01a901e610995d6808300142e885e10a4201e4af18041014a0da41cc907f0f26206a052c00518662c9c114891080f30e2c0d180210756092c35386252c0207ec0f2403b800a2d42010c02100f250bc5de8079285e008401d828307022c643d28c1d0ab6) (ReplayFast.packedGroup 6 0x3a9c21590e28377165c43941b7906a50a20d9c14312e106be1cc881a8347014493f419f8a961bd42d7419ba3da1f5a078ce8b1e0603c47b3417d82ae03e429d804280ef1e9c03b40098012058602d81608013009c02d804d012e002406f816f816a0aa4aee4009863e05bc02180e1001200ec3b482b92c0a0af40bbc38d090d05be1b6816f007653ac3f987e71ace055a0b7d16d02de164c3c9907f090d05be153839506da0efc41e88f322e603e20b2c2b1004204ec1c38de9285a132498c951f02da0c64113818e81c30eac10981651b5a57544af82b901c250440cd81e480ab015420041699112053a061c28301ad001600280c282c700141644161800a578a0afc005163505760028b0c82b300145fc4157800a328a0a7c0050ad5051e0028c38828b00146194141800a326209ec005166504c60028a80825f0014593412d800a317a094c00516dd049e0028c14824b00146024123800a2dea08dc005176104660028b00822f00145d04115800a2e62088c005158904260028ad4820b00145584101800a2b9207cc005195d03760028b5281971ae434488c1118e49dca8a86ea8133160c0cb402d875600b41a7824b2c0203740f286a7013209d43798213066208ea04cc33112fe5804016824b231203740f283ab1c22035415c8847069e1a9c1bf827d01f2038408486e10426581c3a1925904821d3420d82f7029a05eca6c8183109e026408086fd0196041408840cb85ee045408887970195045608a91db1a59045689390fb0846442a080c0f912fe03841d59601005a03740f2821305724964a6c824b2312384406a884704fa0424120817b2c0e060c04c841b0e1e1e4c67a810082131bec11a94ee820b2b3459a856d191503e6016827d03f2580406e81e5057225fc109833101f24962080d60501fd03e60b7919081bb1b64b09402d92fe027c06e81a3071600b4033810081eb027caf540dd81ba0d2c4bf8dad102d03764bf809f04965aa4016c6c50db200b408040d78b9645d401940d58ed21dac06340c183ee0e148c4824d263102ee7f987d31ded02be92995b8813700141fb4097800a2bba041d241231102060208021066e0f6c09d84c90566207c3ee80bf0182153c045818e80f73494155801680eb57d4622403380820084264804d0b9600cca32811528c500ce02685cb004213242bc808100f600cc26e80ba8067013401084c90af217ac2e5861728521c1403d80530f2612ec02087450bea01d4019926b00b20aa45b88b93174e2ecc397902720b610e4828408180a6013401084c90af217ac2e586170f2650a4020809700f6020438286fd29f203ac1a4834d05364a2c0e185f50932020a04bc04d004213242bc85eb0b96185ca14870500a6013401084c90af217ac2e586170f2650a425d804100f602042fa86fd0066070c0418499127e4a2c15382a9053a2d82041c55118ae2e4c63e8123191501ee02680210992172c29c407596aa2d045a4952f160501661cb83bf107a20fc8a891571142077465840338fbe00ca029c021099201342f585790cd9013601084c9009a014c02c8075090e01dc9c7846501f101de002874500ed01d602680530f4e016601084c9285646a4a03818902f60164049809a80b3125437f899701ae0372029c0210992014c05780590102035202cc7a700a7013402080210992068c3b385d1071e50ac8d48495280e51dc05783ff00a64984a04946b26de1d1c08287190e021bcc16d95a728ca201c02c818b02fa156202cc0050106512caf1806300f6025a029c04d00a61bfc4cb4053800a00842649407009a12543a3871500ea02bc382872328ee0ffca15804100a646a416d95a7100e15640b6817d00b101d602680af280e1c1424a872328ee0ffca158041004213240c5817f05b6519400291a900a60e3c2e8876703460b6ca7d80a30a7a01d4a308059abc601ec02c4075816601d2057c6b50099023600287a2810349b44108145271d0136040804d00820084264808d0666121c05740818042132404080f5011a03e62e784dd0aea02ee34e8832811b0014046804d017503d60498081811a013401084c9010215d406ac0050177030c3a2848720d90206002804d004213240cb819902da04f4af18080811b01343d340818e8a030c80a404da85602040c59407009a06ec020802700c602ec49f4081809a501ca1580210992020493094090cd202340c4817b01b9020602080210992020416d9464810350ac046817b0f26010416d8081008202f47f9408d80820a82026d1a9015a501c020838f0ba20084264857b01aa4984a04946b26de19a4082874709c649bc046831f004e001452c804c81ab008426480410f26023416d9465015f009c18f80ae811b00842648093235251dca158131011a028c2bd94070ba21d9c0d181970a924924236409ba81249841c785d100820084264917d271e51ac9b781050ab2569c8f0404d800a013404d8399077220f48a880d516a102be05d800516a202bc657406d92c601b407a893d086e43d207ac4432d610376a3587470e2a105c2ac40d78d5a11642328559271e576c3ab874681030014af195d518f2020461240bd800a565205dc00514b102ce0029254815f17a41e0409b800a589204bce95213610dc84f4083800a1b1405682572a4e0d941c8809700c603e404183b716a2)) (q (ReplayFast.packedGroup 6 0x27426e91590d36145c8f0800f27dd0786219806283bf12dc2c684b2820316f42e2810083bb4a1c26e854483b713fc111941905ed01ee03d89c883b315fc8d841cb8bd607720e4c005202900d630e803480af4a2c224869f04c253bc02b81c924a2020492041c98d3e098494584492b7107065cd82a918c106e667a8062836311a40b7c1d900c501b6036847100c504b6031812d119618320b1c5c900b5058628892c70531057e2028062829b0eaca2141478ea62df209ed5a3000d04e623781c900c504a643c806281c30cc407040ef88d603bc03141218932018a08cc3e500c5042e053851c80c7046462b806302522cd2031c1a500c62b3408c8c5702720e6463e810b0242545c5ee82a9075e07cc5c9406398fe046462b813900c604f459a8c7d0a762f7420482951916190c5c9413d823204a462b411980c6046456687ad064a2cd463f8bdd1e3a1fdc3df939118f90466031813d1726253c59a83a30232322c1bd8c7f2a2a31f209ec1191916171405a8c7f18fa1b2ca0188690fde35aa08cc0630b9241c449d8c7d17262cd41d1813d159a0ddc08c413d80c617248388b9318fa0c9409e413980c6077c9f58b9318fa04e409ecbdd05a631fa09cc06303be4fac5c98129166a10240b78acc82170db46b387e7107e0e641de831f02161f9447980b7076604e461d800927a22f74ae78b3482774fac0164139876646040dc83ed04462c4c76d8bb4825f1e5c298401b882618e431b801a825b07040968fa908863eaa096c43d086e3ec200dc4150032006c0ed4129872e31f40968129159904b603183b301ad04a61b68119aa2a31fa07fc53f2129013608c8167045608b4094804d025a50a42f5880b0c3617243c983370e8a53bca70806d08e203fc0658072825b04640b3822b045a0c1c104814d063e04bca77812d0a9d013608c820f06720cdc026412fa9de357c028806d027a058c0a383a32ab60abc17d412d813e56e2094c22b2b7208b4183931f0e1104969d081ca82470ff4b6d83fa82331444116822b08de0464183875f1a6a005a08cc22d0456072205fc8bb257501e61d5807880df037c020d3a900825afc08c806f00b60e9c05f411980de4ea43c9803b0232010a037d23500dd046626180f8822f13dc13240bf8f2600e4012803b012e055c1b9957307e501beb5f809a808304e4950837f00820084a16813b103e0cd426480bf2672153c0158731031e082c03740cfab9a468431340cb81960164428839700161cbc0198af12b9a1f948a894df1961002e65b800b022e1f52005cc9b0bc232dc02c80cf00162144573879707320474af894f502421e3c6228ba72c362fba08bc0cf00662b9c4288cb7022e179c76d879717de048464d4117819e21440198ae7196e01643cb8ca90a5a2282067c059196e00143d280cf0bce045c3ea85eb0af2358c6548c9b15ce0e8c28641178016045c57340cf8f4a00746419235129e4b5c6598ba7019e326c3908ca8822f045c3f987e707e6326a08bd49f13423112065c59f000901660028c27183e16f402c87930ede30740658ab3022e00746078c1707ca11d419f9574819700142e580590f26309c9ed80210fa9016608c8c1d182e016429d8bbc80b3309c4288059182e53d45b88c1d000a307c1d7829501962aca02cc5e700b200cc5594119983a309c08c8c1d000a309c09185e701b21e944a983d68247253c08ccc172a5e2dc208bc4c1182d04563d2801c819706742de91cf08ea1f944aa94630fa90166613885106de01644288397184e307c39587250b7a0dbc4e5887d054e2dc408a8bff178623fc2b690a1297e1a04065411590a2309c1b7800527a2179c08b8bbd022a0a9c02c41178f2e581208ad49d10a104462bc8190820b17a445740db81b604941b6810481b70da41b9811080a70514013404981d63d64006c0490075001e00381b1000e014c02d961f02c2036c3e181cd024604a4006815f0552046408a81170a1a2a5a006c12f025a003417c811082c3001cb0f816101b7016c01280db004d058606480070db60e344a38053247a058402d94510dba026c1128231053a56e437e81e509aa41fc3c087830e2a15ec2c985570aa60534201803b01f219ec0ab4161ac3e05844a3923d00123d6c7f980fb01ee40349ce8e7e82c305843e180eb24164e747304161ac3e058404441b1ac3e06c20aec119054a05720e7c043054a037a044c0c901723bda029c0070dce018415f8053004e0afc004839901b6025c0ab80b70c120fcc3c987e7107e390c06f87c301121e04afe937a81b7055c07c84c1012e010c05b85c3054e036c17f4145854e010a094c125055204a2054c0a906c9048e0a282a9024507360648ef50173230c05c8114835b06741b480b50359072e23a84c1091d05961958164839307240e681cb039e3aba084c631189d02e605c80b50211077e3cb8c8a81571abc05541dda5b6185a0d8d42d0065050662d80b7158101de2438076824f049c2df8140824f0db48e781b1024e04ac0a041d38f5e0fec025819483a30db47a6810a839f07342148ec2839b07240e5843f084e3ac20e5c44308820bba0e4c9652cda111421790fe838f115c97841bd8b2a4cc201ad273006a0ffa077c1bd103a1acc07740558cd601520e0ce6d1ce210d473941bf8a7a597a0dec81d037a10dc20f8eb0837b) (q (ReplayFast.packedGroup 6 0x3b62051c79508250256002829e80d7061473b818b1cd6043c19880070eda016c0358e8904363a0404a82251cf2028c9bb91ed04f9028e27485090fb23a3204ace8904423a1410d8e81047a07e40fd94a080d7043c11682331cf639e4406801712663a34051800480a300f4005805b006602f4004805f0662001c3b6818b030a03f408180f700d60254116823300a21c0437d869501d624140214051a9de3efc7cb902d1fd23f5c087821d101a407400b805112665a4482280a389d21f6204ac2ab012a0ab40289240812b3d7c1238f6480d7040c01e806509aa56e4a77903f270e096c2d4870880cb00f402d80bd0012017c19880070eda08b403295b907a215d403b4065a6a61bec482829d0085017e2448e7f0176040c07b900d1eb64ae4804821d04b6402c9a9900e80bb016c0194059a7d62e2a01fc0e51cc100f601f803d0012016201ec575001200f402d8064807b0024290818d030606243b68fb91f22001c08782e900ba017c3ac85410eae402c03581a102b640443ed87e123c6203c94f8fe3044e3f4401e8cfc80bf023c045805f063202cc113838d0db60c4413d4065831a1d140e44059831a060c7dc803f0446016418d900b02be03e202cc0170a664bc401f818d0012402a01fc08f011606340c181890afe15e406b822300b2032c30586110c0a03ec2568065007e03cc7ad8f6f076e220a01fc0a3045e0bcc11a8fe71f2a3ef48058efb1faa01a408780c5012a00fa051c0a31df63bdc78088d10ca23bcc05f8ee881470314afe80a301a62344b2f858b0b59034e805903b076e07146304065895a086c08580f300ca3c047e18d8f018a57f429980a30f96005a032c0f3045e08d40328ee91f6a3ecc064825909a10196105870100ca40447f18eed1fa10196079806501a63e747768f8c81a7043c06940659fbe3bc47e683b70192096403240d3807e340404a80d30ffa57ac07693551de5042e10d8f511e9e3d6c7b2822f046a3d5c7aa888722d2340207dc08b00b2032c302860b0af2088c06b857f011e060c25681b51af23d747dd80f31df20314afe80a30b5e06fc38d8fc88197060c02c810b241615e411180d70afe023c045818d031210540da80c5012a032c10580fb201a3e5c80e810f043600fc81f82351fad03ee07d82151eb9042e7df80fb1ea1032e81680fb1ebd020e0f783b702be402a02cc00b03060634045808f0afe15e406b80eb01ce48f412880a700b218440a393eb01061d14061c75f002e24840399015076e41b2053c07900be04dc8c94059828e4fac041874500b201ce06585e680b34884822400b801601649e880e900e615e40c190f3008901ce02c859f00e6029c02c407380b203a40b3800b28ca06942f6960b28c60d643558073018603d491a8093006e0fec085812b05520a9c5ae412b970a0a945e7410b83820fbc08c8ef881d301642f680c300160694074810b066e04aca31816728ca0d640c886ab2c1601cc0a5412b80b2167c053410b81d201649e885ed001615e456f83a9008903a602c88e100ea029e9e8800b008901d62bc91b2808b1d7c43d8017054e248201bc5ed034a15e4a31816728ca1aacb05834906aa0d6401b833700e6052c0c88045245101ce2e384dd27be042c2d74037a8c60d641aa946502ce15e42f6962903ae065c015809f0126029c8c48279006e033202cc00b00b201040294059839e002e07483af0bda0754a3180290e924f4406181a50b3e023c111875f028e005c12593eb03e607e4490831302c20a5c005805903e233bc35e82850e06597202cc793002e26042fd81e900e9002e9f585830afe05fc308819b0e8a01cc09680590256002a14bc3af28c6092c0b093d10052023c2cf875f002e24840fc81a503e64fac2f688df003a0d7c0cd82b315be25a414b80170a061a942fd8c45189a0edcafa42b3803a186c14287010df609f48d2822d0001051e111875f002e24841548146823b1db4004805b004e00e407c8097004a0e64458811d0bca57c43c680052bc2088a12fc25f0fd903a607080e8855b0ab4810821d20610ab6123825b20350aae77d82471e0103a676d809a813f027c91e817101d10a8e316841685174084145904a85433b1c88e822922190a6e2e5829a853f1d14746429b80424f6c26442958c2e1bf430a4293906a4f6a148ccff09d90a1614290312096085c81042038406092412b903c8407407c101901c8517078481f4287a0aa40ac12b905e850b0a14115825720350a16817821b203d0a0e9ed82798b2a20d49cf88d884eb3d8c7af82171eb9041e05b80d90982041c3e787d122a21f9c19d94de84e3012c1fd826f8b8e1462136c5eb037a0c740db41e38bd6078c9ef426ba15642cc10b90be84d342a411590a484c300ec45080f883ef121c420948b00ee1d3441f84dd106a07da031c43b00c5096e21e806284af10e403142538996018a127c4c500c5093621b8062849310d403142478862018a122c42f00c508ae2168062845310ac03142218852018a10fc42700c5087621280628437108c03142178842018a10ac41f00c5082e20380628413111403142058886018a101c43f00c505868ef8160817f19fc05f41b78af206da060c3370181076623081d883374ddc0cd41fd8c6a016a0fbc5c50da107d63cb8ca483df1e5c65841eba5e2574c03641e38b8e) (ReplayFast.packedGroup 6 0x12604c816d0aea031c945855927be1d5c3ac8593007a03744a083830091031e04c816d056e0c643ab87590aea031c9ef8593128203762ba8757007a06cc92d95c500dd031e0b6857502e6065a054d5c52c7608fa04cd3a501320cac06e8744813302642bc92b0813315e40b682828087021c9ed8087065605b40b9857928521c140e980bc805705b42bc832b02e6156414182d90af21d643ab832b056205b405483290132021c015814303c500ae1da804300565adc480823a805715e499c81ff018e065c2bc85eb011650a414a802b0e0611fa04cc16d06560262054c32b02da02a404cc093013102a699c82b1076a086401581a9061e1e4c3ab85eb065600bc043830d0152095426e8547015603fc05e40438f3e010a06ec5c927b502d62bc8282812f230c5ca80b5159d01de9f583ee80cf167c03340438b922502012c0250f5a0372012c0ed090e1e4c07185cd20fe07f40128009004e037c01e80f301c20e6404b804300ee390a079cde9006503b6013805b006600241cc80971262055a071c3ad28c6008406a80dd807a018206ac02700b600cc06d8097007a0e6400483b9107e1f9c8e781268197032c060824d1d0d034e122822b042e39f47fe94cf1fe9030e061901c819f46dc78d404f809e018c122901a8197032c8748ea3048a437a065c0cb00c6087487e40cb9d5a085c75c40c58f26183c2c440c39d0a087481640c19d0208a480d40bf849a3a2a05ec07f0c220a1205dc9610a0e028e316864700324782034c0a300d23a041248e8880d30814810824d00d102e617a8cac816736246bb806300a501ae03591011d7a087487840af9d16408c10e9032815302a42d7406b80d643941148eaa80d7093403540a7848e3a12051c0691d09014e74480531d0d026e0fa8c60810f021c2bc816d065609e40cb4095850e183c101828a81233bfc77c82571e01021e0b6832b010e4a2c0b983190a82065a043c16302da05942c985950aaa15d42e940838b261654041407f80fe021c81082152061021e12482212035020e185855280ff40b480e821b207d01de0d6883e80df09ac134821b04ae42c2033c03b09a9018602081cc80bb0cc4024c0091fe500ee03784d30092073401d84d300b900ee01d84d300c21e4c37e807e80c34e4c01dc4d3000e01bc024803b0976479c05c806101be055c365807680771eb401d80df01f2124c0ab404989a6010402486b500de134c80386fd0e063ff47ff864d20021ae412c86792aa222cc45f86cd0eda5532024c04909a604f2024c4d302ee1e4c269804900ce020cad69293010e016c161907e810f134c2434067ac02092c016897f0dee069c07182648093121435a806f09a6020c37b91290092092c016897f00ce05d40d3811681071e4c35a84d30e0e1b6c243407f82fa0cb4109814c80ef055c07c809708ea4e8c1f9406f89a600f2032cc73158205041bd86211acd017e461808680a7095c740405198d60364594404f9d06085c74040458b3e00f201fd21f029500f601c804101be00e401e8043074e0ce49c08097008a001c01f94970fca45441d194df01f1011601e803f00720f24021403f801600ea01ec2a500de00e6013814500b600cc018800b0072001c3b6800900b6036c04d8487004e025c01d85e9035607da01cc03d0012016c0198031026a4594198803f0072022201fc7a7090e406201ec02700b600f4003876d00ed00f6154805b00624594abe807701be00e6125897f071a1b6c1324031807a160c2bd8021012e00f42c1805b004a00f42c185810af600e411180530abe00c4a6c8091000d00e601e85830082073c01e857b0042002c2c185810082536401c8006807b013c2ba804500b600f4020800b007e0cbca0d82dd000a017c06f82a500860144a11952a80bf046c152815902660f2406e4051879204c201fc04f0aea011401e803f00a100e6080805b012e037c0188025007600e406783a3055e097a028c05b000e1db4002804100160f3c3c9803b039e0e9c91b938106ce0d34080961d0ee9013e022803d009e0cbc04d404f809e00f41e78021008a016c020800b013609cc1d2834b062a0c5c46881830426019438287890251013e022809b007a09cc1a6834b079e013c10991930b82060c349404f807a01141e7874d0f260104005815d2b32010a022c03d11c200fe19c803c80430084264403d807e014406b85790afe00f4005804f00fe184438086fb008a051c9f584510e8a030c116805e80ff56e406b94ef0016205a02fc2330d29013e01f80510af2088c2bf803d009e061402f8697008901a681f825b2039017e094805f01fa4ddc155405f82523a0c73b8533002e1d841fc403f80a215e42bf803d066200fc027c2410486234429f8128807f014406b803d0016017c01f804f00d101ae75982151d79013e028803d00be15fc9f58745001600fc35783310af2088c027861101d6530c2cd8851010657fa027c0eb2b7100fe3588331042608e401f813b040d00fe027803e80bf1abc198857901ae002c02f8069014e20bc109817f258208e447385c11b6e1bec4cd4069819203ac7304065a9de497cadc405f8d621abc06a94b704ba030403f82190e0202ba028c0bd00b600f4004805f06620614003876d00a239dc0358e8300ca3a249458e7b00d219fc04a857501463a343278027054e)))) (q (q (ReplayFast.packedGroup 6 0x28457383991261020606d80cb01ae013c049808501f203f420b965102310106094808f0102013c06580d709ca024c945804101920fbc048408182f6024c06d80cb0a01013e04980cb01b6137408d817b04fd0106040953d029500ae00f809301960a1200fc01f01b6032c358823501fa1c0437d87050a3e03b408791c1203640d47fb8fd5206640ec81b86b90ede1f1200fc01f012600ac065810312b2036c046807901ba00d43a28073204d00ae06580a90f26024c06d80950119007e06580a90f26024c06d808d012a032c06d81010082024c00f81e10206013c06e810b046a08dc01a802b2bfa054c0c9935f205d007e065809301b6023403c804101ba007c0a082351fae197c8208ff9019e55ec01a874482330a4408c41219e263c5412b8f0e805709f401541199696326c57381071951015e02b8b28814330fc6308ad71936329431d8c16803f024c0da808f0082042c0658253024208d411b822f1fae407408c801f04b237f413e85a32bfa57ac07a80a1026e200c14c814b1116403409d8f8521223ebc1628bb9051242da09dc521029d007e049810b008206d41298121046a407408c8fd701961484064801f042205a42d141218126094c0da808b019604ec09f92e1024104fe0658093036a094c09d808b222a43ac10b92e121fd04ee020870882430484115825721bd00d635a803501960cdc09d851f006904ee9af8196806b037406d80cb0206154c0778079120200d419b82c6806b032c06d813f020615540bd81b10cca00d202bcc61158e041c635405589ba046a024c24100ae090a020c0cb01521bfc06e804900aa032c036818702f6032c07780410281012606580a90dfe03bc06e813b01960124049814181521e4c04a413b819606440cc804d0276050406e8145a6e608f20a0c0cb027b1bfc054413b819602a437f806c826f03240509148826b036c282406b80d6407c8178215207902f605e80a88243048487490e1044243d2090c12121fa086c88a4121842a0924883405d824e13740bd8120800f017400341339342001a03bc077000d031606280068223044400340bd817a001a04ac095000d04c614a8006825b0a6c003412b8506001a094c59f000d049eb65800682470a4c003405980b2001a08ac115000d04861378006823b09c4003411ba61e001a01bc037000d01d603a8006822f0764003410f8396001a086c123000d042e1078006820b06dc0034035806a001a081c1bd000d04060dd800681ff4f6c00340a5814a001a00ec01d000d00a6014800681af035c00340fd8cda001a07dc1f1000d03e60eb800681ef19dc00340f391be001a077d429000d03b69d2800681c74f4400340e1a5e6001a06fc8e1000d0376939800681b717ac00340d58c0a001a066c57f000d032e2bc8006818f171c00340b58f3e001a055c5ed000d02a630d8006813b186400340998c2e001a046c615000d02263088006810f182c00340838b96001a03cc5c9000d01ae035902d042e4072035c21f03c2406a030c221048e3afa02dc7531899000e02d800300be0184035818d198901ae66280070ece15fc3a2802f03120834a4e88511b39016e003857f0c2201e402d805f06c20d641e6803100d60a046ef825b1bd901ae3b3802f01360324035405f8b06001a001c03b00060d7403c805f05c901e63b587690155017e00387690ece017c89481e70afe594202fc02f00f2001c02d861106b21d9c1e6870700be026a03cc76b0ece56c2035c8c319cd018600386110a55016e00386110535013e003802f0f2627ca01ed3eb000d00e6236812080671e5c1b78104804f42ec10a90ae804b013c0654007800e00f4030806b000f016c0034009841242ca003c03300120094003876d004a121c08e4009804e00cc06d803900120e641dc883d22a20982035c06b254200f402d808c80d70e043d0876d079a0e9400387a1053501762e4879f0c2501263358786808f04346b54043a19a432486290ad06063e92020c57b0fe900ae133801f1735001601584d5000900ae0158793005e00140b685eb0af2183c020833102e6534c9ef88d9008e010c2d280cd134200ca020c579038500ae002802b274a1352015c16d008200ac2bc829b27b60a4c08881970106021c3ac963f23c101060b680b500574e4c06a400d910601441a38b28800b00149f8800d000a00ac198804124c200243c0808880830cc40068005090e002480c400da7260016015800d0af215d4020800503120354193803d01aa09cc1c1808c80830cbc06a4005801a15e42ba80d5001a15e402080050aea05b40248f4b047e0c6491f854101dd012694580ef0a7e090a002c00d0aea15e4015816d0662012406a8005257a4a2c0354005874a1e848a6800480934a740c7400d838605b4136803d004a0cc4024816d00560a3c02e80eb001a3de47bb821f1ef5017603c82130df2079411d867300dd01260b68049066205ca024c16d2516017418c832f12d620d40db8191013201b4348804881331aa43d3405d8eb2012617395b8805701742bc85eb02da0124015809d27be4e7c0e1402b80ba15e40b6874505ae00aca9a404980ba1e7c024405d807a017402d8099065e0e94024816d0f42031c0b9928b0e8602a2063c57502da03742ac409980921d143d080d480930cc4024809901aa0e9485182dd0e89) (ReplayFast.packedGroup 6 0x103413a4023800a0024ae9804e803f002400295d3010a05ba004c005001215c4978802a8013001400481290445002614280230012001400a802109760f8c025801f16822a0c5a480b7033a170c2ef84750ad2135c01a401f800a0024011804b07fa04240da80c7006a16742708131002e01ec00f8071030205e4a1a80eb0e3e3d7c1158f628047002c07180050ebe01bc00580e30012012c42783fd005218b44b681812b35002601180e90011008e0028023044601140044023802a00e442780050042008c6498b4915c2019c2e180b718d65a943f291512a5a02e40f68bea8047005401c884f097600140af8129004e31845a088a101b21fdc01187bf004a1d4c0ef8c3f0dd207b45f24027800a0084094803907c6009c5418b290b8602dc09291ce804f11d40af85df002a12ec06c84b110e21fec78e4025810200da011c84f02121d7c4b081ed066230f40ca4015804a008c00a802729de08dc0dc4027800a4bc400280150d1a59a2012c025004e0014ae992f10091009e01181b9004e0054a774027a59200960028023002a07ac05e8025046a009c02b8053043e078479740278046005405e800500420fbc09e827c804700140118133044600b400a8031019a53bc0c180271fee3fe40848215242e3fd2011c005006200b400a802309fe1d7ca778183004f028400b4023802a008c0c694ee804700143af8023000a00b4066801501be088c01380830306029c3674027811a59a404a80e52d21008e002875f005a0334055809d01be01e41118027036a47b408b93d70046018c0308099013d009e0028223006200b40418183014200b40188027216900b600295d3007d00560028021008200bc00a80c9008606340c1818901ea08d435880e1000a00f417b80cd005a02bc00b402d807a47043af82e3005a01cc0684043802a00bc08b8083008300bc00295d2805f00bc00a803f800a023c034402f80fe00540669376802b005401781b8806b0ff408e810902f601ea017c02f002a533c035402f802a00940d18138802b00140108042800b00d400a803f005e0fe431683fb001e00449bb81b5000a032c06d91e10816059c8c88e60805f00d43c9802f002a001406580db018e12b4048812701ee0a34319819e807f03b401a801507f218b41fd800f23c200d4002801507f20a34065810e80331e5c5aa4015802a00d400c80cb0055005600c80cb006a00542018284803300fc25d8019006a032c382812d008204ac0b3817b0302037c06d80fd0a3e043c48080852b6602a4148809b00ba2d2c06c810700ca1e5c5744041819600d40b780cb006a00fc382812d0032470c9af804d022100fe00c8035019600fc0208025100e4d7c08580cb01b6040c3bc804d832e0cdcb1f4041806a00fc0658040807f032c03680a30179006606580c709ba145401a800501b6006410081dc8033032c06d803f01fa006201fc055024e05ec01c4019819601540a180c709ba14543ca8035000a036c20b91e1016600640b5807d0612497432391f2806b00ec02f80dd009a024c01a951100d900d602f803b012601340cc81970226040c03a80ef0b32040406e810b01b600d40a9803e80eb01d47b880a388060052026c03b01ba017c049804d020a028c07186b5051a01b44318400814700ec02f80dd0126013408883370206036c07785990202042c01f95fd02a500feb3480e5007d0136049803b01ba017c02686b5028a01b204ac095014502be01880a08107020c06140898112032c111805f015e057c02e8031200d02be81d8efb203640cc245809a815301cc83640a7849e324c00e8252812b02541148205206101a60e38068814740b4053903e814319047db409f854240dc1238e8c80c3018488f8ec90452443a04cc76f00b5025674482211d05018e04c8063012a08a47654099a24244141238ec0812b088403140838182093410a8e828047008c74580832066091c82b4013819603349bb80128107008c0578e8b0046045c81982452099008e01180831d16096c82b40838046020c05f904081071c14ae9869105ce201c07880ff0106251a011c023012a36448118091812215c204ace4b1c2a199413140239b2202547548cd900463b3433793d707fa0044007857104ee04d2011ccd91b22008c831854d0d364f2c04c91e1001e0432011c71119b236444278e930d1613a40118e750ae2036c04c4095812a408a04cc0bb0f5d02562b88209011e39046c8809181b61a2c06384dd0b5e028c1fe8011001e09da047c0cd0196188a046c463036901860308eb5040a440a045c2f700f2076a040c0811d6a08ac7644081848a08248874063a222081475b405d83de31aa02bcf431e66085479d40539e72085c79840418a3e01aa004c0090081013e7fb80d31ff5002602782450011013e74b822b1d35004e1fc83fb0c6218bc00984e701aa021c008800f090252e4027402b80a600ac12d8209203d013e06285af0132000e1a880028087251c20a4041a17e3a6412390b0806f3b148928247221100ae029904b00c6408200fd04b0a4a40c200ac0150126023c06583fd07f60a8c02e4015803e024c015939f0196010409480810302048c3c98231066e0c7c06d80d7009e024c0458005011e021407e805702e2519401b809f0e8a0fbc00581211dc23c9c02180151dd5015e3a2829100ae)) (q (ReplayFast.packedGroup 4 0xc08a800f01ae00ec02f800501261ad4004806d00920c7c1988337000e002c19e836d06d20bf4554400b8016016c6268973184d002e2f18797025e00cc0d79557107e05540a883130ea2278c0588c3e800f237400c85e1029206ba000c0030126001c001801d0f2602942d8800501c61d7c08a80d700be066408f800b000203cc00b83131242074443d400b800600eca774007800600743c9800501c600ec055805f000e003c0058115063e024c3af80d729de005c056831300b62484a7b8d6a801f000c08a80050445003605a801c8013000c01d805f012611f2001c0090062003400a8003010e03540668005002612b400d8ff51ffa086c7fb400d80120014010800d007a01dc06480311de9003600a80050012021c38081db2ba6045c0668021097600c400680ad1fea3fdc10e877d02be011c570400d8252005400280090e02574c08b80888013005400280090e02022c00a8009001a49fc00891b101f6003c073884f0e02117413e94cf000a574c0108e5f003e01141f7802302be31ac1548ba28047112c76a401f803e112c7bb401f82be091404b8e5a801b001400a80092ba61bec38080210976007c0128023008a002c006816f055208d411791550d2a0e445cd968b17462c0ca8a8a96804b001400495d3004a002c027402581d6) (q (ReplayFast.packedGroup 1 0xe8c0038c7b001255d46304009800604540008b29001e1f948a880512991001e001811501ae2b1c0008b2900b231ac1bb951518c10016001800d0002) (ReplayFast.packedGroup 0 0x280010006045406b8b29158e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32510 : (runProg 6 (evenMask 217) (s32510,get4 s32510 0) p32510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h76 h80 h84 h88 h102 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z3 1)⟩,⟨(R u84 Z925 84),(R (R Z4543 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1763 u102 102),(R Z5599 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2460 u16 16),Z6512,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u65 Z130 65),Z3718,Z7547,(R u65 Z130 65)⟩,⟨Z1146,Z5068,Z1146,Z1146⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5766 u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u49 Z2586 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3889,Z7773,(R u8 Z369 8)⟩,⟨Z1390,Z5217,Z1390,Z1390⟩,⟨Z2161,Z6102,Z2161,Z2161⟩,⟨(R u120 Z2878 120),(R (R Z6940 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4339 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1529 93),Z5454,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u76 Z2283 76),(R (R Z6317 u16 16) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3206,Z7120,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R (R Z7447 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z981,(R (R Z4591 u102 102) u103 103),Z981,Z981⟩,⟨Z1820,Z5638,Z1820,Z1820⟩,⟨(R u49 Z2493 49),Z6576,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R Z7638 u88 88),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),Z5108,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1987,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1987,Z1987⟩,⟨Z2628,Z6839,Z2628,Z2628⟩⟩,⟨⟨Z465,(R Z4155 u102 102),Z7807,Z465⟩,⟨Z1414,(R Z5259 u102 102),Z1414,Z1414⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨Z2942,Z6970,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4392 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5483 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2320 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u120 Z3305 120),(R (R Z7200 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R (R Z7463 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R (R Z4639 u60 60) u103 103) u124 124),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1836,(R Z5678 u102 102),Z1836,Z1836⟩,⟨(R u113 Z2516 113),Z6636,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z3813,(R Z7668 u88 88),Z290⟩,⟨Z1310,Z5141,Z1310,Z1310⟩,⟨(R u8 Z2034 8),Z5960,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2714 113),Z6862,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4203,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1474 29),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2223,Z6202,Z2223,Z2223⟩,⟨(R Z2993 u124 124),Z7008,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4438 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1631 u16 16),Z5525,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u45 Z2337 45),Z6386,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3337,(R (R Z7300 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R (R Z7480 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1106,Z4687,Z1106,Z1106⟩,⟨Z1858,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z340,Z3866,Z7734,Z340⟩,⟨Z1356,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z6030,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,(R Z6905 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4244 u60 60) u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2243,Z6284,Z2243,Z2243⟩,⟨(R Z3049 u124 124),(R (R Z7074 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4496,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5552 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6458 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3428,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R (R Z7434 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z936,(R Z4554 u102 102),Z936,Z936⟩,⟨Z1786,Z5606,Z1786,Z1786⟩,⟨Z2469,Z6534,Z2469,Z2469⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3726,(R Z7576 u88 88),(R (R Z165 u12 12) u20 20)⟩,⟨Z1154,Z5089,Z1154,Z1154⟩,⟨Z1940,(R (R Z5780 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u49 Z2590 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4124,Z7780,(R (R u8 Z377 8) u16 16)⟩,⟨Z1395,(R Z5227 u103 103),Z1395,Z1395⟩,⟨Z2176,(R (R Z6112 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6944 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4357 u60 60) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1533 93),Z5459,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2298 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u63 Z3216 63),Z7151,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R (R Z7451 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),(R Z4602 u102 102),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1824,Z5653,Z1824,Z1824⟩,⟨(R u49 Z2500 49),Z6588,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R Z7645 u88 88),(R u65 Z239 65)⟩,⟨(R u8 Z1215 8),Z5115,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1994,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1994,Z1994⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6843,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z477,Z4163,Z7823,Z477⟩,⟨(R u84 Z1441 84),(R (R Z5265 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2199,Z6152,Z2199,Z2199⟩,⟨Z2956,(R Z6979 u88 88),Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4409 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z5492,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2324 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z7249,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R (R Z7467 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1065,(R Z4644 u103 103),Z1065,Z1065⟩,⟨Z1845,(R (R Z5695 u60 60) u124 124),Z1845,Z1845⟩,⟨(R u113 Z2521 113),Z6648,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3822,(R Z7675 u88 88),(R (R Z297 u72 72) u102 102)⟩,⟨Z1323,Z5146,Z1323,Z1323⟩,⟨Z2041,Z5980,Z2041,Z2041⟩,⟨Z2751,Z6872,Z2751,Z2751⟩⟩,⟨⟨Z504,Z4215,Z504,Z504⟩,⟨(R u93 Z1484 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2230,Z6224,Z2230,Z2230⟩,⟨Z2997,Z7019,Z2997,Z2997⟩⟩,⟨⟨(R Z746 u16 16),Z4452,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1654 u88 88),Z5532,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2358 109),Z6412,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,(R Z7336 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3679,(R (R Z7485 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1114,Z4702,Z1114,Z1114⟩,⟨Z1866,(R Z5727 u103 103),Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z6747,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3875,Z7741,(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,Z5176,Z1360,Z1360⟩,⟨Z2136,Z6048,Z2136,Z2136⟩,⟨(R u63 Z2807 63),(R (R Z6917 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u76 Z546 76),Z4314,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),(R Z5435 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2263 u60 60),(R (R Z6296 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7078 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4504 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,(R Z5561 u103 103),Z1730,Z1730⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6466 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3454,(R (R Z7415 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R (R Z7439 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z960 u20 20),(R Z4559 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1811,(R Z5618 u102 102),Z1811,Z1811⟩,⟨Z2478,Z6542,Z2478,Z2478⟩⟩,⟨⟨(R u76 Z182 76),Z3737,Z7605,(R u76 Z182 76)⟩,⟨Z1169,Z5095,Z1169,Z1169⟩,⟨Z1947,(R (R Z5791 u102 102) u103 103),Z1947,Z1947⟩,⟨(R u113 Z2604 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z429,Z4134,Z7786,Z429⟩,⟨Z1406,Z5235,Z1406,Z1406⟩,⟨Z2180,Z6120,Z2180,Z2180⟩,⟨(R u49 Z2895 49),Z6950,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4363,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1553,(R Z5465 u103 103),Z1553,Z1553⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6330 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7191 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R (R Z7455 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z1029 84),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1828,Z5657,Z1828,Z1828⟩,⟨(R u113 Z2508 113),Z6604,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3793,(R Z7653 u88 88),Z256⟩,⟨(R u93 Z1281 93),Z5122,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1999,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1999,Z1999⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6850,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u76 Z486 76),Z4172,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5270,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2207,Z6180,Z2207,Z2207⟩,⟨(R Z2970 u60 60),Z6993,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4414,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1604 u127 127),Z5501,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2329,Z6360,Z2329,Z2329⟩,⟨Z3323,Z7266,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R (R Z7471 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R (R Z4662 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,(R Z5709 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2525 49),Z6676,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3830,(R Z7687 u88 88),(R u8 Z302 8)⟩,⟨Z1342,(R Z5158 u102 102),Z1342,Z1342⟩,⟨(R Z2051 u56 56),Z5996,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2762 120),Z6887,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z525,(R Z4220 u102 102),Z525,Z525⟩,⟨(R u93 Z1488 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z6252,Z2235,Z2235⟩,⟨(R u63 Z3016 63),(R (R Z7053 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4460 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5536,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2365 109),Z6420,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3393,(R (R Z7400 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,Z7494,(R u65 Z116 65)⟩,⟨Z1127,(R (R Z4724 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1870,(R (R Z5735 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z6756,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3879,Z7745,(R u8 Z354 8)⟩,⟨Z1370,(R (R Z5190 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2150,Z6072,Z2150,Z2150⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6932 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z551,Z4327,Z551,Z551⟩,⟨(R u29 Z1505 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2269,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2269,Z2269⟩,⟨(R Z3179 u61 61),Z7100,(R Z3179 u61 61),(R Z3179 u61 61)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4522 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1735,Z5570,Z1735,Z1735⟩,⟨Z2435,(R Z6478 u88 88),Z2435,Z2435⟩,⟨Z3460,(R (R Z7422 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R (R Z7443 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u84 Z970 84),(R (R Z4579 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1815,(R Z5623 u102 102),Z1815,Z1815⟩,⟨(R Z2485 u80 80),Z6560,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,Z7630,(R u1 Z207 1)⟩,⟨(R Z1195 u88 88),Z5100,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1978,(R Z5797 u102 102),Z1978,Z1978⟩,⟨(R u113 Z2614 113),(R Z6822 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4148,Z7799,(R u65 Z446 65)⟩,⟨Z1410,(R (R Z5244 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2185,Z6132,Z2185,Z2185⟩,⟨(R u113 Z2928 113),Z6961,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4378,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5476 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2316 109),(R (R Z6337 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 Z3274 63),(R (R Z7195 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R (R Z7459 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4623 u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1832,Z5667,Z1832,Z1832⟩,⟨(R u113 Z2512 113),Z6616,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3799,(R Z7662 u88 88),(R u8 Z263 8)⟩,⟨(R u93 Z1293 93),Z5136,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2003,(R (R Z5854 u60 60) u124 124),Z2003,Z2003⟩,⟨(R u49 Z2682 49),Z6856,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z496 76),Z4183,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R (R Z5277 u102 102) u103 103),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨Z2212,Z6192,Z2212,Z2212⟩,⟨Z2989,Z7001,Z2989,Z2989⟩⟩,⟨⟨Z715,Z4430,Z715,Z715⟩,⟨(R Z1627 u16 16),Z5514,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2333 45),Z6368,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3330,(R (R Z7296 u16 16) u80 80),Z3330,Z3330⟩⟩⟩,⟨⟨⟨Z88,Z3652,(R (R Z7475 u16 16) u80 80),Z88⟩,⟨Z1095,Z4676,Z1095,Z1095⟩,⟨Z1854,(R (R Z5717 u102 102) u103 103),Z1854,Z1854⟩,⟨(R u49 Z2529 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3854,Z7713,(R u8 Z309 8)⟩,⟨Z1352,(R Z5163 u102 102),Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z6012,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2773 120),Z6896,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z533 u12 12),Z4227,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1492 93),Z5421,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2239,Z6268,Z2239,Z2239⟩,⟨Z3045,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z776,Z4476,Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5542 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2384 45),Z6440,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3417,(R (R Z7406 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z7522,(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),Z5063,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1880 45),(R (R Z5744 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2576 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3883,Z7750,(R u8 Z360 8)⟩,⟨Z1380,Z5212,Z1380,Z1380⟩,⟨Z2157,Z6084,Z2157,Z2157⟩,⟨(R u120 Z2871 120),(R (R Z6936 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z564,(R Z4334 u102 102),Z564,Z564⟩,⟨(R u29 Z1509 29),Z5447,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u76 Z2275 76),(R (R Z6312 u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3183 u61 61),(R Z7110 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u84 Z921 84),Z4534,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1759 u102 102),Z5579,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2456,Z6496,Z2456,Z2456⟩,⟨Z3465,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z9 1)⟩,⟨Z926,(R (R Z4544 u60 60) u124 124),Z926,Z926⟩,⟨Z1765,(R Z5600 u103 103),Z1765,Z1765⟩,⟨(R Z2461 u16 16),Z6520,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z139,Z3719,Z7548,Z139⟩,⟨(R Z1147 u88 88),(R (R Z5070 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1931,(R (R Z5771 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u49 Z2587 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z3963 u60 60) u124 124),Z7774,(R u8 Z372 8)⟩,⟨Z1391,(R (R Z5219 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2162,Z6106,Z2162,Z2162⟩,⟨(R u120 Z2880 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u76 Z600 76),Z4343,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1530 93),(R Z5456 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u76 Z2286 76),(R (R Z6318 u16 16) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3207,Z7129,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R (R Z7448 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z988,(R (R Z4592 u102 102) u103 103),Z988,Z988⟩,⟨Z1821,(R (R Z5640 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2494 49),Z6580,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7640 u88 88),(R u65 Z227 65)⟩,⟨Z1203,Z5109,Z1203,Z1203⟩,⟨Z1989,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1989,Z1989⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6840,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z466,(R Z4156 u102 102),Z7813,Z466⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5260 u103 103),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2192,Z6142,Z2192,Z2192⟩,⟨Z2946,(R Z6973 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4393,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2321 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3306,(R (R Z7201 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z61,Z3618,(R (R Z7464 u16 16) u80 80),Z61⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R (R Z4640 u60 60) u103 103) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1837,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z6638,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3818,(R Z7669 u88 88),(R Z294 u72 72)⟩,⟨Z1315,Z5142,Z1315,Z1315⟩,⟨Z2035,(R (R Z5970 u16 16) u80 80),Z2035,Z2035⟩,⟨Z2731,Z6863,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z501 76),Z4207,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1475 29),(R Z5283 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2224,Z6204,Z2224,Z2224⟩,⟨(R Z2994 u124 124),Z7009,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z722,(R Z4439 u103 103),Z722,Z722⟩,⟨(R Z1632 u16 16),Z5527,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u45 Z2338 45),Z6388,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3339,(R (R Z7301 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3674,(R (R Z7481 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1107,(R (R Z4698 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1859,(R Z5723 u102 102),Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6737,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z3868,Z7735,Z343⟩,⟨Z1357,(R Z5170 u103 103),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6040,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z2801 63),Z6907,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u76 Z543 76),Z4246,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1498 93),Z5431,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2244,Z6288,Z2244,Z2244⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7075 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4501 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R Z5554 u102 102),Z1712,Z1712⟩,⟨(R u45 Z2395 45),(R Z6460 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3430,(R (R Z7412 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R (R Z7435 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z957 u20 20),(R Z4555 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1788,Z5611,Z1788,Z1788⟩,⟨Z2472,Z6536,Z2472,Z2472⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3729,Z7581,(R u84 (R u76 Z175 76) 84)⟩,⟨Z1155,Z5091,Z1155,Z1155⟩,⟨Z1943,(R (R Z5786 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u49 Z2591 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4130,Z7781,(R (R u8 Z378 8) u16 16)⟩,⟨Z1396,Z5229,Z1396,Z1396⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6945 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4358 u60 60) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1534 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2299 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 (R Z3232 u61 61) 63),Z7168,(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R (R Z7452 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z1023 84),(R Z4603 u102 102),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1825,(R Z5654 u102 102),Z1825,Z1825⟩,⟨(R u49 Z2505 49),Z6592,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3769,(R Z7646 u88 88),Z244⟩,⟨(R (R Z1223 u20 20) u56 56),Z5117,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1995,(R Z5823 u103 103),Z1995,Z1995⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6845,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z478,Z4164,Z7826,Z478⟩,⟨(R u76 Z1442 76),Z5266,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2203,Z6154,Z2203,Z2203⟩,⟨Z2963,Z6982,Z2963,Z2963⟩⟩,⟨⟨Z671,(R (R Z4410 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1590 93),Z5494,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2325 109),Z6352,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,Z7251,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R (R Z7468 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4651,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,(R (R Z5699 u60 60) u124 124),Z1846,Z1846⟩,⟨Z2522,Z6656,Z2522,Z2522⟩⟩,⟨⟨(R Z298 u102 102),Z3823,(R Z7683 u88 88),(R Z298 u102 102)⟩,⟨Z1327,(R Z5149 u103 103),Z1327,Z1327⟩,⟨(R u8 Z2043 8),(R Z5984 u88 88),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2754,Z6873,Z2754,Z2754⟩⟩,⟨⟨Z510,Z4216,Z510,Z510⟩,⟨(R u93 Z1485 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2231,Z6228,Z2231,Z2231⟩,⟨(R Z2998 u124 124),Z7021,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4457 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1655 u80 80),(R Z5533 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2359 109),Z6414,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,Z7395,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R (R Z7486 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1116,Z4703,Z1116,Z1116⟩,⟨Z1867,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3876,Z7742,(R (R Z350 u72 72) u103 103)⟩,⟨Z1362,Z5178,Z1362,Z1362⟩,⟨Z2138,(R Z6056 u88 88),Z2138,Z2138⟩,⟨(R Z2810 u56 56),(R Z6920 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u76 Z547 76),Z4318,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),Z5436,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z6298 u16 16) u80 80),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7079 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4518 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1731,Z1731⟩,⟨(R u109 Z2409 109),(R Z6468 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3455,(R (R Z7419 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R (R Z7440 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z967 84),(R Z4560 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1812 u103 103),(R Z5619 u102 102),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2482,Z6544,Z2482,Z2482⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3738,Z7613,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1172,Z5096,Z1172,Z1172⟩,⟨Z1948,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2605 113),Z6801,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4136,Z7794,(R u65 Z434 65)⟩,⟨Z1407,Z5237,Z1407,Z1407⟩,⟨Z2182,(R Z6122 u88 88),Z2182,Z2182⟩,⟨(R Z2916 u61 61),Z6952,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4364,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3264,(R (R Z7192 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R (R Z7456 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z1030 84),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1829,Z5658,Z1829,Z1829⟩,⟨(R u113 Z2509 113),Z6608,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3794,(R Z7654 u88 88),(R u8 Z260 8)⟩,⟨(R u93 Z1286 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2000,(R (R Z5840 u60 60) u124 124),Z2000,Z2000⟩,⟨(R u84 Z2670 84),Z6853,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4178 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u84 Z1450 84),Z5272,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2209,Z6184,Z2209,Z2209⟩,⟨Z2978,Z6994,Z2978,Z2978⟩⟩,⟨⟨(R Z695 u16 16),Z4415,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,(R (R Z5506 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,(R (R Z7293 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R (R Z7472 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R (R Z4663 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,Z5711,Z1851,Z1851⟩,⟨(R u49 Z2526 49),Z6680,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3833,Z7690,(R u8 Z303 8)⟩,⟨Z1347,(R Z5159 u102 102),Z1347,Z1347⟩,⟨(R u120 Z2073 120),Z6000,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2764 120),Z6891,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z528,(R Z4222 u103 103),Z528,Z528⟩,⟨(R u93 Z1489 93),Z5305,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2236,Z6256,Z2236,Z2236⟩,⟨(R u63 Z3018 63),Z7066,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z772 u80 80),Z4462,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5537,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2381 u102 102),Z6424,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3395,(R (R Z7401 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R Z7501 u88 88),(R u65 Z117 65)⟩,⟨Z1131,Z5058,Z1131,Z1131⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u113 Z2558 113),Z6758,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3880,Z7747,(R u8 Z356 8)⟩,⟨Z1374,Z5208,Z1374,Z1374⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨(R u120 Z2867 120),(R (R Z6933 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z554,Z4330,Z554,Z554⟩,⟨(R u29 Z1506 29),Z5441,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2270,(R (R Z6308 u16 16) u80 80),Z2270,Z2270⟩,⟨(R Z3180 u61 61),Z7105,(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4524 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1736,Z5572,Z1736,Z1736⟩,⟨Z2441,(R Z6480 u88 88),Z2441,Z2441⟩,⟨Z3462,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R (R Z7444 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u84 Z971 84),(R (R Z4580 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1817 u103 103),(R Z5626 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2486 u80 80),Z6564,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R Z7633 u88 88),(R u1 Z213 1)⟩,⟨(R Z1196 u88 88),Z5102,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1980,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1980,Z1980⟩,⟨(R u113 Z2615 113),(R Z6823 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4151,Z7802,(R u65 Z447 65)⟩,⟨Z1411,Z5253,Z1411,Z1411⟩,⟨Z2186,Z6134,Z2186,Z2186⟩,⟨(R u113 Z2933 113),Z6962,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z618,Z4382,Z618,Z618⟩,⟨(R u29 Z1565 29),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2317 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3280,(R (R Z7196 u16 16) u80 80),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R (R Z7460 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4628 u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1833,(R (R Z5669 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z6620,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z265,Z3800,(R Z7665 u88 88),Z265⟩,⟨(R u93 Z1299 93),Z5138,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2030,(R (R Z5860 u60 60) u124 124),Z2030,Z2030⟩,⟨(R u49 Z2693 49),Z6857,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z497 76),Z4184,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1468 29),(R Z5278 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2215,Z6194,Z2215,Z2215⟩,⟨Z2990,Z7002,Z2990,Z2990⟩⟩,⟨⟨(R Z718 u80 80),Z4431,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1628,Z5516,Z1628,Z1628⟩,⟨(R u45 Z2334 45),Z6376,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3331,(R (R Z7297 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R (R Z7476 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1096,(R (R Z4682 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1855,(R Z5718 u102 102),Z1855,Z1855⟩,⟨(R u49 Z2530 49),(R Z6719 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3855,Z7714,(R u8 Z310 8)⟩,⟨Z1353,(R Z5165 u103 103),Z1353,Z1353⟩,⟨(R u45 Z2090 45),Z6016,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2775 120),Z6898,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z536 u12 12),Z4236,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),(R Z5423 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2240,Z6272,Z2240,Z2240⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7071 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z830,(R Z4482 u103 103),Z830,Z830⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5545,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6444,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3424,(R (R Z7408 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,Z7524,(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),(R Z5064 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1886 45),(R (R Z5750 u60 60) u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2577 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3884,Z7753,(R u8 Z363 8)⟩,⟨Z1381,(R Z5213 u102 102),Z1381,Z1381⟩,⟨Z2158,Z6088,Z2158,Z2158⟩,⟨(R u120 Z2872 120),(R (R Z6937 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4335 u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1510 29),Z5449,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u76 Z2277 76),(R (R Z6313 u16 16) u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3195,(R Z7111 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z922 84),Z4535,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1760 u102 102),(R (R Z5584 u60 60) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2457 u16 16),Z6500,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3467,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u1 Z10 1)⟩,⟨Z927,Z4547,Z927,Z927⟩,⟨Z1770,Z5603,Z1770,Z1770⟩,⟨Z2466,Z6524,Z2466,Z2466⟩⟩,⟨⟨Z141,Z3721,Z7551,Z141⟩,⟨Z1148,Z5071,Z1148,Z1148⟩,⟨Z1936,(R (R Z5776 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u49 Z2588 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4122,Z7775,(R (R u8 Z374 8) u16 16)⟩,⟨Z1393,Z5220,Z1393,Z1393⟩,⟨Z2170,Z6108,Z2170,Z2170⟩,⟨(R u120 Z2883 120),(R (R Z6942 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u76 Z601 76),Z4350,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1531 93),Z5457,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2289 u124 124),(R (R Z6320 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3208,Z7145,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R (R Z7449 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u84 Z1017 84),(R Z4595 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,(R (R Z5644 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2496 49),Z6584,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R Z7643 u88 88),(R u65 Z232 65)⟩,⟨(R u8 Z1204 8),(R (R Z5112 u60 60) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1990,(R (R (R Z5814 u60 60) u102 102) u124 124),Z1990,Z1990⟩,⟨(R (R Z2651 u20 20) u56 56),Z6841,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z469,(R Z4158 u103 103),Z7821,Z469⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5262,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2197,Z6144,Z2197,Z2197⟩,⟨Z2952,(R Z6974 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4395,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),Z5488,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),(R (R Z6345 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u120 Z3310 120),(R Z7235 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R (R Z7465 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1042,(R Z4642 u103 103),Z1042,Z1042⟩,⟨Z1838,(R (R Z5690 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2518 113),Z6640,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3820,(R Z7670 u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨Z1321,Z5143,Z1321,Z1321⟩,⟨(R u8 Z2037 8),(R (R Z5972 u16 16) u80 80),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2734,Z6867,Z2734,Z2734⟩⟩,⟨⟨Z502,Z4211,Z502,Z502⟩,⟨(R u29 Z1480 29),(R Z5286 u103 103),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2225,Z6208,Z2225,Z2225⟩,⟨(R Z2995 u124 124),Z7011,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z724,Z4443,Z724,Z724⟩,⟨Z1639,(R (R Z5529 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u45 Z2339 45),Z6392,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3351,(R (R Z7304 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R (R Z7482 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1108,(R (R Z4699 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1860,(R Z5725 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2551 113),Z6741,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3873,Z7738,(R Z347 u72 72)⟩,⟨Z1358,Z5173,Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z2802 63),Z6908,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u76 Z544 76),Z4247,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),Z5432,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2247,(R (R Z6293 u16 16) u80 80),Z2247,Z2247⟩,⟨(R Z3051 u127 127),(R (R Z7076 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4502 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1723,Z1723⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6462 u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3451,(R (R Z7413 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R (R Z7436 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z958 u20 20),(R Z4556 u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,Z5612,Z1789,Z1789⟩,⟨Z2473,Z6538,Z2473,Z2473⟩⟩,⟨⟨(R u76 Z176 76),Z3733,Z7589,(R u76 Z176 76)⟩,⟨Z1158,Z5092,Z1158,Z1158⟩,⟨Z1945,(R (R Z5789 u102 102) u103 103),Z1945,Z1945⟩,⟨(R u113 Z2602 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4131,Z7784,(R (R u8 Z379 8) u16 16)⟩,⟨Z1401,Z5230,Z1401,Z1401⟩,⟨Z2178,Z6116,Z2178,Z2178⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6946,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4359 u60 60) u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1535 93),Z5462,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2303 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u63 (R Z3234 u61 61) 63),(R (R Z7189 u16 16) u80 80),(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R (R Z7453 u16 16) u80 80),Z35⟩,⟨(R u84 Z1024 84),(R Z4604 u102 102),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1826,(R Z5655 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2506 113),Z6596,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3773,(R Z7649 u88 88),Z247⟩,⟨Z1254,(R Z5119 u103 103),Z1254,Z1254⟩,⟨Z1996,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1996,Z1996⟩,⟨(R u120 Z2660 120),Z6848,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4165,Z7829,(R Z481 u12 12)⟩,⟨(R u84 Z1444 84),(R Z5268 u102 102),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2204,Z6156,Z2204,Z2204⟩,⟨Z2964,Z6983,Z2964,Z2964⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4411 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2326 109),(R Z6354 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,Z7257,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R (R Z7469 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4655,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R (R Z5705 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2523 49),Z6660,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3824,(R Z7685 u88 88),(R (R Z299 u72 72) u102 102)⟩,⟨Z1330,(R (R Z5154 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u8 Z2045 8),Z5988,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2756 u56 56),Z6875,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z512,(R Z4218 u102 102),Z512,Z512⟩,⟨(R u93 Z1486 93),Z5298,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2232,(R (R Z6236 u16 16) u80 80),Z2232,Z2232⟩,⟨Z2999,Z7030,Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4458 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5534 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2361 109),Z6416,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3366,(R (R Z7398 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R (R Z7487 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1117,(R (R Z4722 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1868,(R Z5730 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2555 113),Z6754,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3877,Z7743,(R (R Z351 u72 72) u103 103)⟩,⟨Z1368,(R (R Z5180 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2140,Z6064,Z2140,Z2140⟩,⟨(R u120 Z2817 120),Z6922,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z548 76),Z4320,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1503 29),Z5437,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6300 u16 16) u80 80),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3158,(R (R Z7080 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z883,(R Z4519 u102 102),Z883,Z883⟩,⟨Z1733,(R Z5564 u103 103),Z1733,Z1733⟩,⟨(R u109 Z2412 109),(R Z6472 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3456,(R (R Z7420 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R (R Z7441 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u84 Z968 84),Z4568,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1813 u103 103),(R Z5620 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2483 u80 80),Z6552,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z194,Z3739,Z7614,Z194⟩,⟨Z1186,Z5097,Z1186,Z1186⟩,⟨Z1949,(R (R Z5794 u102 102) u103 103),Z1949,Z1949⟩,⟨(R u113 Z2612 113),(R Z6818 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4146,Z7797,(R u65 Z440 65)⟩,⟨Z1408,(R Z5238 u102 102),Z1408,Z1408⟩,⟨Z2183,Z6126,Z2183,Z2183⟩,⟨(R u113 Z2921 113),Z6953,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z615 76),Z4370,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1555 29),(R (R Z5473 u102 102) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 Z3267 63),(R (R Z7193 u16 16) u80 80),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R (R Z7457 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z1031 84),(R Z4615 u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1830,(R (R Z5660 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2510 113),Z6612,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3795,(R Z7658 u88 88),(R u8 Z261 8)⟩,⟨(R u93 Z1287 93),Z5133,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2001,(R (R Z5844 u60 60) u124 124),Z2001,Z2001⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6854,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4179 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1451 76),(R (R Z5274 u60 60) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2210,(R Z6186 u88 88),Z2210,Z2210⟩,⟨Z2979,Z6996,Z2979,Z2979⟩⟩,⟨⟨Z696,Z4426,Z696,Z696⟩,⟨Z1611,Z5511,Z1611,Z1611⟩,⟨(R u45 Z2331 45),Z6364,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3327,(R (R Z7294 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R (R Z7473 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),(R (R Z4664 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1852,Z5712,Z1852,Z1852⟩,⟨(R u49 Z2527 49),Z6692,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3847,Z7703,(R u8 Z305 8)⟩,⟨Z1348,(R Z5160 u102 102),Z1348,Z1348⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6004,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2769,Z6892,Z2769,Z2769⟩⟩,⟨⟨Z530,(R Z4223 u103 103),Z530,Z530⟩,⟨(R u93 Z1490 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2237,Z6260,Z2237,Z2237⟩,⟨(R Z3023 u60 60),(R (R Z7068 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4472,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5539 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2382,Z6428,Z2382,Z2382⟩,⟨Z3410,(R (R Z7402 u16 16) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R Z7505 u88 88),(R u65 Z118 65)⟩,⟨Z1139,Z5061,Z1139,Z1139⟩,⟨(R u45 Z1873 45),Z5738,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2574,Z6759,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z357 8),Z3881,Z7748,(R u8 Z357 8)⟩,⟨Z1376,Z5209,Z1376,Z1376⟩,⟨Z2152,Z6076,Z2152,Z2152⟩,⟨(R u120 Z2868 120),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z555,Z4331,Z555,Z555⟩,⟨(R u29 Z1507 29),Z5443,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u76 Z2272 76),(R (R Z6309 u16 16) u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3181 u61 61),(R Z7107 u88 88),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R Z907 u20 20),Z4527,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1737,(R (R Z5574 u60 60) u124 124),Z1737,Z1737⟩,⟨Z2447,(R Z6484 u88 88),Z2447,Z2447⟩,⟨Z3463,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R (R Z7445 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z979,Z4583,Z979,Z979⟩,⟨Z1818,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1818,Z1818⟩,⟨(R Z2487 u80 80),Z6570,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z218,Z3759,(R Z7634 u88 88),Z218⟩,⟨(R Z1197 u88 88),Z5103,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1983,(R Z5800 u102 102),Z1983,Z1983⟩,⟨(R u113 Z2616 113),(R Z6828 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z4152,Z7805,Z455⟩,⟨Z1412,(R (R Z5255 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2187,Z6136,Z2187,Z2187⟩,⟨(R u113 Z2934 113),Z6964,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4383,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5481 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2318 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3290 u56 56) u60 60),(R (R Z7197 u16 16) u80 80),(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R (R Z7461 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4630 u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1834,(R Z5675 u102 102),Z1834,Z1834⟩,⟨(R u113 Z2514 113),Z6624,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z267,Z3810,(R Z7666 u88 88),Z267⟩,⟨Z1304,(R Z5139 u102 102),Z1304,Z1304⟩,⟨Z2031,(R (R Z5866 u60 60) u124 124),Z2031,Z2031⟩,⟨(R u113 Z2708 113),Z6860,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4195,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1469 29),(R Z5279 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2217,Z6196,Z2217,Z2217⟩,⟨Z2991,Z7004,Z2991,Z2991⟩⟩,⟨⟨(R Z719 u80 80),(R Z4434 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1629 u16 16),(R (R Z5518 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 Z2335 45),Z6380,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3333,(R (R Z7298 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R (R Z7477 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1098,(R (R Z4683 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1856,(R Z5719 u102 102),Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z6722,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z316,Z3857,Z7730,Z316⟩,⟨Z1354,(R Z5166 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6020,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2778,Z6900,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4242 u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1495 93),Z5424,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2241,Z6276,Z2241,Z2241⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7072 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4484 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5548 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2386 45),(R Z6454 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3425,(R (R Z7409 u16 16) u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,Z7532,(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z5066,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1894,(R (R (R Z5758 u60 60) u102 102) u124 124),Z1894,Z1894⟩,⟨(R u49 Z2578 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3885,Z7769,(R u8 Z365 8)⟩,⟨Z1383,(R Z5214 u103 103),Z1383,Z1383⟩,⟨Z2159,Z6092,Z2159,Z2159⟩,⟨(R u120 Z2874 120),(R (R Z6938 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4336 u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1527 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2279,(R (R Z6314 u16 16) u80 80),Z2279,Z2279⟩,⟨Z3201,(R Z7116 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4541 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1761 u102 102),Z5588,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2458 u16 16),Z6502,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3488,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3496,(R (R (R Z7433 u16 16) u80 80) u88 88),(R u1 Z11 1)⟩,⟨Z934,Z4548,Z934,Z934⟩,⟨Z1774,(R (R Z5605 u60 60) u124 124),Z1774,Z1774⟩,⟨Z2467,Z6528,Z2467,Z2467⟩⟩,⟨⟨(R u8 Z148 8),Z3725,(R Z7571 u88 88),(R u8 Z148 8)⟩,⟨Z1152,Z5088,Z1152,Z1152⟩,⟨Z1937,Z5777,Z1937,Z1937⟩,⟨(R u49 Z2589 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4123,Z7776,(R (R u8 Z375 8) u16 16)⟩,⟨Z1394,Z5224,Z1394,Z1394⟩,⟨Z2171,(R (R Z6110 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6943 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u76 Z605 76),Z4351,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1532 93),Z5458,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2297 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3209,Z7150,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R (R Z7450 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z1018 84),(R Z4596 u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1823,(R (R Z5650 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2497 49),Z6586,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7644 u88 88),(R u65 Z233 65)⟩,⟨(R u8 Z1209 8),Z5113,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1993,(R Z5817 u103 103),Z1993,Z1993⟩,⟨(R (R Z2652 u20 20) u60 60),Z6842,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z476,(R Z4159 u103 103),Z7822,Z476⟩,⟨Z1440,Z5263,Z1440,Z1440⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨Z2953,(R Z6975 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4402,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2323 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7248,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R Z7466 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R Z4643 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,Z5693,Z1840,Z1840⟩,⟨(R u113 Z2519 113),Z6644,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3821,(R Z7671 u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨Z1322,(R (R Z5145 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u8 Z2039 8),Z5976,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2742,Z6871,Z2742,Z2742⟩⟩,⟨⟨Z503,Z4212,Z503,Z503⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5287 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2229,Z6216,Z2229,Z2229⟩,⟨(R Z2996 u124 124),Z7017,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4451,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5530,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2356 109),Z6396,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3352,(R (R Z7305 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3677,(R (R Z7484 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1111,(R (R Z4700 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1865,(R Z5726 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2552 113),Z6746,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3874,Z7740,(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,(R (R Z5175 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2133,(R (R Z6044 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u63 Z2805 63),Z6916,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u76 Z545 76),Z4248,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1500,(R Z5434 u102 102),Z1500,Z1500⟩,⟨Z2253,(R (R Z6294 u16 16) u80 80),Z2253,Z2253⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7077 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4503 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,(R Z5560 u103 103),Z1729,Z1729⟩,⟨(R u45 Z2397 45),(R Z6464 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3452,(R (R Z7414 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R (R Z7438 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z959 u20 20),(R Z4558 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1800,(R (R Z5614 u60 60) u124 124),Z1800,Z1800⟩,⟨Z2475,Z6540,Z2475,Z2475⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3735,Z7590,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1167,(R Z5094 u103 103),Z1167,Z1167⟩,⟨Z1946,(R (R Z5790 u102 102) u103 103),Z1946,Z1946⟩,⟨(R u113 Z2603 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,Z7785,(R u1 Z408 1)⟩,⟨Z1404,(R (R Z5232 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2179,Z6118,Z2179,Z2179⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6949,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4360 u60 60) u124 124),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1536 93),(R Z5464 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2306 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u63 (R Z3235 u61 61) 63),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R (R Z7454 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1827,Z5656,Z1827,Z1827⟩,⟨(R u113 Z2507 113),Z6602,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3774,(R Z7650 u88 88),(R u8 Z249 8)⟩,⟨(R u29 Z1255 29),Z5120,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1998,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1998,Z1998⟩,⟨(R u120 (R u84 Z2661 84) 120),Z6849,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4170,Z7830,(R Z483 u12 12)⟩,⟨(R u76 Z1445 76),(R Z5269 u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2205,(R (R Z6173 u16 16) u80 80),Z2205,Z2205⟩,⟨Z2965,Z6992,Z2965,Z2965⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4412 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2328 109),(R Z6356 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3320,Z7265,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R (R Z7470 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R (R Z4661 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1849,(R Z5708 u102 102),Z1849,Z1849⟩,⟨(R u49 Z2524 49),Z6668,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,Z3825,(R Z7686 u88 88),Z300⟩,⟨Z1332,(R (R Z5157 u102 102) u103 103),Z1332,Z1332⟩,⟨(R u8 Z2048 8),Z5992,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2757 u56 56),(R (R Z6886 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z524,(R Z4219 u102 102),Z524,Z524⟩,⟨(R u93 Z1487 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2233,Z6240,Z2233,Z2233⟩,⟨(R u63 Z3011 63),(R (R Z7038 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z750,(R (R Z4459 u60 60) u124 124),Z750,Z750⟩,⟨(R (R Z1657 u80 80) u88 88),Z5535,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2362 109),Z6418,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3392,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R (R Z7488 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1119,(R (R Z4723 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1869,Z5733,Z1869,Z1869⟩,⟨(R u113 Z2556 113),Z6755,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3878,Z7744,(R Z352 u103 103)⟩,⟨Z1369,(R (R Z5184 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2145,Z6068,Z2145,Z2145⟩,⟨(R u120 Z2820 120),Z6931,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z550,Z4326,Z550,Z550⟩,⟨(R u29 Z1504 29),Z5438,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3169,(R (R Z7081 u16 16) u80 80),Z3169,Z3169⟩⟩,⟨⟨Z903,(R Z4520 u102 102),Z903,Z903⟩,⟨Z1734,(R (R Z5569 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u109 Z2421 109),(R Z6476 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3458,(R (R Z7421 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R (R Z7442 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u84 Z969 84),(R (R Z4578 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1814 u103 103),(R (R (R Z5622 u60 60) u102 102) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2484 u80 80),Z6556,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,Z7617,(R u1 Z195 1)⟩,⟨Z1193,(R (R Z5099 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1950,(R Z5796 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2613 113),(R Z6820 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4147,Z7798,(R u65 Z441 65)⟩,⟨Z1409,Z5242,Z1409,Z1409⟩,⟨Z2184,Z6130,Z2184,Z2184⟩,⟨(R u113 Z2927 113),Z6954,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4374,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1556 29),(R Z5475 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2315 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 Z3268 63),(R (R Z7194 u16 16) u80 80),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R (R Z7458 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z1035 84),(R Z4616 u102 102),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1831,Z5661,Z1831,Z1831⟩,⟨(R u113 Z2511 113),Z6614,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3797,(R Z7660 u88 88),(R u8 Z262 8)⟩,⟨(R u93 Z1292 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2002,(R (R Z5850 u60 60) u124 124),Z2002,Z2002⟩,⟨Z2681,Z6855,Z2681,Z2681⟩⟩,⟨⟨Z491,(R (R Z4180 u60 60) u124 124),Z491,Z491⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5275,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2211,(R Z6188 u88 88),Z2211,Z2211⟩,⟨Z2982,Z7000,Z2982,Z2982⟩⟩,⟨⟨Z714,Z4427,Z714,Z714⟩,⟨Z1624,(R Z5512 u102 102),Z1624,Z1624⟩,⟨(R u45 Z2332 45),Z6366,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3328,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R (R Z7474 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1091,Z4667,Z1091,Z1091⟩,⟨Z1853,(R (R Z5714 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2528 49),Z6701,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3852,Z7705,(R u8 Z308 8)⟩,⟨Z1349,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1349,Z1349⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R u120 Z2771 120),Z6894,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z531,(R Z4224 u103 103),Z531,Z531⟩,⟨(R u93 Z1491 93),Z5419,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2238,Z6264,Z2238,Z2238⟩,⟨Z3041,(R (R Z7069 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z774 u80 80),Z4475,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5540,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),Z6432,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3413,(R (R Z7403 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,Z7515,(R u65 Z125 65)⟩,⟨Z1140,Z5062,Z1140,Z1140⟩,⟨(R u45 Z1879 45),(R (R Z5740 u60 60) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2575,(R (R Z6764 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z359 8),Z3882,Z7749,(R u8 Z359 8)⟩,⟨Z1377,Z5211,Z1377,Z1377⟩,⟨Z2156,Z6081,Z2156,Z2156⟩,⟨(R u120 Z2869 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z557,Z4332,Z557,Z557⟩,⟨(R u29 Z1508 29),(R Z5446 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2273,(R (R Z6310 u16 16) u80 80),Z2273,Z2273⟩,⟨(R Z3182 u61 61),(R Z7109 u88 88),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R u84 Z920 84),Z4532,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1753,(R (R Z5578 u60 60) u124 124),Z1753,Z1753⟩,⟨Z2452,(R Z6488 u88 88),Z2452,Z2452⟩,⟨Z3464,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3543,(R (R Z7446 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z980,Z4584,Z980,Z980⟩,⟨Z1819,(R (R Z5635 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2490 49),Z6572,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R Z7635 u88 88),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),Z5104,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1984,(R Z5802 u102 102),Z1984,Z1984⟩,⟨(R u113 Z2617 113),Z6831,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,(R Z4154 u102 102),Z7806,Z459⟩,⟨Z1413,Z5256,Z1413,Z1413⟩,⟨Z2188,Z6138,Z2188,Z2188⟩,⟨(R u113 Z2939 113),Z6966,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4387 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R Z5482 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2319 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u120 Z3304 120),(R (R Z7199 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R (R Z7462 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z1039 84),(R Z4631 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1835,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2515 113),Z6632,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z281,Z3811,(R Z7667 u88 88),Z281⟩,⟨Z1307,(R Z5140 u103 103),Z1307,Z1307⟩,⟨Z2032,Z5956,Z2032,Z2032⟩,⟨(R u113 Z2713 113),Z6861,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4202,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1471 29),(R Z5280 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2220,Z6200,Z2220,Z2220⟩,⟨Z2992,Z7006,Z2992,Z2992⟩⟩,⟨⟨(R Z720 u80 80),(R Z4435 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1630 u16 16),(R Z5524 u103 103),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u45 Z2336 45),Z6384,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3335,(R (R Z7299 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R (R Z7478 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1099,(R (R Z4684 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1857,(R Z5720 u102 102),Z1857,Z1857⟩,⟨(R u49 Z2532 49),Z6724,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z320,Z3861,Z7733,Z320⟩,⟨Z1355,(R Z5167 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z6024,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2785 u102 102),(R (R Z6902 u16 16) u80 80),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4243 u60 60) u124 124),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),Z5426,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2242,Z6280,Z2242,Z2242⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7073 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4487,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5551 u102 102) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2393 45),(R Z6456 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3427,(R (R Z7410 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,Z7533,(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),Z5067,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1917 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2579 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3886,Z7770,(R u8 Z366 8)⟩,⟨Z1388,Z5216,Z1388,Z1388⟩,⟨Z2160,Z6096,Z2160,Z2160⟩,⟨(R u120 Z2877 120),(R (R Z6939 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4338 u103 103),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1528 93),Z5452,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u76 Z2281 76),(R (R Z6316 u16 16) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3205,(R Z7117 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4542 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1762,(R (R Z5595 u60 60) u124 124),Z1762,Z1762⟩,⟨(R Z2459 u16 16),Z6508,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3489,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32510 ok32510)
