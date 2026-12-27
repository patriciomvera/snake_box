import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s30905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 828759099599945766) (lf 57349)) (node (lf 1035927981061849222) (lf 7896107262643771342864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 8265006131814288850990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 101166882185272) (lf 15638257831) (lf 15638257831))) (node (node (lf 40134926016521) (lf 3162487) (lf 1098992666072973382) (lf 40134926016521)) (node (lf 131403384971407) (lf 105564793733166) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 1117015865775882304) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960209) (lf 1071986464089030764) (lf 16040960209) (lf 16040960209))) (node (node (lf 1225023080250851340) (lf 14362001475) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855654) (lf 138552693194836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839052823) (lf 1130485978969063432) (lf 5839052823) (lf 5839052823)) (node (lf 140204310421719) (lf 9076861010750892507148) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237129) (lf 94567664025616) (lf 1237129) (lf 1237129)) (node (lf 8389107757) (lf 900819985864507432) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 137998641971220) (lf 14967038111) (lf 14967038111)) (node (lf 3162371) (lf 7674584207470803320854) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3260743) (lf 1098969576328708134) (lf 1597575)) (node (lf 7181017131) (lf 1117015862554656784) (lf 7181017131) (lf 7181017131)) (node (lf 44535120453641) (lf 7822239241346715402292) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 135251742646390) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 12953460881) (lf 117659824472116) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412365) (lf 1117009269242888264) (lf 53331750412365) (lf 53331750412365)) (node (lf 1712305) (lf 6125057697579801018376) (lf 1712305) (lf 1712305))) (node (node (lf 11879456905) (lf 918841536971112478) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 136350045372446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 189122443133012) (lf 1130538755527983112) (lf 189122443133012) (lf 189122443133012)) (node (lf 16712130793) (lf 747675608167006222) (lf 16712130793) (lf 16712130793))) (node (node (lf 10551960982613777399830) (lf 7084261372214724771856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 1144024264971190312) (lf 8523341871) (lf 8523341871)) (node (lf 942187) (lf 1130504671606538262) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 8560117995003019984918) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 1044942877501489220) (lf 10000343173)) (node (lf 11068532865973856010252) (lf 123155906297886) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 136351522078772) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726061) (lf 107762541969476) (lf 15906726061) (lf 15906726061))) (node (node (lf 774698310208405636) (lf 963877532305375248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638464533) (lf 112163071557696) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 9298167931624653324364) (lf 14027432081) (lf 14027432081)) (node (lf 136905641320629) (lf 7231952413996934955016) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117110136283283) (lf 117660831105064) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 9371810767442782191646) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 1130485979371716622) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 6124994653782087483412) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 352291) (lf 1143993478645350416) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 1135024762163740712) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 828752501791981604) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 882802294994272292) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 1098979471933358136) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 17046683688) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 8265060179407863906358) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324271) (lf 138004547862598) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81605370723237347941498886) (lf 12885450816) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702859460757) (lf 13690847308) (lf 134702859460757) (lf 134702859460757)) (node (lf 7852433429) (lf 9372081013107238862932) (lf 7852433429) (lf 7852433429)) (node (lf 9298262528114529304756) (lf 6051207673089068548108) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642899) (lf 918844288233209928) (lf 14429642899) (lf 14429642899)) (node (lf 1564843) (lf 9371954882630858309662) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1062934733740933134) (lf 16980353237) (lf 16980353237)) (node (lf 2089213) (lf 828759098391986196) (lf 2089213) (lf 2089213))) (node (node (lf 1026919682161262724) (lf 9371756716550672252944) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 900814488709169196) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 828753601303609382) (lf 16443547813) (lf 16443547813)) (node (lf 3440941) (lf 936838887815823396) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286727) (lf 3506497) (lf 1098975077242667046) (lf 286727)) (node (lf 57727112241189) (lf 1117004867438215184) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834058006599) (lf 8265042160611307880494) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365787996326) (lf 11812429894) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9740205152082650513412) (lf 3342711) (lf 9076861061328427384936) (lf 9740205152082650513412)) (node (lf 8781505959783715651750) (lf 116559910174766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 1144050657679884352) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958097) (lf 1108015258624950299) (lf 1958097) (lf 1958097))) (node (node (lf 97316511015053) (lf 15033983072) (lf 97316511015053) (lf 97316511015053)) (node (lf 101717107957927) (lf 138552827412566) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 96767426232328) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323383) (lf 6051207674188580175886) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1515669) (lf 105562780467216) (lf 1515669) (lf 1515669)) (node (lf 16980091061) (lf 1144014369366392872) (lf 16980091061) (lf 16980091061)) (node (lf 6510321745) (lf 1062934734143586324) (lf 6510321745) (lf 6510321745)) (node (lf 3260675) (lf 9002749780780306956310) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3457357) (lf 8781695105466144456742) (lf 1089541)) (node (lf 15772000427) (lf 9372080975723843518480) (lf 15772000427) (lf 15772000427)) (node (lf 5436416069) (lf 1116998272784269364) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 101165472202808) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412305) (lf 1117010368754532424) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 8560027915313891016712) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638247921714299016) (lf 94568939094056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9076653868811560468630) (lf 7379481342685233922078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 96767426265100) (lf 761931) (lf 761931)) (node (lf 16712114361) (lf 936845489046421518) (lf 16712114361) (lf 16712114361))) (node (node (lf 14966579351) (lf 7822131135164449013776) (lf 14966579351) (lf 14966579351)) (node (lf 17114341567) (lf 136353132675112) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 137998776188950) (lf 1990885) (lf 1990885)) (node (lf 3326223) (lf 1062931982679851030) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 130853695766598) (lf 11074117765)) (node (lf 130303739125925) (lf 11543085096) (lf 130303739125925) (lf 130303739125925)) (node (lf 127556839309448) (lf 1117010367412355124) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676941) (lf 1044942876092203076) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 1335336) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93089501971846011145191444) (lf 123158187999296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 136353669611598) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028053) (lf 882780298453483528) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136283269) (lf 918828892922937388) (lf 117110136283269) (lf 117110136283269)) (node (lf 499755) (lf 1117002669354450974) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1130493675953225742) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 9002686729286012026900) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400995) (lf 7084333429808762830864) (lf 1400995) (lf 1400995)) (node (lf 12953526449) (lf 1144037459110920232) (lf 12953526449) (lf 12953526449)) (node (lf 7315693605) (lf 90170355925028) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 1062946280089419812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 9003056044246666379320) (lf 4765048839)) (node (lf 61026049777679) (lf 105564659515436) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 9371954895824997842998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538449985582) (lf 1044949473161969744) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 96217938911367) (lf 13422362691) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 16644669516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 1135043459901522006) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975260727) (lf 738667309400621068) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12282159239) (lf 963880284506996808) (lf 12282159239) (lf 12282159239)) (node (lf 1466523) (lf 1008900880973791272) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 698140415546802196) (lf 6510338135) (lf 6510338135)) (node (lf 2089185) (lf 8560117993903508357140) (lf 2089185) (lf 2089185))) (node (node (lf 56628003282983) (lf 7822239221555506102288) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926090784102505085681668) (lf 8265060173910305767468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944167) (lf 91269867552806) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 1098968476817080356) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 8560118003799113007142) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 963849490866487312) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 963865983540903982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 127555161251944) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13490004103) (lf 3375485) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 8265060189303468556360) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906709713) (lf 1130537662861443182) (lf 15906709713) (lf 15906709713))) (node (node (lf 11879456911) (lf 16912769148) (lf 11879456911) (lf 11879456911)) (node (lf 135802102669479) (lf 139653010145376) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1130511267736879112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968363702) (lf 6789140487533087719438) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269787) (lf 116557896908816) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 1008911876090232872) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 1130538756333289492) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 747680006213517334) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 101166881488952) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 98966650126366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 8265042163909842763828) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1044936279022436408) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 13087408144) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308936883) (lf 12214452278) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632502292552) (lf 1144050658216755272) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16309182643) (lf 8560036922513145774088) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 105564055535656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 8264952079822667284510) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 1130511268005314572) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 936826793187917838) (lf 2056315) (lf 2056315))) (node (node (lf 1581215) (lf 9371657637358869921808) (lf 1581215) (lf 1581215)) (node (lf 12819226783) (lf 16643637288) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 1130534358420930582) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 792724804888477732) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 1099005864239333480) (lf 13221798021)) (node (lf 103915728511117) (lf 13422362664) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 1135043457619820596) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 1130534361507938372) (lf 15906480301) (lf 15906480301))) (node (node (lf 25840603766799) (lf 11677491246) (lf 25840603766799) (lf 25840603766799)) (node (lf 99517816152213) (lf 112163608428616) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1144031961552699470) (lf 16309215443) (lf 16309215443)) (node (lf 136905641074869) (lf 1044909887320539144) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836371475) (lf 864790095440904244) (lf 47830836371475) (lf 47830836371475)) (node (lf 417835) (lf 963857187447881758) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 828747553117241358) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 7231862348601457147924) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414891845003001860) (lf 9371729694952907980816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1062939682415673380) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 7674674287159932289060) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3162479) (lf 1062957271447289924) (lf 10134610055)) (node (lf 11142328850567594819598) (lf 116559775957036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912724033677) (lf 8265042170506912530496) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 1130534362313244752) (lf 17114718439) (lf 17114718439))) (node (node (lf 783713206245908618) (lf 639011) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1499191) (lf 14362001486) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 1144050659827368032) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798700558169410289718) (lf 828759097855115276) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532435) (lf 117660831105102) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 95662746484776) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 747682760227078164) (lf 6376054863) (lf 6376054863)) (node (lf 16980582625) (lf 1098959680724058132) (lf 16980582625) (lf 16980582625))) (node (node (lf 88859811120685952352403462) (lf 7527136352371890192400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 1144050656337707052) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 1130531060959739942) (lf 7986864231) (lf 7986864231)) (node (lf 3359031) (lf 8781587017975575740452) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 936839987327451174) (lf 1597573)) (node (lf 10920940896786378440740) (lf 1117009265484791824) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259987013) (lf 9298113871936450363438) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016103) (lf 130853696135278) (lf 16712016103) (lf 16712016103))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 12953460911) (lf 109963242962996) (lf 12953460911) (lf 12953460911)) (node (lf 100949364644900102929432590) (lf 136352864256072) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906513073) (lf 6051171642093026263048) (lf 15906513073) (lf 15906513073))) (node (node (lf 97316510998665) (lf 17046683715) (lf 97316510998665) (lf 97316510998665)) (node (lf 135801968418967) (lf 783713199668396062) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510272597) (lf 1062934733338279944) (lf 6510272597) (lf 6510272597)) (node (lf 9372058511608756486326) (lf 8560027918612425900046) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269899) (lf 138548129792016) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 963880277192015912) (lf 4228309039) (lf 4228309039)) (node (lf 876647) (lf 1130494776001740822) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 96767090147350) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 1098979475960266808) (lf 2483200005)) (node (lf 11068316684945203691532) (lf 112160789856286) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7047028745) (lf 9371864822732938641460) (lf 7047028745) (lf 7047028745)) (node (lf 68726792429613) (lf 1071957876786708536) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95117487743109) (lf 900827137522073616) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 16644489270) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632368042000) (lf 1117009269511323724) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329300533) (lf 882802293115224072) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182981059645083369476) (lf 13086867496) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 9371765731446508404766) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 1062934733606715404) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 1107963581578133518) (lf 2089211) (lf 2089211))) (node (node (lf 1843393) (lf 900799095143464976) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702584) (lf 1135023662652096552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 747687708499165220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277079) (lf 8560036937906308562980) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 8560172056890246201400) (lf 1543577607)) (node (lf 130303739076749) (lf 14362001448) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 900819986267308086) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 138002668585030) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789794827) (lf 12215148598) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973625493) (lf 123158724870216) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852433491) (lf 1117010369559838804) (lf 7852433491) (lf 7852433491)) (node (lf 9298276040563618513108) (lf 9076861008551869251592) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10256777044239291965446) (lf 963870386754863158) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548459) (lf 1117009266424315934) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 137998239318030) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 8707601874500905631764) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229436549) (lf 810727102998806544) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 8264952087519248678956) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1130537657895387172) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 9002839860469435924516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3342703) (lf 9002947964452679057476) (lf 1122313)) (node (lf 97318524477583) (lf 138550008840236) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 1008911876090347584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 1130533264412213352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9346855575561) (lf 14228414548) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 17046683726) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151175) (lf 138004682096667) (lf 5839151175) (lf 5839151175)) (node (lf 140204444672183) (lf 7674728317161321299980) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7896026205551422750854) (lf 963886879429279828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 954862082686615592) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 828747553519894548) (lf 6375989279) (lf 6375989279)) (node (lf 2040033) (lf 792723704437309462) (lf 2040033) (lf 2040033))) (node (node (lf 127005875298439) (lf 9371810759746200797200) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377247941) (lf 819750794927980590) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 1130534359494672422) (lf 7986798631) (lf 7986798631)) (node (lf 3277113) (lf 9076843009546522525732) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 96768163889190) (lf 90117)) (node (lf 8486322024707295297670) (lf 8265042144118633463824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1116998272381616174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 138001058758712) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740061023700435124228) (lf 3211639) (lf 1099005860212703302) (lf 9740061023700435124228)) (node (lf 105015105872015) (lf 109962840309806) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 9298167925027583557696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958121) (lf 1130534364192292972) (lf 1958121) (lf 1958121))) (node (node (lf 1225023080250851336) (lf 14362894422) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407855638) (lf 139652204838996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667543) (lf 738675560167014408) (lf 7986667543) (lf 7986667543)) (node (lf 140204310421687) (lf 6051198666989325418510) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1515671) (lf 95667175669776) (lf 1515671) (lf 1515671)) (node (lf 12953559221) (lf 100060793061416) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 1130517865612050452) (lf 17114587295) (lf 17114587295)) (node (lf 3187075) (lf 8560027923010472411158) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3293511) (lf 1107976775717666854) (lf 1204363)) (node (lf 7181033515) (lf 9371954874934276915216) (lf 7181033515) (lf 7181033515)) (node (lf 7047028807) (lf 7896026217641687826484) (lf 7047028807) (lf 7047028807)) (node (lf 16712016073) (lf 138005219508342) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 864788446912544912) (lf 123157382692916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535523155985) (lf 9298113886230101524552) (lf 44535523155985) (lf 44535523155985)) (node (lf 1071986469257216176) (lf 792723703497785352) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14026940553) (lf 89620801503262) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925142) (lf 1144001175226744862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 189121772027976) (lf 1130481581190922252) (lf 189121772027976) (lf 189121772027976)) (node (lf 16712130745) (lf 8560036925811680657422) (lf 16712130745) (lf 16712130745))) (node (node (lf 10551960982613777399822) (lf 7379409277394614468624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 112155421147176) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 882790749182656534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 9002839852772854530070) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 114361021104198) (lf 11074084997)) (node (lf 97318390292645) (lf 16644292638) (lf 97318390292645) (lf 97318390292645)) (node (lf 127557309112516) (lf 1135006070466002996) (lf 127557309112516) (lf 127557309112516)) (node (lf 139104127639757) (lf 138001863196740) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918813498284261508) (lf 10940039198) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864357) (lf 12885540928) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 9371954907919625748556) (lf 15101206729) (lf 15101206729)) (node (lf 139104664576181) (lf 828737102924939272) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925125) (lf 139651063988264) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 900806792127774750) (lf 16711622837) (lf 16711622837)) (node (lf 2056403) (lf 738668406630473742) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 6789077440436839301140) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 417827) (lf 1116987275251908624) (lf 417827) (lf 417827)) (node (lf 175926223011896) (lf 1144031961552699432) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258149) (lf 1130504672546062372) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 96768029671460) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 8560226100085774745656) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 95669054717996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 963870381587415094) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 138004682096710) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96216999387275) (lf 13087801408) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 116561923440716) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1117015867252277334) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 6125057699778824273932) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546503) (lf 109964249645128) (lf 10671546503) (lf 10671546503)) (node (lf 1564827) (lf 1135043456143425566) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 1130533258372415502) (lf 16980353229) (lf 16980353229)) (node (lf 17114833089) (lf 96766955929620) (lf 17114833089) (lf 17114833089))) (node (node (lf 8412526040113556504708) (lf 7379517363785671557136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 8265042159511796252716) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 1130504672680280102) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 1044925280483328036) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 1107982276497424422) (lf 548871)) (node (lf 31338833174537) (lf 9298077826646756917264) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821735768226848834) (lf 1117002670428192814) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908841) (lf 16845766726) (lf 1908841) (lf 1908841))) (node (node (lf 9740205152083120300038) (lf 3449251) (lf 9076870070726705397868) (lf 9740205152083120300038)) (node (lf 8781442908838841073806) (lf 117659421818926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 918844280381472840) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958065) (lf 1108015261108060268) (lf 1958065) (lf 1958065))) (node (node (lf 114908697059469) (lf 2031779) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669491) (lf 139652339056726) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068439) (lf 138000521560072) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310192311) (lf 675618014128947214) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416360585) (lf 109960827043856) (lf 12416360585) (lf 12416360585)) (node (lf 16980091053) (lf 900825483422728232) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348688) (lf 1130533258775068692) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3285391) (lf 9076536757075279380502) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3359055) (lf 9003056034351061729318) (lf 872488965)) (node (lf 11745452171) (lf 10603528222) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 9298023803242437673012) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 138001057890360) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717953587) (lf 105565330604086) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395977) (lf 9298122893429356281928) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 8707601867903835865096) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 98966985670696) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 783713201815928862) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 138000521592844) (lf 761883) (lf 761883)) (node (lf 136905641238713) (lf 8560117990604973473806) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12819095695) (lf 8264852992934283558928) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 1144026463994478632) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1130517865746268182) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 1098960780235685910) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 135251742343238) (lf 13221601413)) (node (lf 103915728511141) (lf 11677319208) (lf 103915728511141) (lf 103915728511141)) (node (lf 127557309112456) (lf 1117015864970575924) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906676909) (lf 1130531062973005892) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 1597480) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593337380) (lf 16644571200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 1135023662652096590) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028021) (lf 7674728314962298044424) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 954862087049461892) (lf 918841537910636588) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516147) (lf 8265060166213724373022) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 747682759824424974) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980549869) (lf 6125057704176870785044) (lf 16980549869) (lf 16980549869))) (node (node (lf 1466531) (lf 7379481334988652527632) (lf 1466531) (lf 1466531)) (node (lf 12953526449) (lf 138555109113896) (lf 12953526449) (lf 12953526449)) (node (lf 7852564549) (lf 137999715713060) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 1071953479344177188) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9076861034940148318264) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 109962706092076) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 1144050657008795702) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503584176538181550126) (lf 1130531063778312272) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 6420178585566483398790) (lf 13423370312) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002839869819446395028) (lf 138552156323916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 1144050659156279382) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 65428660084791) (lf 7674584201973245181964) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14429642887) (lf 112163272900684) (lf 14429642887) (lf 14429642887)) (node (lf 2056371) (lf 136350984929320) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 1130485979774369812) (lf 6510338127) (lf 6510338127)) (node (lf 2089153) (lf 9002839851673342902292) (lf 2089153) (lf 2089153))) (node (node (lf 88858040197222780681601030) (lf 7896026197850478526480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 1008900880974069804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 137999849930790) (lf 7986815079) (lf 7986815079)) (node (lf 3506479) (lf 1107975676206039076) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 8707691956389057855526) (lf 1106053)) (node (lf 57728185999397) (lf 136349106159632) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 1008901980485697582) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 138004279984232) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13490004101) (lf 3391869) (lf 13490004101) (lf 13490004101)) (node (lf 106114751783085) (lf 139649654702126) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929465414) (lf 1117004871196311624) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906709681) (lf 1130538762373087342) (lf 15906709681) (lf 15906709681))) (node (node (lf 14026940559) (lf 16912449603) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669463) (lf 16913465468) (lf 135802102669463) (lf 135802102669463)) (node (lf 135254360342678) (lf 137997836664840) (lf 135254360342678) (lf 135254360342678)) (node (lf 9372063017957968232630) (lf 7231862345302922264590) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 253979) (lf 117657408552976) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 918844280247222312) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 738675561106538518) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 8560036930209727168534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 936849889374634040) (lf 1409392645)) (node (lf 1417261) (lf 100066161770526) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 1117002670830846004) (lf 7047094345) (lf 7047094345)) (node (lf 68726792478797) (lf 1130531062167699512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95117487743115) (lf 878288798419763216) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 1008918473160114252) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056519836713138) (lf 8707610875103090622472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 109955995164712) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 1116991674238009374) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 137998105100300) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 1044913185855422478) (lf 1024123) (lf 1024123))) (node (node (lf 1843359) (lf 783705503087001616) (lf 1843359) (lf 1843359)) (node (lf 17114325167) (lf 139646433083432) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 1130537656955863062) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 6789149506826970382372) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 1108015262517346412) (lf 7231862348606289805445)) (node (lf 130304007577741) (lf 13690830888) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 9372080995515052818484) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1130537660042870852) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789811215) (lf 13087653934) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573477) (lf 13422411848) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 1135030259721961550) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 8560226073697495678984) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 98966985883700) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 1008893184392675358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 1130504671069667342) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529086) (lf 738671707447132180) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413499013) (lf 6715425569931664982032) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 7084360466799689891884) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1130533259848810532) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 8560118002699601379364) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3211631) (lf 1071964470836248644) (lf 11208351879)) (node (lf 97318524510375) (lf 117659287601196) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 1117002671636152384) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 1130537660848177232) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206245908614) (lf 1335374) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 34638441930775) (lf 15033172046) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002017000365523092) (lf 9372081019704308629600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775538391) (lf 96766419058700) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985488007) (lf 16643637283) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 1008901980485435432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 1130494775867523092) (lf 8523604055) (lf 8523604055)) (node (lf 16980582593) (lf 9003056024455457079316) (lf 16980582593) (lf 16980582593))) (node (node (lf 100617059360903) (lf 864770298527350800) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 9372080991117006307372) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 1062940781927301158) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 9076734923155465437220) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1044926379994955814) (lf 1138823)) (node (lf 1400875) (lf 9298113855443775946768) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 9298167915131978907694) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 138004682637422) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 112162266251316) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644899552838074382) (lf 1135017065582280776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1908945) (lf 792711608869699592) (lf 1908945) (lf 1908945))) (node (node (lf 114908697043081) (lf 17047249022) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322663) (lf 819741997224230942) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510272585) (lf 1130533257969762312) (lf 6510272585) (lf 6510272585)) (node (lf 16712130805) (lf 8781388847497343172622) (lf 16712130805) (lf 16712130805))) (node (node (lf 1302559) (lf 139647641436176) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1008916274136809512) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 96767426347030) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 1098975076168925206) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3293529) (lf 1107986675215024184) (lf 4630683653)) (node (lf 11068532865973856059428) (lf 10603839518) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 954862082686828596) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 1130534360702631992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112709673787525) (lf 918841536031588368) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 9298113888429124780108) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 96766150623240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039680132456452) (lf 116553870016547) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 136901614297269) (lf 7896071241543333707806) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827019) (lf 1130533258238197772) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 8560226076996030562318) (lf 2056435) (lf 2056435))) (node (node (lf 123158188507280) (lf 79170072018960) (lf 123158188507280) (lf 123158188507280)) (node (lf 1441187619047702584) (lf 1144030862041055272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 1130494776941264932) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 8707610890496253411364) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617319431) (lf 3228003) (lf 936849882932101176) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 15033172008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 127553751547974) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43433863667727) (lf 12214362166) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025317) (lf 16644636744) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933397) (lf 9298122900026426048596) (lf 5704933397) (lf 5704933397)) (node (lf 9298276040563618513076) (lf 6051171644292049518604) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84023517546408279781031942) (lf 963877534855512118) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548443) (lf 9298122870339612098590) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 936833944174329870) (lf 15101305045) (lf 15101305045)) (node (lf 17114783983) (lf 747678906701889556) (lf 17114783983) (lf 17114783983))) (node (node (lf 810742502000967812) (lf 7822230214356251344912) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1130538757407031332) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 9076626836764408348708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541129293831) (lf 3482023) (lf 9076861041537218084932) (lf 22541129293831)) (node (lf 131403519221927) (lf 139649520484396) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 136352327385152) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 1130534363923857512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361898509) (lf 14228676692) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258007) (lf 117661971955796) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986667603) (lf 1130480481410842632) (lf 7986667603) (lf 7986667603)) (node (lf 136905775440087) (lf 936825693676290060) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1237141) (lf 963886881576763476) (lf 1237141) (lf 1237141)) (node (lf 8389140541) (lf 963869282075574312) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 1130504671472320532) (lf 8523603999) (lf 8523603999)) (node (lf 2040001) (lf 6789140491931134230550) (lf 2040001) (lf 2040001))) (node (node (lf 819750800901554310) (lf 7527172381168909221904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289221) (lf 7896026214343152943150) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 1130537658029604902) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 8781713118765142343716) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 936845490657034278) (lf 155653)) (node (lf 31338833174565) (lf 1117002668414926864) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 900815588220796974) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 107763951951940) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205138888510980100) (lf 3252619) (lf 1108015258624950342) (lf 9740205138888510980100)) (node (lf 131403384938639) (lf 112161863598126) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 9371954901322555981888) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040927441) (lf 1099008061853302892) (lf 16040927441) (lf 16040927441))) (node (node (lf 79724190736521) (lf 15033720928) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104703966975552176150) (lf 123159664394326) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 47834326425623) (lf 1130493675550572552) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805995245751) (lf 666610814874189838) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416376969) (lf 98965710602256) (lf 12416376969) (lf 12416376969)) (node (lf 12953559213) (lf 1008906378532012072) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 8707601875600417259542) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3342663) (lf 8560226090190170095654) (lf 1597579)) (node (lf 11745468587) (lf 1135043455203901456) (lf 11745468587) (lf 11745468587)) (node (lf 4899528713) (lf 8264961099116549947444) (lf 4899528713) (lf 4899528713)) (node (lf 1117020816129425608) (lf 882806692436803640) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 16644472884) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 9371900862525073948744) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 6789140484234552836104) (lf 1990771) (lf 1990771))) (node (node (lf 114910844559497) (lf 963877533244899358) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076626847213796245654) (lf 8264916051025648255006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 189122443133000) (lf 1130484879725854732) (lf 189122443133000) (lf 189122443133000)) (node (lf 136905775456441) (lf 828759097989333006) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86441664369572064459407374) (lf 7526983229984559317008) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 954875276826345512) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1130511268676403222) (lf 1892581) (lf 1892581)) (node (lf 3211535) (lf 936831191234428950) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 127555160834118) (lf 13221568645)) (node (lf 97318390292621) (lf 138549069316126) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362699776136) (lf 1117009267900710964) (lf 114362699776136) (lf 114362699776136)) (node (lf 139104127639725) (lf 936856485035114564) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046280383705464964) (lf 10603749406) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864341) (lf 116561118134336) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027399313) (lf 1144050658485190732) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 8560117987306438590472) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14295408773) (lf 783720904101576748) (lf 14295408773) (lf 14295408773)) (node (lf 1116998273120780468) (lf 7896107270340352737310) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1728667) (lf 738675560569667598) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 675621312663830548) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351843) (lf 9297933711458680799248) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 136354475016232) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 882795697320525860) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 936845490522816548) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3228009) (lf 9002947957855609290808) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 98967589650476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 9298113876334496874550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538450182190) (lf 138005084799046) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 96216999387271) (lf 13422362659) (lf 96216999387271) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 117661435084876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 9298167937122211463254) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 792723703766220812) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 954873077803057187) (lf 12282224791) (lf 12282224791)) (node (lf 2056383) (lf 1144050655398182942) (lf 2056383) (lf 2056383)) (node (lf 1135030266232471756) (lf 1071941932995690510) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2089209) (lf 1098975076034707476) (lf 2089209) (lf 2089209))) (node (node (lf 1368103) (lf 7527091316375616405520) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 1117002670293975084) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041038983332) (lf 882796796832153638) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359023) (lf 1062939679261245476) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 828753595599355942) (lf 155659)) (node (lf 57728185999399) (lf 9371864802941729341456) (lf 57728185999399) (lf 57728185999399)) (node (lf 98530627489893313900199942) (lf 9298059828740921819182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621353597059760200) (lf 114361021718608) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9740205152083120300036) (lf 3187075) (lf 9076897092324469669996) (lf 9740205152083120300036)) (node (lf 8781505959783715651726) (lf 123156980039726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197556295) (lf 7822338331533634011208) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040730801) (lf 1108015258960576620) (lf 16040730801) (lf 16040730801))) (node (node (lf 9731956873) (lf 2031683) (lf 9731956873) (lf 9731956873)) (node (lf 105015777091751) (lf 16644833376) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830145746) (lf 1130504670667014152) (lf 135254830145746) (lf 135254830145746)) (node (lf 135805189939383) (lf 6125057700878335901710) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1515657) (lf 112159850332176) (lf 1515657) (lf 1515657)) (node (lf 1135012671898681516) (lf 954868679756480552) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101305041) (lf 1130534358286712852) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 792724803948953622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 9076861025044543668262) (lf 1409359877)) (node (lf 15772016811) (lf 94568603549726) (lf 15772016811) (lf 15772016811)) (node (lf 7047028805) (lf 7822320306140008218676) (lf 7047028805) (lf 7047028805)) (node (lf 16040943787) (lf 936849887965347896) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 10939924496) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 109963377180726) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 1117015866312753224) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 792724803009429512) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 107214463729704) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 8264925058224903012382) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 828747552983023628) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712016057) (lf 882783596988366862) (lf 16712016057) (lf 16712016057))) (node (node (lf 8191210140077751713934) (lf 1116979578670399504) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 117653516173352) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1130531059885998102) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 9003056025554968707094) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 1044949474571255888) (lf 11074183301)) (node (lf 97318390243469) (lf 12214255656) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 9298167918430513791028) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980484301) (lf 1062957274601717828) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 11544059948) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 138551351017536) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 136353803845710) (lf 16309199059) (lf 16309199059)) (node (lf 136905641205973) (lf 8560172030501967134728) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237015) (lf 900815587817930787) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 1117004868377739294) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 96767426281486) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 792723704303091732) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 29140078370853) (lf 1116988374763552784) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581241) (lf 139654620758056) (lf 1581241) (lf 1581241)) (node (lf 7852564517) (lf 1044925283906158628) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 1107982276363206692) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 936856480001867844) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 112161729380396) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510062301381) (lf 900825483825446976) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718443) (lf 1062963871671484496) (lf 17114718443) (lf 17114718443))) (node (node (lf 711647915559436422) (lf 13690830883) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857884217955877012) (lf 139651667968076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 9372081014206750490710) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975162423) (lf 8560027917512914272268) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14429905047) (lf 954875284275494988) (lf 14429905047) (lf 14429905047)) (node (lf 1400987) (lf 864786790262095912) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 738675560972320788) (lf 8523620447) (lf 8523620447)) (node (lf 17114603713) (lf 936830091722801172) (lf 17114603713) (lf 17114603713))) (node (node (lf 88859811084653856798556166) (lf 8264961079325340647440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 9298167914032467279916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1130517866820010022) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 8560226089090658467876) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 9002839861568947552294) (lf 1138821)) (node (lf 57727112224777) (lf 1134986279256702992) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 136351119425582) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059530792) (lf 129754184507500) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (node (lf 97318524526737) (lf 100067638165556) (lf 97318524526737) (lf 97318524526737)) (node (lf 100948774286038799349235726) (lf 954873077803106376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941713) (lf 6051162634893771505672) (lf 1941713) (lf 1941713))) (node (node (lf 114910844559503) (lf 16913031292) (lf 114910844559503) (lf 114910844559503)) (node (lf 100617327796375) (lf 17047683198) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254830145686) (lf 1130517864806744072) (lf 135254830145686) (lf 135254830145686)) (node (lf 9150697582724241866934) (lf 738668408912248846) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1302683) (lf 123154966773776) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 109956397858856) (lf 4362592287) (lf 4362592287)) (node (lf 942181) (lf 1130493676490096662) (lf 942181) (lf 942181)) (node (lf 3383707) (lf 8707610882799672016918) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 1044936280431722552) (lf 2483134469)) (node (lf 59926403964965) (lf 105563719991326) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416009) (lf 9371846808334429126708) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478765) (lf 1062950677531951160) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112709673787531) (lf 810737552788455440) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 117659958689846) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632502292496) (lf 136353132691532) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007157) (lf 9002758780282980319240) (lf 2007157) (lf 2007157))) (node (node (lf 1243039678052057092) (lf 109964249595944) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1405154423445291048) (lf 7896026205547059920926) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 2056413) (lf 1130517865075179532) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 1062927584633339918) (lf 1040507) (lf 1040507))) (node (node (lf 1581201) (lf 819734300642836496) (lf 1581201) (lf 1581201)) (node (lf 17114325151) (lf 963886874261880872) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 1130538756467507222) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 747687702794911780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3539297) (lf 882806686732550200) (lf 1105927)) (node (lf 103915460010125) (lf 639016) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 1130538759554515012) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863553039) (lf 12080930868) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322573461) (lf 116561655005256) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 1144037459110920270) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 8707908112678497615880) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777031044682629126) (lf 954870335466537012) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564861) (lf 136350045683742) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1130511268139532302) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 7674584206371291693076) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125906229502117) (lf 7084360451406527102992) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 7379508371979579588652) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1071946881670430756) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 8707691955289546227748) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3244399) (lf 1098986069003124804) (lf 11208417415)) (node (lf 97318524510351) (lf 123156845821996) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629957) (lf 918839882334961728) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 1130538760359821392) (lf 17114718383) (lf 17114718383))) (node (node (lf 783713206178758790) (lf 639043) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 2031694) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653250196) (lf 137998775836694) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775538359) (lf 936845488912203788) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171532423) (lf 16643637315) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 1144009971319816232) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 96767426330644) (lf 6376054815) (lf 6376054815)) (node (lf 2072801) (lf 9076861015148939018260) (lf 2072801) (lf 2072801))) (node (node (lf 127005875364007) (lf 7822284257551779889168) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 8264952088618760306734) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 1130533259983028262) (lf 7449927719) (lf 7449927719)) (node (lf 3178809) (lf 8707908128071660404772) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1062940778772873254) (lf 1204359)) (node (lf 3154485291) (lf 9371900831738748370960) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 9371954891426951331886) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 134152231018612) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 106114751766673) (lf 12080234548) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 1144024264971239496) (lf 1712209) (lf 1712209)) (node (lf 1908913) (lf 6789041405042750504968) (lf 1908913) (lf 1908913))) (node (node (lf 11879456909) (lf 810737553727979550) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 86866653413406) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510256201) (lf 1130534357481406472) (lf 6510256201) (lf 6510256201)) (node (lf 136905775554793) (lf 9076536752677232869390) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551816850382935736334) (lf 711647908646338576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341879) (lf 136352864206888) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 138000521674774) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 1107982275423682582) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 107763951255620) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 116558836432926) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 963869282075787316) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429720636300764741676) (lf 1130537659237564472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552868493) (lf 89619861979152) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579237) (lf 139650191573046) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724066449) (lf 8265105227498765598796) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724904574675183108148) (lf 936845488643768328) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12147925139) (lf 116561319460904) (lf 12147925139) (lf 12147925139)) (node (lf 12953526455) (lf 8265006123018195828766) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 1130534357749841932) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 9076861011850404134926) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 1008885487810969616) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 1008923970718318632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 96768030367780) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 9002758795676143108132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 1044936275599605816) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 2031656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 8265042165009354391606) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 138004279394374) (lf 1957999) (lf 1957999))) (node (node (lf 81604190059559036492267526) (lf 13087719478) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915996881045) (lf 138551887888456) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433477) (lf 1117015867118059604) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618382004) (lf 792711609138135052) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10671546515) (lf 1144021519950659638) (lf 10671546515) (lf 10671546515)) (node (lf 2056381) (lf 9371909846634584522782) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130517865209397262) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 8560036929110215540756) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682631049378) (lf 1116991673298485264) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 8264961094718503436332) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 96768164585510) (lf 15906676901) (lf 15906676901)) (node (lf 3457321) (lf 882795691616272420) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40133315338247) (lf 3195253) (lf 1044949469739221062) (lf 40133315338247)) (node (lf 131403519221903) (lf 98967723868206) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 1144019866924728384) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960233) (lf 1130537662458789992) (lf 16040960233) (lf 16040960233))) (node (node (lf 44531361898505) (lf 14362001443) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633159703) (lf 123159530176596) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054855) (lf 1130481580922486792) (lf 6376054855) (lf 6376054855)) (node (lf 136905775440055) (lf 1044912086343794700) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10134659209) (lf 86871082516496) (lf 10134659209) (lf 10134659209)) (node (lf 4094074925) (lf 1008905279020367912) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1130511268542185492) (lf 15101321431) (lf 15101321431)) (node (lf 1843393) (lf 7231862349700968775702) (lf 1843393) (lf 1843393))) (node (node (lf 1035927981531652258) (lf 900799095546380304) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377182341) (lf 8264961095818015064110) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 1130538757541249062) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 9003074047650059616292) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3473729) (lf 1044931881714122790) (lf 155655)) (node (lf 22542605918217) (lf 9298059812248247402512) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 7896107279136445759534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 138001864065092) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605864921497911300) (lf 3277175) (lf 9076861048134287851600) (lf 79791760605864921497911300)) (node (lf 7010555477762724118670) (lf 11677581358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028331806791) (lf 1135043458425126976) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040927409) (lf 1130537662727225452) (lf 16040927409) (lf 16040927409))) (node (node (lf 9731956877) (lf 15033172035) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 16644751446) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 1130494775062216712) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323415) (lf 8559955861018387841038) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1220745) (lf 100065222246416) (lf 1220745) (lf 1220745)) (node (lf 12685058221) (lf 136351656099880) (lf 12685058221) (lf 12685058221)) (node (lf 6510338129) (lf 1130531059751780372) (lf 6510338129) (lf 6510338129)) (node (lf 3219847) (lf 8781388851895389683734) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 8707908129171172032550) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1144050654458658832) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 1130511270958104632) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 138550545711156) (lf 3691421747) (lf 3691421747)) (node (lf 44535523123217) (lf 8265105225299742343240) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986913395) (lf 7674584199774221926408) (lf 7986913395) (lf 7986913395))) (node (node (lf 14027202705) (lf 1144021518340046878) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 9297933719155262193694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 189122443116616) (lf 1130493675819008012) (lf 189122443116616) (lf 189122443116616)) (node (lf 16712114409) (lf 96766553276430) (lf 16712114409) (lf 16712114409))) (node (node (lf 10671546511) (lf 711647911196475408) (lf 10671546511) (lf 10671546511)) (node (lf 12953575599) (lf 1008918473160097832) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 82468069924886) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 1044917583901933590) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 129754184122438) (lf 10000375941)) (node (lf 95119232770189) (lf 139648580960286) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249731208) (lf 9371900851529957670964) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307900154029) (lf 1130517868833275972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401546) (lf 13087522846) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987297813) (lf 117660629778496) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229187940496) (lf 9372081008709192351820) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104933028069) (lf 8707691939896383438856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295670933) (lf 878297596391964716) (lf 14295670933) (lf 14295670933)) (node (lf 516157) (lf 8265042151815214858270) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 738668412469018638) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 8559964871516177481748) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368227) (lf 6715398548333900709904) (lf 1368227) (lf 1368227)) (node (lf 1581245) (lf 1135030259721961512) (lf 1581245) (lf 1581245)) (node (lf 7315693637) (lf 1130511269615927332) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 1044931881579905060) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3260777) (lf 8707908139066776682552) (lf 4764917767)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 9298167919530025418806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503516619794991923246) (lf 138005219033158) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 96217938911371) (lf 13423108168) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 123158993305676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 9371954913417183887446) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260759) (lf 6789140486433576091660) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429708439) (lf 963880277192015907) (lf 14429708439) (lf 14429708439)) (node (lf 1466539) (lf 900814488306286632) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1130534357884059662) (lf 1826911) (lf 1826911)) (node (lf 17114800321) (lf 828743699994705940) (lf 17114800321) (lf 17114800321))) (node (node (lf 30239724216359) (lf 819734302253563920) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904130) (lf 9298059827641410191404) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 1130511269750145062) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 1071946878650204196) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 7674674288259443916838) (lf 286739)) (node (lf 57727112241161) (lf 954842291477528592) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 8265060175009817395246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621353597059760168) (lf 138002669371472) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 9731907719) (lf 3219847) (lf 9731907719) (lf 9731907719)) (node (lf 8781505959783715618958) (lf 16644423726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61029271330887) (lf 7896125307828606435400) (lf 61029271330887) (lf 61029271330887)) (node (lf 1941737) (lf 1130538762238869612) (lf 1941737) (lf 1941737))) (node (node (lf 97316511015049) (lf 2031811) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107859607) (lf 138553498501216) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060220809366) (lf 882790748243132424) (lf 122060220809366) (lf 122060220809366)) (node (lf 9372063017957968363734) (lf 792723703900438542) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 101165137297544) (lf 9664315408) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564735) (lf 963875879145439272) (lf 1564735) (lf 1564735)) (node (lf 1843409) (lf 1130537656821645332) (lf 1843409) (lf 1843409)) (node (lf 3482023) (lf 6789149499130388987926) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 882806693846089784) (lf 2483101701)) (node (lf 15771984011) (lf 95668115193886) (lf 15771984011) (lf 15771984011)) (node (lf 4899512329) (lf 7896107282434980642868) (lf 4899512329) (lf 4899512329)) (node (lf 9224444023324234301610) (lf 1130517868027969592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 9664225296) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170899) (lf 112162400469046) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 9298167929425630068808) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 6789149491433807593480) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 100066497314856) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 1116988375703076894) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827037) (lf 1130504670935449612) (lf 1827037) (lf 1827037)) (node (lf 1121531563521933496) (lf 8560172033800502018062) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302673) (lf 9297870661063897497616) (lf 1302673) (lf 1302673)) (node (lf 17114325175) (lf 123151745400872) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 1062934734277804054) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 9076861016248450646038) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 1062963873080770640) (lf 13221666949)) (node (lf 130304007577765) (lf 12885426216) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 9371954894725486215220) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 1130533261996294212) (lf 16980484269) (lf 16980484269))) (node (node (lf 17043571204107) (lf 11678277678) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702591025331) (lf 139650862661696) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 1135024762163740750) (lf 14295916691) (lf 14295916691)) (node (lf 136905641205941) (lf 936823494653034504) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 30238650327059) (lf 1008901980485435427) (lf 30238650327059) (lf 30238650327059)) (node (lf 516123) (lf 9298077834343338311710) (lf 516123) (lf 516123)) (node (lf 6510321749) (lf 138000521609230) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 6789140490831622602772) (lf 2089087) (lf 2089087))) (node (node (lf 88255274378863047984037892) (lf 9297942718657935556624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581233) (lf 1144052852273938472) (lf 1581233) (lf 1581233)) (node (lf 6778560549) (lf 1130531060825522212) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 828752496087728164) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 1044942872669372484) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 11543363628) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323589) (lf 7822320312737077985344) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 1130533262801600592) (lf 16040943791) (lf 16040943791))) (node (node (lf 783705509597364358) (lf 13691805772) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 14227767374) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 1135043460572610656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975031351) (lf 8781388846397831544844) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 117653516173347) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 900815587817930792) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 1130493676355878932) (lf 6510338079) (lf 6510338079)) (node (lf 2072825) (lf 1044916484390305812) (lf 2072825) (lf 2072825))) (node (node (lf 88859811120682653817520134) (lf 1116992772810129424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 9371954890327439704108) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 1044926383417786406) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 8707800041680603316260) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 882796791127900198) (lf 1204357)) (node (lf 57728185999369) (lf 1143993478645661712) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899528773) (lf 1144009971320078382) (lf 4899528773) (lf 4899528773)) (node (lf 1621353596925313064) (lf 138004548419692) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 900799099506311300) (lf 3441021) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702701) (lf 105565196386356) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465358) (lf 963880277192065096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941681) (lf 792710509358055432) (lf 1941681) (lf 1941681))) (node (node (lf 9731940489) (lf 17046986878) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 139654889193596) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 1130531058946473992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957162926262) (lf 7674584203072756809742) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269907) (lf 16644177936) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 954873077803057192) (lf 8523358271) (lf 8523358271)) (node (lf 827459) (lf 747682760361295894) (lf 827459) (lf 827459)) (node (lf 3178761) (lf 828759098526203926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3227993) (lf 1062950678941237304) (lf 4630618117)) (node (lf 59926403915789) (lf 109961766567966) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 8265060178308352278580) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429645) (lf 1130533261190987832) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112711552835723) (lf 900809545336029200) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308920467) (lf 123157516910646) (lf 16308920467) (lf 16308920467)) (node (lf 12396644407632502259728) (lf 1144026463994495052) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 68727329415221) (lf 828759097586679816) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1243039680132456466) (lf 112163272884264) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1405158271937314856) (lf 1116992773749653534) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1810587) (lf 1130531059214909452) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 1071934784022298638) (lf 2072827) (lf 2072827))) (node (node (lf 1843345) (lf 864770297587630096) (lf 1843345) (lf 1843345)) (node (lf 1581121) (lf 136353669611560) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 747687700647411739) (lf 1990891) (lf 1990891)) (node (lf 3162391) (lf 7674593222366639472676) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 7674728341350577111096) (lf 1006706695)) (node (lf 130304812884133) (lf 14227767336) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 9371810780636921724982) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 114359611818054) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603750411) (lf 13087703092) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447589) (lf 117661166649416) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 138555109113934) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 9003056017858387312648) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777044238822162438) (lf 1135006073083625524) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 1144001175227056158) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 85221681184782) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544365527102) (lf 8560027921910960783380) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692565637) (lf 7379508356586416799760) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 7822230229749414133804) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1130534359360454692) (lf 15638241445) (lf 15638241445)) (node (lf 3260711) (lf 8781478931584518651940) (lf 3260711) (lf 3260711)))) (node (node (node (lf 747680011046158471) (lf 3285391) (lf 8560226106682844512324) (lf 747680011046158471)) (node (lf 105015240155303) (lf 16644407340) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 8265060184905422045248) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 1062977065811017832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187857) (lf 1597518) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 16912449614) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 11812429947) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 882782497476739084) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782210711) (lf 963886874261880867) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 900818886352863272) (lf 4362575925) (lf 4362575925)) (node (lf 8523604047) (lf 138000521658388) (lf 8523604047) (lf 8523604047)) (node (lf 2072769) (lf 6125057705276382412822) (lf 2072769) (lf 2072769))) (node (node (lf 127005338427527) (lf 1116998270368350224) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907571875973) (lf 7084369475098456277038) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798663) (lf 1071947981182058534) (lf 7986798663) (lf 7986798663)) (node (lf 3211577) (lf 9003056033251550101540) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1071947978161831974) (lf 1335431)) (node (lf 3020251147) (lf 1117010364996435984) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874311) (lf 1144050656471924782) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016101) (lf 138005085290612) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 11879686289) (lf 116560312827956) (lf 11879686289) (lf 11879686289)) (node (lf 44535523156041) (lf 7896161336625625464904) (lf 44535523156041) (lf 44535523156041)) (node (lf 15638077617) (lf 8559928836122088685576) (lf 15638077617) (lf 15638077617))) (node (node (lf 14026940557) (lf 900827138461597726) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 1008893184392364062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054145634376) (lf 1130537656016338952) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775554745) (lf 6789149494732342476814) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551960965571011592206) (lf 6641539514444890226704) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 1135017065582231592) (lf 4228243487) (lf 4228243487)) (node (lf 843811) (lf 828747553654112278) (lf 843811) (lf 843811)) (node (lf 3195149) (lf 828744799506333718) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 936856486444400708) (lf 9463472261)) (node (lf 11068532865973856059404) (lf 117658348077086) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 1008905279020580916) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726093) (lf 1130538758749208632) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552835717) (lf 107212048023568) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 109964048269376) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206733) (lf 1117010369022967884) (lf 15101206733) (lf 15101206733)) (node (lf 136905641320661) (lf 1044931879700856840) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14295408787) (lf 117653515862051) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 1116998271307874334) (lf 16711622839) (lf 16711622839)) (node (lf 1826971) (lf 1130537656284774412) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 6051207677487115059220) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 136349105848336) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 136353803845672) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 138000521789476) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 828759099465728036) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3342691) (lf 1062950674377523256) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 16912449576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 1117002670965063734) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 129752774836294) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370651179753903570950) (lf 12886237248) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 134702859460773) (lf 139651399532616) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704818709) (lf 1144050659022061652) (lf 5704818709) (lf 5704818709)) (node (lf 9150688575524852891828) (lf 6051198665889813790732) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282159251) (lf 918844280247222307) (lf 12282159251) (lf 12282159251)) (node (lf 1564851) (lf 9298167906335885885470) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 1130531059349127182) (lf 14832804045) (lf 14832804045)) (node (lf 17114833145) (lf 9002758786880050085908) (lf 17114833145) (lf 17114833145))) (node (node (lf 1026915284114751620) (lf 9297969740255699828752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 138000521805862) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 7674728330355460833316) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133315338245) (lf 3228021) (lf 1062963868517138502) (lf 40133315338245)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 1117009268706017344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 1130538761970434152) (lf 1958125) (lf 1958125))) (node (node (lf 44531361882121) (lf 14362632278) (lf 44531361882121) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 16644735060) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667591) (lf 1130484879457419272) (lf 7986667591) (lf 7986667591)) (node (lf 136905775308983) (lf 8560226075896518934540) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12416376981) (lf 9664004112) (lf 12416376981) (lf 12416376981)) (node (lf 8389107765) (lf 136351521865768) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 85222083837972) (lf 17114587351) (lf 17114587351)) (node (lf 1144052860462039232) (lf 738672806958759958) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 1035923583015338118) (lf 7822320286348798918672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167502018) (lf 9371765740242601426990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 101166881374235) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 9076861023945032040484) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p30905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10dc20f8d12a22b089414351139c7a0b046c7510f87260eea884c37b0e850fae1e883ea88170f4c20550a5911a206a825c2f7170141260de81ce8e871ccc3a146ab8e761aaa81ec3d10b8210ac1f546ab8d56152a818c2c10b8600e40e847f58b8210b430947d1866a1f4444687f488cf11442a884668197059c2c081ac818f031c00a80caa047064c1cf80db03451fe61c987f8a03f0e0431d8746a03b0dec2a98569202f162c1df900390a2214c4044f99844a0a4c1464f638e6e1584364874c9e4f071402185e105b60782790c4d30a1d1e1e00887870f0920e62c5875709cf227c425400b8016000488444e5876616321ffc5d507fd0f1e2e181ce862b071c18782008013002402c805d1f3203fc3508fa48507071c0ff407d85c6052a004c0ff01ee016c02e805700aa002479890432032069c03e400980b6017402b80091e4220e4801420389ca139c2a541358b0a06ea004c05d00ae00243508f26801303dc02a81a700fa002203dc1c70c0207fa004c05d0012382c704805501ee069c03d87cf01da0a0c0118179062a0dcc07b83c7220d002602a80f7034e002403ec27901e501ee053827f01d5002627b820300f601f407b805d02f6060c0b68f63026a40f43e78283050a069c0e3805501da0054852805d209240c47b18e0b1c12071c02a904500123f0c2f18b870402077c0f0860721660b4c3974f39804603b279bc00b0002443a79ac2b506e53c2e2af847e90af1b443974839879e03dc0d391068ff30dec1df47f78f921fda3c5c78b1072148a3aecae90ccb02bc53b458d8e721d72285c8770ff1080e178805900b6017402b805504063c2c7cc846d1f21080e17880ff00b6017402b805504063cc4821901908db09e4886420381ee016c02e805710ae3c843e7805b00ba215c801820308da405a284c3d9038a0144013446d80b6017402b8f2104fa407c13381a705e201ec03e80f700aa03b4011817908da142c8118699203a199434f901a88db0bc402a805b00ba015c79081a701ee03b40118179002a440413e901f04ce0f646f58de900f601f4236901b0b1a142426590230cca445480e458d8a96163414c81ba88db0f6421d85d508da1014265854a90af0bc402a81c703f6017402b88571e4e099c02b805d04f63cdc0e382f100f601f402e805700aa080430386011e723ccc33286991e690026160800890af09e414282672095002600480010bd2170c42b504b80ba080c81e9049034e071c178807b00fa03dc02a80ed220200540118179214a13dc02e83d91c1638241788055208a17a488b91130a16412c33290470bb611bc20384d70c2a44142915113a226152a88bc3d90a12132c8258665208e44562ed846f080d444e0e3853121f21432868c4d70a4511b62c6846d098d001e003800121a11ece44787b290e322344385111870606ea6b2cd671aca152a42bc61303a2205e3e488628f07178c02884028ccb17c400580090b7a189c30988610f06215c43885a30dd219923c7c849102d080e3c782f100b2016c02e805504063e44886c1c703f5080e07b817b0f9e080a09ac4df000e000409a50d18272434429150fd906a1f2644787c8840701ec03e805b00ba015c02a8f211e0a071c10184df0c0a180479b90fd1e651f3e0d380f08f1b1e343e7510b833202aa13bc27704e60dca87ec00b000217042f4910c8f1f442c3c786a100b2017402b90fd1f31442e07f805b00ba015c8858f3104f24062887c5c1221b184c86783ec826b148c41a888f0f6604d2885c05d2085442629190d307d9441e2c781baa20b219c881c87710711e3e2c7878ea20302a407650ff858a311287ec1a71e4d1e3e3c790f581ee06ea3ded0f50f7943ae32e828ca1bb43743de50a58c020802416c1c704011d0639987408f1f06c487580ff00f61e3a3cad0a510591e3e0dc805700ba01645158a5b032606742b787bd0f821e543c7884b105a295424a85290b1543ae03d90eb0722293a87dc73904061814303875ca1f3181c10050f7838e080a87ac8a1109543ce22a80aaa1e304fc0a28026a1df089414650ed8abe13b2875c1b1073628aa874c5530b15439e86d858a9057228441547b590ee1ed2437c88510dd439635486d8a1a343443d950e3911e2042870c86f110a204a86fc78f10591f7e44a87dea1bb1e54425858aa1b7224c42650d9902e21243e650d7870a430286ac52321a72044868c88f1069433e408888f10c543360ca819901d9225e3f7888b112d432e1128288a193169438850c78c061c42862c32906ce0a42861c1c903960dca860c22504c142fe39b838b0cb21d3285ec06b012e005407650bba1620eea3d7c80902021e463c887ae97cf0dec1bc8be68fdb22543f648b987b60f742a548b7917222dc01350b9817e074c13150b7855a42ca85ac0d30af2427a859c225070e0dca858c893100542be2ef8404a15b22343e840f181e2006c07950ab90020eea854c8ab10170eec3c9c7931015429e3c188570b45428e8518756a14b21ec45350a3914e1fa643d87e88fcb22843f250a1899613ba449c8951125427e0c98395077e068c84ec801213722843de509991521f0e42987c2913f228444f5097870e097284ac5a310c2223442b5093877e424644f88a110010f0e2b5856f16a90f062b5858a868f0f0c1a383c0a11f064c2b783950341) (ReplayFast.packedGroup 6 0x3edc0398f17084e141c06c80f904a63baa3c2cea7025600b47f68fe1084e17b41e986ab041e3edc0e382171fa23f148c08ff322e2141c40e881b104245d4447888d10ee1e143cb87b9010a055c178820103f6181413c8ff11e2e12444b791eaa303071c8d746ab9d4e3fb421c86aaa2ef04440754fef87a217048c04c0780620222435c19b03751aae7538fed10d613dc3058fe108960f4c2f6805d08221aac411881b1fbe212444688690f2e184c8c880890b763fbc8e0917690d7461c60391bd1d4e3f8402e886b23f1461e7c08fed0c163f8422585011731452e1e991ca8d5700c426ad16d0fe904be355854b025e1352603cea71fa23f8402e8c071f02461c435cfed0bda1e743ff886b0c2943e603a81c7063a43e2603cea71fc201747f6860b08963f148f285011f6e452c603827904f63c5c900cff10922325a1f6c3d107d947fe0df81eea3af06fc2f791d6a297099c7f685ed07a63a9c02e8411103622343cb808b011203dc002917722ea094c0cd80d1229547f61c48372a34306fc3db826923411e6e07c808684a703dc7e28fed04a61e6a8d4c5d9235147ee2df915aa3f300b40445187a30e02228d7c607235d47de31388598cce168c439888f10b147d60329160a3e7157c277400d801a03822d0c6670b421bc2202cf17080a03e40258eea907315b441c400f8be2003a436c88f10d943ce090809691130f642ea8045080a100c2af81c703fe025c879872709de1a3c2a084cf08fe02d401347a3911a1e8a43ac88510e9220e01180f48ff722843fd8352801f189c37888831112223c3ff88590f76168c0078156a3e304ac8f7c4df007604e28f6c6a90e1d478e24891e30f6d0366016812b01b202128f2c50123c947ae06780108f6f17cc248840e81b31e5c44687b70f3a1ffc4128799111e1e141e9841102aa10342cf80d9002147961e991e4a2ff141c17c917ea3cb082c2fd91e505ea469a27ac6ff064913c6278853109e9474e03491d2a3d31eec3ff883ca1e70f642ea8403080a04fc013822b016a038c87951e787b210128f2d1950821478e0709167103d47861b38286a297452c78b51df812a26fa8eec601236710fc8d951db8076137c09583ed02ae203c8ecc88d0f6d475e17a81eea3830f6402591c0a3ab124433351d3a33e46542fcc1bf0bf1474678b80f91dd5473e40884df111e20d429351cd8c4e18f28e5c501082147260958156a38f09e403d5195a32a208a8e2c1a72265470e408888f0f3202228e0c477080546fe13380eea37b05fc7aa51bb80ba467a8dcc31706360dca8dbc7ff111146d644788590b4522064468880a367175431251b181420424077512f837e016c2fcc5f9225d023617882008117022c000808ca35f0c4410051a98d521d2c36c4feda3523fb28d6c22d06e544868908810a35700c428a51a98d3a3f128d3c1bf0bf607ba8d2c6010629468e1e981bf0bf607bc20882f109ee1c528d0c823232a07b28cfc3d30bee13fc208519784f601ea80cc04f031d1e6e02a879b1d4e01b40378fe11f023edc80c8423232e0f4c28084111046212443486108f371e6c10780811f6e3f842f683d300ea3e0402a8501231e10423cdc4390f35466e0c48fd08fb317bc17a9169223e46423cdd19b1fc217b41e9805501121e743cd87ff109220943ec840f0822467c2808f80a33f015403a80711f6e3c5c0df80d503d9467640d888d0f2e02228cdcfe1005a3d542f683d300aa456c430888d10361044280817b1f0109463ce87ff10d61842122c251048a0dca8ccd0e31039465e106818d1fa1465642487d8a31f208c8c7860ca32714ec23c42538026006c2de8fef0b82094c7ef8477018946462de8612a31f2124434518d8c26103c8c5d0a510c146262488ff0a30f00b40bd8f548a2b0f442e584dd07d9144e28985390a2946162658510a3071aa42ef85b8a303137c1f6517fa2e245f68b98156a15f0f64857517b808e44ea8bcc2fd22d145de017802b1dd545d61e9841102aa45ce1778820a2e317dc2838410a2df456c02e916d90d20224193c8490f350c96192835f064d45ae01f8105229140c60de9030a2d306fc8b147d58faa459e44287a6a2cb06fc10581ed224602228b1c5ef00ca07ba38fc6a90e3e1c528b0c1bf02560bd40f7815722bf1f5c177c8770f710bae177835705d530ae0b385810a212f4e5ed8c2b07022f4a5edc37b06ee0de45ed46e3838a01240ed46dd8dc616a436e515d8e661564057901f0c7608fc44cc8990fc721ec3f1515b8bda184a8acc21d04dd455e2f181e2a2ab028406051538d521b6a8a8c6a90bbe1b6a8a7c3ab063d428e1378735214540662f685ef2031073e0de8035046e073a8a6c6a92285452e05080eaa293028406247178e721cdc3bf47138e2616c438b4f99874e3e628a3c0ef044e0284131514587b2156c2ae840686070c0c45287f391161fca8a1c6030eb61c428a0c25d04ca089c061513f8e221c3c18e850ea27b0c4c287513b8142030a89cc199018544de26686b2a26b207443ec88f10f944ce05080eca26307241138026a237017488d512f85ee07ba896c01f0b7144ae2fd840f87a6103a894c3d300d21042893c2ad06e544960e386050b71448e8568796a243223c3cc511fa15a218288ed0a5105d446e1e9840f010e446640d888d0f2d3ce600e8f38a22f)) (q (ReplayFast.packedGroup 6 0x14942c38589030e06347818f11025600cc8e481550f0e0bcc291809d0346136c3e2852c91130cfc19241ef83de007c0c080031112122464b850118b713fc7c58721193122260f785d5008a479c2018187031a007c0c080031efe37247748fcf01f646f48d285fd11123ed48d482f5064a3fac2818c5a911301bc44491dc83df06340c3801f008a060400191c109123dfc7f18ee91f9e3d4c02f809b025600cc0f78fb500de46ec04b46178c2e164430a51c1992e47048e380fb13fa04848e5c5011ef1471e2808ee0a3833ba407d91bd93fa46ee0908fc28fa7083417a85011f89165e037809683df06fc17a881b041a07bc3e985970f0d46ce430860ca34b122c2448fe6a1e713a4857401f8006007c20e8f14803f43cc047801f008a46642ea91e70806157c1ec8181234a17f48d9867d08fe150431585b90d7e061c27751a5800646ec07d91a4a34f26ec25289bca34b061c0c691a7234a17fc38e91b2a377107477451a5a34a10747f38feb0916140c50850f3a1e6000c8dbc41d1f8546be2c181aca353157c8d484ef0a8219f423f51a98bfa1aa438e87150e1e19b41d7885b03960c7a8d3d1a705d610747748f531fce3fa407d848b058a2762879c04521e5469e20e8fcea34b10747bf51a388aa442a8d0cdc91b96152a8cdc2ef002143161d590c4a3333e04001518981f63b928c3d1750b8200ec43190e307d9460e7758fe4a2ff17b420751758b82184225bd11d096d45c6818916fa32a44aa8b2c45f2079457e8af9030a2c70bc438c51618912121c78d47d581c21f540f6515f904a45763ed81eca2af3f1c1068fb0a27f09ec87dc6050505407e214841d1fb93e06219841d1fc502ae0cc80aa9eab01a48d1412f917204ba5c7c607227d03ce03880f29143019c8ba489580b64592447c42722dd1e162f78784911b17cc8d0488b8be64752443c06923c91f6610687d8910b0e048ae487b838e43ea43bc3d9171d217e0398f8090bb108c8fd485b87b2460a429c3d322e10f1e0de83c690a31ccc80f44678942119a0cec1930339068e0c981a28e931ccc3a441d1837a07421f3c3d107cd0fa61e883e8834b064c0d241a1832606820cfc193033d07c60df81f083d706fc0f5441187a610420f6c1bf03d91d4e39a87528eb31cd43ac47558e6a1d523a8c7350ea11d163998744881b0f4c20647478e661d1a3abc7350ead21262168f54901b1c6c8d447c5901a1f123d8c80d0f611ff642987fc8fff214c42847a98ffe1ea23d0c7ff0f411e763ff879c9077212441d48239092208a414c87b10511f7643d87dc8f5b21ec3d647ef91161fba3c4c8950f110d4e44a8352904f2254413483f914220fa3f8c8a10fe1211e43b888690632214418479f911e1e7a3c0c88d0f01168e42f85a2908b21742d1484390b6168a296c8470a592106421852c907f20fc29647fd908a14b23c4c8410a590d4e3fe835280231e2400847818f02004289bc5fb00d2122420747b780c61eda895c069234d447e21291baa17f07148ab50b78e7644da0e7c5c9039d40c6034912a8197065406550238af2408a7f9c21320610ffe1ec83fe862b01d418a4131832e04c2359c73b0d6508c60e4823083fb071c0fe445987b611620f1c1c503c507860e281e083bb07140ee41df838a077a200c3d90801101e1ec84068c5f1cf431742b983960ae20edc1c503b506b60ca81ac8e9b1cdc3a6440387b2100a7f8c07523493fbe03991c68f070f643c14fed8ac642fa7f0cfb51fba17bc3554fdf80c601a47864b8f88e2100a046c4cb0a19000e0018181011907ee5df877b171d03ce0e380f302ca07ea7e8c15d004d3e0608780968f9f04343e746ab885a1eea0f7c5ef037e1aac0f7426585aa0dca046cf81011a019c7f041ff80de071c13c81fe84bf097c1ac82649f8b01940df91c922be458a7dbc42d1fdd3d5601d8fee9e2f46642074eeb8bb64702753c3ab216d25be03791808fb71ffc3ed481b841a475a046c003030e02323dcc45508fd139608780ec880b0054077408d811a063400142738afe1392046cf551fda3f842f68fd1011a3edc1068273103502367f08fed1fa2108c7aa85ed07a6000c0e3806f04e63e040958501080a10447f988210c0e21dc3dc808d239109ce0c08002815711541ec81c703ea09ec13982790b7202ac23b862e90373e042809160902318a42dc47bb80761fd48678fee8f4f1bc48db87ba8f0b08342fc86aba23e184a202c3d322fd094e3c3881c80073a9c001805d1fc103668f48156800710147aa8fed1fc217b41e98ea7084e036427b8411103e22143d3881b111a1e5c355820f1f6e085c7e88fc50f0a01d403982530a263c5c04285070006099c13d918901c11e167f68ea70d56083c7db82171fa246040bf8512880b3fb47f085ed07a63a9c21380d909ee104440d888d10661e5c40e888f10221aac1078fb7038e085c7e88fc50c1600b42258fef010a3f7c1ec82532302144c18783150a4607ec2d284d704f21012129cfed1d4e1aac1078fb700e6094c8e840d99fda3a9c35582171fa2060c06c4507838e0c4430381fc81b33e0406c8f551fda3a9c3558217233508060e3820103fe0c2413b40d99fda3a9c7f084270d56083c7db81c7042e3f447e2860b0f0a01cc78b80d91fe60c4430381fd089609ec280920081b33fb475386ab041e) (ReplayFast.packedGroup 6 0x16c10791f888fb11f42998482903700ec40d49758bf601a485691bf03d925ce32886a292cb17b420f840f103e4294418886112c921d6142860521ed1f6614290fa8b2714043ec40eb804e05bc075415ba21a03ac178819b02b5161e1d68322813b17b4431886121c6429481e84a3081d007e04e8f15013a161c00f84130b263c6c2f981811e12019c280815910420bbc0378187031a3c0c78891c905e20be441686071e39164e1e9806f0826181441682f1030e06047818f0900ce14048e482ef104205642c885ed23b63c6421f8f1282b3019c8a5409d8b0e02740378601105a0bc41418267003e10fc2098003030e06040ac848900c6164c8cb8f7913b23d322c9c41300061224031897300c6104c8ab881d103e2084871887505de164c28091c90d3a3d322c9cf871e7e222c01d84df0b260fb24b9cf7d1ea225d42808f7c82b31a747e1409d831a056404e80630006122400f8413088601144b991891f8e17b42078821214a440c4308f4f1f92176c23b840709ae06048e5852293b314044bacc8f081925ce04e81590006122400f80951422228628081811ef11a9615682e482b3161c0378121030e027489f8003003e104c22180450302056435245958c0e0a0a0acc0630912455c41082ef02b23f4c7c18f570a02472417882f9105a181c7fc4159891203ec45084890bda455c85288611042211c88182ef103e21d47a7860d0b2616540ac82670cce3e1c7fd850108ee3c5a0acc0630506443430382f112e614040ac80d1182125ce7c587d90de122862f69157214a218440f8875238e3b847778edf02561834450859301a2199a352d13f0912284424491570a0242947c188610bda3d3c34b8f84813b02747e14245845a16e2055c71b0cfe179204ec58700de000c89f91a5031a000c04e80fb0b0e01bc0908187227e007c20981811b92372c7f184431fce3dfc7a98ee9008a17a402f812b13b23fac3038283105a0eac18b8245018e03041f8847701563f9435286f50b7a3d3c313897512e642524eccfcf1fc6140c17c815723b21a5c4308f4f1fc902767f181810242161c037913f003e104c00184431fce3f3c04e8045142626ec3038283030e0a6413389f31ffa0ccc25989d908b60bac36886cf080d02767bf809d1421455e03187b7081a14047c350d1a31e103a80fc5ed0b82463278bcf170a453ff62f4882f106221c443286670b261832051c0a304613f8604e8f7e9fbf21244b3d0cf0c19161e4b385871e1d259e2c38fb1003e104c0c08fdf031a161c0018f79030e259c21f91371f82208488185011e1a3d327efc5871f85259e20981ef1f8612247bc89671f61033e2fd83d300c206fc095803b0f0e033c4504fdb88ba40f2786c4df0a45206e26f83e88e4b14048e445878d3a007c20985871e1a3c6478a87251fbe06047848501082220943ed881b1fc13dee88188209eb3467c27f901e8b0f007c22180450826000c2c38fb91f6a122403185ed081e2084852910310c23d3c7dd85db03023ddc2808f5901f63b8c23b90d1080d3d667da8501024228422c3c18d0b0d3c5e26b84070bb6177c7ac84e11ff9161e00f841300063c5c7e98fe3226e208417780610302061c7c18f570a02161a7a7c5bd0c193c5e00f818703020184392841300063c5c7e78f4f1ef644dc2808821214a0bbc88188612392148c17e84d709c23f6c7ec860d101a16f47ea4f17882608348ab88611e2d455e03090ad214a206c89b8f7ea03f208488185249fc306347884fdd80ca206a7c0d1cf109105460a887869e2f104c30b4edb828204c26a3c5bf0c25316e01b916492cf259c7df49658966184422d8c5a8fa701142ea84028e4b17bc2fd8fe289b717fc3928624803f259400f803f0302136c7848f150a02019c0c38117031a3c0c2cb8f111e1a0bd42fd91c922e610422c3c2f52391136e0c089650fa6007c08b818d007e165c2c3800302aa1f4c001818112ca007c08b818d007e165c26d85869a8700ec28a458780063dfc7e78fb505ea3f0c3438fe704d2469462c8c050756161a3e9c7d300de007c01f8117012d316e2dd84028fb313fc7c547d3831a259400f8181030e1f647848f031e223c6478687d31e292fe628091f48fb3000c3ec8f7b02aa3f3a3eccbf918b612247f18f531f6a08343ec4c5b992e316c2808fb498b7017c17a8c5b041a3f8c7ab91370a02323e41082ef2391316e17a91711fc63d4c3ecc7d923063f825fccf7f1e7e3e0c7bb820d0bde44dc35590a51efa218477591911f09259e17a917092cb000c7c0869d236d257e608815317f1161e2c382908f8b17fc38e91ec8b0f0d9c18f41efa2ae3efa00fc01f0302000c80f81ef1db63c4c784845f1e2a140464781871e06137c2c48c9e83df000c00f901f030207bc0c3858700be000c0aa8fdd1dd23d4c1e880370136117c09584df07d2203c3c0895f12ca16262af84ed0a8211ea2c3cf7f09b7122462d8c9683df000c00f901f030207bc02f818702aa3f747f18ee91ea60f4401b91650b82026c095880f21c61e04431859f0c190bce037913e83df3b847c18f7f1efa17b42448063006e3c5c8b241558912140464b409d8a02140c7f5401f830207bc7848edb003e000c04e8f191e2a140464b91610d0e3c3a04ecf091a86351c78a83d300ce14042f689670822207441082ef2206))) (q (q (ReplayFast.packedGroup 6 0x135483d448d80c23b6402e908b022a123479e87b7104a208c3ce88690112422c79e8491022a018476c8e89210e03f44dd44698b8211a2744c841211204540308ed9005e00c40168fff20f63dd42f18471080e13a442e908c891b018476c848d005e3ffc8aa824d20a51236050848d20f63a24843847101853a260308ed900ba422c42090890bd20454243919d081d123e2f48487231912360308ed900ba04548e18841211217040308ed900ba02b484585e9022a3a2474680890f2e42942078411091a123c243846890831a7482948298baa10ec2644555809e43ca264c04b10ed11a61f683eb0aaa1324234882910813fee083915481071e5c0414feb8bae19ae16c81e08cd30b0c7f545998cd216643354ff98b9e0faa7f5c5cd03a13f263ce80889f5f17cc01580ff090e446a3fbc14705d11f2e229862e8f6b0ab4191472b8fee0cd209cc7b5027111b6133915e84031cac0444115a116018476c820100523f24844846d022a3c040258049008e41ec7ff8f75040e173c81690531fde3cf402b869f210e03f4042872b8f32438c7744115a0a63f248448029002600540308ed91fd640b4103820b1ffe41ac028907b210a1f2c08a8f8b210d04567f5902d0bae42142fa80611db2016c7d780851e7a1e643cb811521c642b428a908d0e560b6c07781dd04ce0a4c0f882f106891f2e0308ed901fe1f2a7f5c0611db23fbc03d8f3d04ce015c04d80f923c642127e4c013002a018476c820f042a40b48298fff00a2012483d8f01086242140308ed91f163ebc8438f3d04f204540774201a116018476c82011e023f2423690891fcf109c842446d88da414a7f2d08500c2109476c4fc99f924212125c24b05ae076a7e4c0611db23a3c7458f8b210e3ebc79e8fc92112083c10b8215205a41ac8298fff00e609e4886828306120c342d281e103be0b5c12183729f931a7c8294faf805603e413b4f8b8be60174015848701fe3b867c3840e84ef015c7c5420180c23b641008fff20a6085434e90888403018476c8ee120d60804816820f04ed3b860308ed9042e09de8299089049a3c22100ce8f1d16414c770824d03be1b8c2d285a7059a080413b801b03fa08c418683729f171edc7c3d11901093b8616b8ee09f0b019417a91fe9efb17840f04817807a10640e8881722b53d4615683ab06453c762758f1b8a5e144278bc38721813c560a390a09e2705840984f098bae077a781c03d0b9e3ba416088190f1a0742774c4df07d9018603090529dc309540ed4edf8a021074208481f8c02175c0adc82d0506078475381de81d7178c0f0406180c240b403780eb02b60494774907b085a3c0a0add08701d60184816806f086610a4844907b00f60a6c0ad40eb80c240b4179908b00de03ac79e908500c61edc248881f22ce3b7c780809b1e12421c07d80e104ce44341788ee09e130184816806f024a3ba483d81871eea3b7c780803301d63cf4179908b210a1edc40e90e31f6e3c0e34f90889dd3011421e80969dbf03ac79e8061205a0bcc84590850f6e2074871806f030e3dd401f8119012e3b7c220843d2112212483d4edf82320184816806f007e03ac79e82f3211642143db881d0f92061c7ba8ee902b642240c0818d1f5e41ac76f8ff305e23ffc88682971ddf178c0ef4ee99dd23b867708edf81d63cf4030902d05e6422c84287b710420bbc0c38f7502563b7a774c11900c240b4037803f012e0bc4416860108853b7e031850102ad30462e08fde942304ac8cd8156903709340ef406183023ebc84281871eea206c0758f3d00c217ec0ac850110420bbc8e482f514212fe60ac85010f171e2c41042538256026c01983d304a605624bac04303b5206e236908908464212236c46d0f971a7c843446d883a4212075cbf900d6043c07587cb20f6056c8448045012e4214608841303023ebc033850102b2208417791c905e20634835820d08da40b23e5ca1101d6043c0358e8f1d161f2c7ff804310364224106902d03fe09e42d2910d03be0784156824b04860dcc1d680f09037010c4ba84131fde11042eb902d210a421c0ef85fb049a3c0422f881b17f3061c7ba481b90363ba4407497581d6043c035809700863ffc0c6906b0f97084c10290891fde40b23dac7b50f9503ae087806b030e3dd4075908902b641ec01d897500863ffc2e7818d20d60b040e887cb0f6a47c47704975821e01ac04b841312e9056e022843f012d03ae0c08c11030e3dd4355907b00d6043c0228097210a0f4c20980eb1e0200cc7d7851302560564033850117f22074410893f205a1e1c17782790132056a4bac97521123fbc816908517f317ec0c68181030e41ac7d78bf91ee930462f385ef03fe40b24bad0850bda3b7a075cf03014200fc087806b012e104c7848fff0b86304483d83d9210a17b43088861214a25d40ac902d1f5e071c13c80eb221930467848fff00d600fc087809708263c0c6088eef205a179c0ff4f0980d600fc087809708263c0c050824d018a077c2d283f103fe41ec608902c9e07028401f810f1e063ffc12680c09e07084c5084eef807a170c308886321c61f241f5904908b608cc8b54edf9dbe3ba685281591dc306047d74edf8b8221848ad4c118bde45d4431886121c642b44248f75031605f48358fdd1f5d28460c6906a93b317bc10781ec8907) (ReplayFast.packedGroup 6 0x13e0278e050b8214543cd87f50bd638746ee85e70bd238842ec86a9038e204470c404f832e0664284804f1b7a009c2e181c70c2617bc6ee4969928e38447c389471c220c3c70085ad12d246040cb8199004e0f647028e090b82061c0c08d751b3614047f55181808a010c0208e051b7a35d41098f0292d310b49039208861f46044a38e110b5a0c3c90481831b36065c0cc818d240a009c1ec8e09089214044b452059f0e38428c0c9471c220c3c0c181970a7e06648f880271f0f07140e38dbd1bba0824464430f928e384469492051bba4604710830f1b363e1c2118e089f0f140c7c3920b031a3422905d203032e066410a8dbd0a1201347028d750c5a434c7864f87a4063e1c2f5430f832e14fc2a28195061e14340bc5209882610b42198e051c1a176c6875205a40a10e42168d09240f01147025205a40a17bc9018d290c223e1e014886310d2438c1938f8700123422902c209041e36f40218d088bd717ac3094f87808a010470288491ae9214e7c38852a40717042e18e0500a236f28f7c1d304b5013e028804f1b7a3fcc6ba4e8f80ba3822687c46f0805340e02e82110111252e1058088928f1a3c2d6c36d06b609842d68e151a52251c70280451a12252c2128e089297011468480511b7a08dc014853f0a8a252c10a8211040e38447008ddd23023fc471085111b36140c539494b9d1e073a4a3cd291c2a16b42a485370a8a0f7c2318481128e08dc6de804d1aea13b426f8ae2928f14dc2a483df090234a470a846306b60db41308a6c928b0aec8f74929925201440228d029253343c0218dc48b5b252c494835b06da09842a4819706c614dc0cc81951c2a34a470c8dbd0b5a08dc24083d9004e071c1448ddd128a09a407a8d4c92530d6c1b682610a92065c29b81991c2a34a44a58dbd046e16b423f848107b2009c0e38ddd125208243428e108b5b36f411b81970332251c23084631c1a38141ec8027038e16b46ee8403087a34241038928929734a470a8549032e14dc0cc81c50a12009c2408e0508c623ba4a4c3950779251e0cb81991292252c0134945832e06644a38945004d1e2e27f878b233d480616d81dca3fb147450251fb8c7e19242dc51f187ba143a8f6c553231947ae2c086ff02ee144217fc39105fe0ef4402c7f3100918ae39e862b0a9547a625d83f3089905d60b88175004d479626584eca3c708ac14651dd8d861b4c2dc4fbb843a03547dd4ff58b62169436f4fbb8742198c85147b18f6221521a4c61b088509062a0853b0a2108f6120834904792d062b6856f16813aae83b8ed3083641f2147ceab1fea083c7dd428b851e0d8414551db8c9a11e28e3c70b238d475e1dd91d5a1221d528e8c7e504d5473e30381fc834b15ec1d186ef0349472e039910ca38f05b419150eb874615ec3ab42bd857a1fea3acc5dd03bd06960a98759213206923f5c0cd21d509be3f5826e912f17740ee47eb8f861faa165c8970595471610e823ea38718ec2ac874890a3156442851c183e6453a8dfc7030e1246f632586410b7146ee1cb8754a36f0ccc88751b186fe1aec3a240b3817202ca8d4c333077546963ec8324816702cc013519d855a0ba28cdc53b08fd465e2ed91e6a31b0eec8588746a313150423f446588a211928c1c14709dd45ce33a83b3051201cc146516b899e04c28b3c207200d45962bc80db0349458612d915f8bba07828abc4cb0a1d452e0f38300a24301cc01351198ca243ee05e8260a1ef226411d50f387461d5484c81a2a1ab15dc2288794a12b198c3ab47958eae1e5424b508d86ce0972845c7fd115142261d3828ca10f1bbc3aa50858dca1d5283dc5e103b941ae02681daa0a705343728322a05b175c0ee4fff80b610942fd8089223210427f5c4df007643541f64fe78bae3f9602181de8cd319a4161872a9e7b00f433490d90a293c062fd81ec9db31b7c36c82ad23f921d60398874910701c444181789d1f1f341938009801202223f3c5ef00b627648ff82a707320d4c3f3826e9d1b00b48fc91211f6d301e34382608fb301cc3ec479b8bde1fd2316c02d085e3ba230ac04903bd045608a90528b3f20041df440d8bc63a32186c327010d0c260268fea82b7178c028815a84a3012c200406180c2414a125c5e300a2101a121c5ed084e00bc045c5c304a10186045860500c23b647478e8b04f6185414181fd0036004c3439089042e08548358fff061a0c24125837304860546316823081bf103c20680df0b3e054230ac08b0c2a1a1c84446159e7a018476c86151fce018476c805702163c043cd8fff108300bc044479b80c23b64126804903be178c603907a8c2b022c0308ed91e7a015c3cb90a5210a109c2f6840f09121a3484341158d16022a085c02b00ae1e6a045c08b064e21a47f2908b108242242f481150c29022e7f2810b1e0204540308ed9205a0026004808aa05b3f940308ed902163c04015811501113ff602682e31ef93dd616d81e09d1b01448f34e89a14a0562128c251010d259686783ea88b3005422c410b908242240308ed90872042a09cc13903a1135613c91b0891b041c8e2410ba10a422c42090890bd204540308ed900ba123407b810b081e446c4118029006221a483d8e89210e112c4b2410b8922121c79e810b210d12360308ed900ba422c42090890bd2045424680290096)) (q (ReplayFast.packedGroup 6 0x33c184c1871b1107ae0a783df01ae14fc29b854503d637cc03a8e5f1b5e0c2471a81890a1e3624276850109be327a184c0611cda0c2410b869f1ced0c260f58df3029e035c03a8daf1cbe14fc2a285010a1e2e620f5c031029e035c02a81eb1c6a082c4a587990f2e0c9c87190ad214a21a472f91ab0bf21e6c7428e8b1cee17fc354871d1ea907ae0308e6d024e0c220a7c4171cbd035e0a78e7708da393421680d71a7207ac8668d6108e20f2468c447188e211b472685370a8a01042768d8909be2b52238c1eb219a11b4726814f1cee358423884191cbd11c60f580d71a72065c0cc88b701f2025c68c446d829e39dc0cb819907b211b40138e5f0846239a236c0d71a7207ac0a78e77008a34648668d6108720f2607c898a83d707ac06bc0611cda047c06b43098792441a06bce5f029e39dc0308e6d04fa39342e081991c2a0c24236845b08e20304119824d1ba200f47fc88190f1a412410a80d71a3111c618480611cda09f472685c1005200fc02483eb1a32374440c805d042a3f22236c30900c239b413e8e4d0332030c01f8049008e34646e88d8900ba0854746427d809609f2184c0611cda109c20c8d191c9a00fc13ec471227109de1b6835b0332030c063804904b907ae2d68061024e39b20a7c0611cda053c0308e6d03d6397c08f90cd1ac212443428e8083d701847368e5f03d634642128ad283d7035c0a7c69f0b59035e08d808b807e025a030c0611a7209dc02580d7029e046413e809704fa035c0a781eb1ac2397c244836d06c601bc6f9808b1cee1a1c740829104d21074602408b81ae01bc6f9827d03d6358472f84890116374420f8209172909f60f58d611cbe122429f80d704ee022c6e88545087e39dc13e8e1d00de01b46f98daf0a1e08242808bac84fb104c0f58d611cbe122403180d704ee10fc73b85ed081e20943ed80611a72053c08c808b1ba206540e388bd124637cc068820903d9053e24e80d700c234e4045836d06b6097408b814e81af38540f58d611a32015c07e808b1ba200bc72f84890842035c71a8ee101bf17cc2fd85f71d0237cc745827b0a0d035e68c8e5f084207ac6b084891c2a03f40458dd1005e0654108911b0be617ec7408df304f62c745b880d701bd09de70a849d0a6e152423c80611a72066413b803f0232030a13bce4d1cbe10540f58d61091212740308d391a3203f408e844513f907ae0308d391c2a04240458dd1219a01ac68c80731be6081c70a80611a7204240ca81eb04fa03c20f5ce5f0bf601a470a80611a720424866806b1a3210840ca8e81090e11b4078414f8a9214dc0cc80c70182012c23c408b80c234e402481991c2a093408e80c080c302b40308d6104ee022c1848df28117022c68c81e503d6485470a8e5f1f16053a184c199032a01cc2d6827922ed09de04584351a3107ae0458d1900b600ac07f80611ac2021c3cb90ad214a065472f85fb22563b7c20881ed05e236bc27b82671105022e0308d61015a06640ca806b09ca16b2030c0610912397a030ce1500c2346407d8121131d018607d80cd093a02b403c80610252486472f4061805603ec04d849d0a9214dc056847f00c238d40458e81091607ac3cf830904ee393422f80b084ef1e0c20982771cbd0c266e8821114a9022e045802b01f6026c21a80df80ae44fc03a8e5f1b5e0f4c24480850f321e5c85287a301bd018607d808b005601847408e5f084209da030c057019a10d4302827b062a141c6d78e5f10a601820f5c81d1cbe10843db408b8056015c07d809b093a152429b80ad08fe37cc0df859d1b5e022c1059215040e38d470a8dd1061236240f5812b0bea1e1c3d2868701c2122c74045f587a244dc726408b886a042c891809b01f6015c6f985f51d0216746d7810b0f32438c70a808b22d21a1c73b408b805612742a48537015a11fc17a8e350d0e39dc62d8e4d226e022c6e851378a6e151402885e304961f567ba81e10f030b64277459d9be6167421a810b0f2e429489b8e5e8beb09a42fa848b0fa916766f9820b030638d20f5c269029f1a1c74040dd837e1e8c85681ed03d603742ce814f0f01022e10384370bde022a90cc489131d485e2bd81a2a42b37cc1078e76a4273bbc6e852118b7a083c308520f8c1a433c62d4d5b9c22109c70447e38fc6201a6abc5490a7e14dc2a28d5b1aca121c6ab520d832a06ea905cddd041e3842855d023213642aa7d7c4211f5d441e0ca9106a4131bdc2864bfb8a023ffa59ac5fb23e9221e004836d0a7e0d8c2a28d29110e353407c8d0900da01bc6cd82871c12143c280818d128b37746cd836306d20654700831f05ea2cd40688bfa910f004c29f854500d601cc0388d091c1237746cd80ff1c1a221c28784250a022b5a443c02b082617ec0ac8501110e20747ff8e010f66083c10381891c2236f46ba85d70876078409589451c09481e904842d240d482672084231c91481e20b8e5a9a1f176c022843d1a1d481629f85370a8a061c0c0818d09da35e42878d9f1c4a38a426f91818a0225ea7c3c41f08563902710c33f02da1bfc1914e1d832e06641ec8045004d25a620a8e48928f05b40c7424380ba090a187c05d0821013e3149124801316b469489471c220c3c70089691a1200ac10b843900121e6419390e30f9221a402783d91c0a3824408c5ed0fe9) (ReplayFast.packedGroup 6 0x42e2a2853709da065c0cc8d711bd2042c6f24139831a037406f835b0a7e0da42a281390b2e025c035850f022607ac6b88d4b1bd214046ee80610d0e0b946dc8df70582124461e41eb822614fc2a2850f031a0da41b1831f06da0bd410281eb050e38246a68501128a27aa0f5c36d06c6065403086871b923514148807f1ba9044e6cb82051b3601846c940df8226037c2cb806f029f048408b800881bf378406f81398242047e08b808f0011044e6bc8d9f032e14fc29b8545033210fc2768e250a1e38a4085c4df0a0225ec4bc8091004d037e6cf8065037e35e429f8545012e01ac6a8850f1c5214042fd80df1a1e3bac7168d2d083a094a06fcd790a6e15142768e2509be105c64f40dd802600fc3498008819f0634067804301ba037c7188dcd040a37ba06fc0df042608346dc40df9b8208246f040dd8086011406e80df1b3e35e4009803f00120bcc71c85e9008a38940148fb7085a203c85281591c51037e02180790426364c6b689290b8210b47f585011b9103761ad836905ca36147188dcd058239246c285370a8a13b426f8a9e819f06340cb835b0a6e0da42a28199019e36147188e1100c20b946e68205058237bc0e3806f1c3a009c72484ed09be2552067c18d019e03746ee820d1c0103760e3806f1c3a002408b809b01af110c04b40cf831a065c0cc8061019e084c1048de1038e01bc70e9205004d033e2a481970a7e14dc2a281991b2635b46e0820d1b72071c0378e1d004e13b46e291f109be46048d0409b88e644e203fc2690922257c595407d92d2396a030c0430083093c3ac403580c239b401a841300fa393403f8dd1007a173c04d8d19088239dc72f85ed0082084c71a81851b5e056440e90e31dd2062c6c44041806a0184736809b1a32397c2208e7700fa393403f8dd10b9e104c02090e310c6456a020c03500c239b404d8d191cbe110473b807d1c9a01fc6e885cf007a104c0cb83ed1dd2135c6c4804102960aec40b409b9cbe01f4726807f1ba2173c01e8035082614fc2a2809b1b5e143c28080cf1a0638d470a80df061e2074871862d03123622067c03500f201f42248e5f1c9a104c3cc879721c642948d5911f02b23a1474585f30f8a1d6c740409b806a01e403e8449013601fc6e88207042237cc7f88e348137397c02e807d1c9a01fc6e885cf007a00d4209817b0402362203fc0611cda01fc00980490b5a00d4021807d0d3e112203fc1eb038a01f47268035032e14fc29b8545033201fc68c8e5f01363a1427584dd019e02440be80271b5e47c48c040cf806a01fc68c809b00fa393472f85ed0b820714209819706b60da40cc8d8900763ba440790a502b236bc03680270b5607840c282e8813700d403f8d191cbe17b403e8e4d0b82104c7938e351ffa36243558feb041a13fc2808df31d1643e46d7407f80fa01e43058449006901f60308e6d00fa34e408f827c80fb018473680351cbe10f468c805d087639dc2f68413032e14fc29b8545033201fc6e8850900a2178c03e8d890136485410b807300ea38d46b08daf0a1e3dd428082531d0a13bc2708976813701847368035087a346403f8dd10332065c284802b1cbe017421d8e770bda104c0ca80890f2e42b48528159081e36bc03880751ac237cc07c81ed01b613944be407d80fe374402880611cda00d421e8d190056397c02e843b1cee104c0cb809b01120c9c434885d1d0a13a403e409b8bc601440308e6d006a10f468c843b1cee085c0f082d91c6901fe0308e6d006a10f468c802b087639dc10a85c3111e397a01ac0d7021600d46b0806b00fd020e2e682c7027100d608580d7006a36bc036807f9a32109472f4035819e393406b801300c239b404180351a3200bc0158dd11a72178c43b40358106033c72680d700260184736836d06b601fc08d81251a72098401a921280ff020c06e810b019e39340308e6d01ee01fc13e8d191a7200cc184408380c239b40418d190136048c06ec1131cbe05346f9853f06c60da42a2818d0a1e38d418f850105ea27aa04dc0d70106346472f83d3022637cc0df80cf1c9a01540308e6d01ee09f469c809b031a061c71a8d890a020bd45084083819e39340308e6d010603dc07c827d1a71020e08980611cda3854041869f2429020e08980d71be6033c726805500c239b4272827d1a72026c0a780dd0105053e0ca899d01b626ea089c10b01ae0184736806f1cbe3464213814f1ced042e0308e6d08e2035c08580731ac211b468c83c9019e39340308e6d04fa34e407c89b8821711b468c83c9019e393406b80611cda37cc0858d61022601c413e8e5f1b5e34e40158bfa821737cc2368d19079206540678e4d01ae01540308e6d1cbe17ec272827d1a7200ac07c810b2236268c3cb80db215a07b2272c0611cda11c60938e1488db0f240ca80d700aa0184736853f0a8a01ac037806d024635846f98e5f1b5e143c2fd850102b22d14500882501a245721e4c0cf1c9a035c02a80611cda0f2468c806b00de01b40918d611be6397c6d7827d030e06fc2fd8d3904a636221e4c3c903d707ac73b43c9819e393406b80130a6e151410a82171ba238d42f181e11eea1e048f341eb80c239b40a7c69f1c29033e70a814f01ae0184736853f0a8a049c0f58d1900d601bc0368d611be6397c6d7850f0bf614040ac8a01103a)))) (q (q (q (ReplayFast.packedGroup 6 0x167a708c3ef08f938261758e058d0a13c2700d09d034537de1c98395165921ee1c3836705a2096a43ac87510f601d40d64df3956e2a346f78a5a850701d41414def83ce0cc48004de986ce0d641b682449bcb0d9c1ac82e69bc3039c0134ddd827a009a6eac2b10d6537461588dcd85ce0ba402681de9b931ad43974dc58d6a1b443a2855715f937063a38a0194022272139c6f704e536f615780269b730e1c85990c3056216e26d7c55f07de25e4275426fa0460e7c1374da386862c326cfc55915cd2fee3848bfa8f231e444044d9b851236141464d939b262c426cbc45308aa08c26c9c76516190916861824506e536260248f0897fb0e4c5fe4d8580e620b25fec39117f900960c885b9004a03ba6bfc18306c535e615883729aeb0f642214d7181a2068a0cec153033935b62d485a50e2935a61b990c3045216e26b0c07510f5355e6ab8c1301a62cb26adc1d504bd355e06880d516a53546225806b228d353602584068d5b1ab42dc4d4b80d60d8a6a2c06f221934e61f784789a5b029c1184d2981a615e40d14d1983a6097a681c2cd06e533de2c183b50b19327e33c85b8987b0b341314bfb8e0616e211fc63b047d2eb611487ca968b0e4485d4b2b8aea068a508c3950345221633b87ca869b0dec4288885113a0d34500c793077d27ae1d6837293b308a431749a386560d1a40dc049103525ee0a98575034125e62a0847892ef0fbc4b8c14709e125a61568165064517961f885e492bf0fbc278495b8b72252c0fa832092b30d9c131495585a2098a4a5c6f50dfa16e211fc0af047d25163f288008b0f0ab42c34929870e0a5c0ea866f844a097220ac66f0ce616e2055c7210155027620a809c90731cd441c41eb887207aa0a7c5fb029d026e20f809a924717bc90848c186f647b245ec05b1295205e2128d028b9f173c40b48b7885a3e022e6c419203d0f262f48f4e81eb173407a407d879201f2446c3af238d21de2bb8fba90a715ec879479b841a1e6a3e9c29f2231120e21c84828f9b10847c547c780ce3b7a121c21504851e9601d8ee88beb15ec2fa45ad873a16b226ac07309a91e7e01e8ff88f3301a4780478f8bc248023c6c55723611e1e21791aa8eb30e048e146938bae0782342c0511ddd1a0621f87d28cfb014485f462d8746426c44f857b0bea0684372814d0a2117e644e87930ff117d61d187548b5b15cc843459d8dea1bf48fd44e986f20ee2273c57b2136227c0d082f90ea913961988346891f160c1da858d067e05948d2836288eb139c3aa44738da2460a238c165075a0c7a236c289051a02848904469870e42341734363876a46ba184c46b08ea152a183c5d9009d0c1601885c1111d041e083917a84fb0c1c1a5830483db016c4ec41eb8b82259c8d5415b8c0e20b20a7c159232a3e1209cc06f0c0e056a08fc1970332053a07ac2c703a1026e034848e80c301c407a40358136342408f8309006a018420981eb001244e413e8477027107ae0488061806a14fc2a281eb0012221c036850f00c238447048d9b03da140450041eda40e343c2198e0c80c307ac0048061006a19f41b1806f06da01ac14381ed1bb907ae18481eb00690f267c38e5708323912184c013007e002213ec19904b2030209ccdbd1c0a00f409c425380d22232100c03d0b9e41220f6ce091c3201ac6a6849104d22dc20f5c199018219440614191804244b209cc061006a066406180c108b608cc12c8dbd0b9e0fac86c9048813700d4347809a8227041c899409b806a04e404d84131dd6044a04dc09b1c21053e0e28049004d026e09c8061006a0664704805d0bda026c0a780870f320c9c87187c910d206440f580c9240618420f5c45b08e611dc706903d1c0906460308035046609641e38dbc829f06640a7409b80ba00d40cc80f7013600a401880c308ee381204dc0f700c200d40cc81910186026c060845b08ee383411982591c0a40f46de88190f1a0f1a0c8c0f70bda33dc05680610322012c02492031c0a36f40f580c704660f1c3e387cd214a1e3c207841107d611442b884a308d107ae0258e050bda018401a84731c1a02748ba414f805200c40178e051b7a11dc12c80c88273002409c80731bba04e40a7800900e201847048bfb1b3504e67048e110272053e0158d288273353421385ed001201544438061010e1e5c852911b006a1edc09c41139c2210c470240dda1ce1d1a042c46f0f05018601a80dd0d1e01849058113019e00240398e091a9a02142488139891238643408e0c8227384410a8dbc80c3018468440858d1e356c7048e111d1e08542f68dbd081e033c41288871a521e7401580848217384410b8e00819f012406740df80a2010206ec69700690036006815680fb01f473440cf8bba09640ef40618302061c06780dd031a065c29f85450332037c09c8441087e143c08581c700de009c0898061029e07aa030c5450a6e13b40c68d691b46137c6cd835b06d20182089c5450a6e13b40c6835b06d235fc72084df1c120186030811305ca0b044aa41eb8a8a14dc2768199032e01bc0e38027032a14044bd88c1124a07ac1798fef12e2034c6ab41eb9aea137c702411380c23fbc00f410b8a7e1514287818d06c60da418f811302160bd410281ed0a0202440f541ed8a9214fc29b85451c1201848d041eb832e06644ac895b004d) (ReplayFast.packedGroup 6 0x177c76c40238046007407752358dee4612358c6b109a60ae2854c39721510bfe153832d05fd48ce84d889f0fd548c63648feca45f0cb4633449788a2128c24b522d807e030a90dd21b10011ebe3d78346912b10942fd889486130c24275522b82ca0d8a914c6a90e213d561d78f54a44f004c07750f3875a43ca912c6a91fea1c42911c39309d11be626784cd0571029e14080a686070e7437783030b59123e37c848ea44307cc143521f84ba0124349521d830e113290dd09b23d9486684d889f1d020d9c3f552178dfe05b42894e118976384278cc2111e314856021818e8fd70e8c3f5497b873625ea075c05101d5484e2e986da98ab086c3fd4c25a42630941998c54a4270cbc1988c268d9b1b342dc521184c209740248f7c99e3012402382e499c733c43778ce2993f0de411d46778cee327a905d13300d6111a903c2e9009a0b9a062c01b00260312902c57b07460682901c3890daa15843a65201830e470a8f8c03f0b2d47b61d19216a3a30fec0a490eca39f157c240854109e5471e022847ca38745a402182e4a383122c3ab51b387220ee28d8c6e51c3946be32e80cd051546b62db85af0e2946ae26591a587de43b28cdc1d905d546563038714a15342a43ab41c98392071c1445183845603b28c0c57f0b1945ee146828900e644ca8bbc2151d6d45a6172912303bd459e39e91aca2bb132c2af83ef09d505ce758828a82df05cc0b78026a26f054403a82869d2f0e6c6944d79873a15ec2fa82fb0341342639d8d7882a30a3414386051059029e053815081f33a5c68480f901fa3bd2864c6a921921b62896c379077d3e161d68f848c2b448c30a82e49d0315ec1d1909b113e3a02891c2e50bc20ba24f5c2ad13d5448617385dd1b99446e057863b0479365e6cb8372a23301e408151078ac619343a650f583ca0c82873c397077d22661d090e68473087411c475987021d6444c823ea1e716040bb81aca1cf1ecc5f54eb18c0e1c42757c213200d34b669683729d433abc75082131d6118fe336863ea1c314bc27650d98a8614d4276496588c6259274ec5fd1d3942fe25180d5020142168428fc722ce3afa842d085041e08547d847958aee1e52432c86f10c94256035806f050d05a60b491c0a10f0d9c169825ca10b3a8c1048eaca0a7101c125804b04b53e2e1c381d31fdd056e289806f02b5375626886f30d823752742c3a30af63a14875427184e21dec5864f2988323b3a76ec3a31f153a6e156831e9a9701b46a54d099d363b7407f8f288217042c68450499a16380c10b8e129d2f3a6c74b80fb1d793a7e7018ddf0416342a74ec5ff0b193a6674c8e9d04263a7a81ec5ff0e21407e2ba83a30b5a054c7424ff985a20dca7f8c181064509c61388ac89fdf00fc12d4f8b844a0a1c86580cd0cba3e2c90b4fd18c020a227e4c06f0b293eee037882c9f6f104c3094271876e09c27c5d09921d524a632589289f0f0ec433a86791b353e1637f817706451bb637486ed214e46ca7c0d1cf221a01d42894eef855a2ff4753873b1ddd3dd61bd87449eab1c2c2c6427184e23c063b78b0c9ddf0ab475383ab0e7a256a31fc63f0f953bae3688ee9828e0baa4acc38712b20b92770c62308953b7e328825e9d1f01c4035818e9d1b0eac0ca816508e20dcc13f83629d1715d484f4dc58ca61d3233cc3b30cf20a246d1c60719ed09c61388b0e9b270794066826a8f6715dc84a42719b4609c23a9c179031d04ee1ca8d28826f05ac28940058f6604ec002813684e309c41bd8d93072e1d4c1568dc5077d3a1684c81a09b8b0eac400909b113e3714520857b1d0317d482981a09b8b200444f8dc49cef1034736c5310a821202720c3b101951d4e6c9839704e20dec07b83bf1006224c3a981bb072e0dec1df8801113e2adc2d68b050762032c0668af30aee1d543728b0d1c3a2b6452d84a71c8139a60a382af1c91397e0c083630375396e0e58dbc9c5b0e5c71647eba1d61fac90b4e57819a0a326e2c3ab02ca2bcc191857721091fc6297919a8ea737145864271951a1fc413887529aaf1cf4114837297fb0e1c0ea86cf05cd1d4e1c9837b077e200484d889f16221d4c6ab8bfc8ea70ab41d6816506461b943a9866315e535c62bd8d709c9b19743514e41866202041dc8791020538b6448889d1017139c4054e1d8c461cba3f8c7f121e92ff690b8a408fe31fc45464b2b82c63f423f8ce57151a2ff413887f91002227c5888ab70b5a2c140b38a5b0fe22516372851290eb01ac04b42719656197443a90f5055a11c40b281e506c60334546839304e225143fc4875a1ea21d45954df783aa1b3c1754b2b9c8238b4156888d1c3a37dc1bd83bf151a200484d8b2a9c3b0ab4238816503ca0d8c0668a8d1c3a29d2716ce4101ee43d41c382ad1c59390607b81bb1c82393272bc0d515e5393655b8a8d19ee2ff41bd83bf10021b943f88a5a9c9305748b54e45877238a684e81a08fe31fc43f281e7066238a2595ca4116562c12720caf301aa2a3271cc39f034538d60cb82af216537860748de09c63074c0a182ea965703441cf8b2a9c5b0ebc39c819508e205941b98363044e01cc0774e29a2960d441354df3897625ca43ac3b50b0621d43458df29c4b074c89d426384c61a5c12d4e1d87261fe410e91d11001386636c82e89c2b438431e459fa136)) (q (ReplayFast.packedGroup 6 0x1bc02a92f90d3e37c46d6807f04ce4bc42fd82f503e21f5c17781870e4a361a03fc68d1b5a37c46af83650a7a06b41b585431cf6063418f850f00fd4be697b836500d614f403681ad00de0dbc1b58543050e4be470985ff0bfa0ca428b8e1b1a9e377c03f8d9ca5f34bdc010873d0e76071496b85b90bae105c72552f78086104c04b81230826010c04b836f06ba4bcc34287d30f054bd6219841d1cb94bce9798429082e3962979ce43083a391a978c18d1c654bbe2a3853501be4b2c23f44c989921a8413052c39c9e1a64703516f80623f6a6a1c55325850c7639d87390c0e0c7438c48958e761ce4303870e910718cc1f344198832350a30bc32710d2185a129c2531abe361c016889504ce220a7ffc73b0e721c3c38884f705e245ba014c4f7084a3ffc12980290056357c69b824d021245528b7d16f22514bb6024824d229304248a452eb8b8216f434b8e4ea5d3118c1f5460f8b7a183a973c6ef1c7e37f417a8db4a5cb4b9468884251c854b9620b842f1a254b8e2118e2aa5c310b42198e46a5bf108c2168e42a5bb06046d652db9c5601a46f152d99bda01a472c52d78e7a1cec0e283d90bc616e296ac5c10b7e394a937c06f24dd1bc627f85f70de14b4e2f78612a5a31c748a94be5986607345f252cf872a15bc80b52cd81a612a492d487d8d7a21f441a4883a4d2220a3e8c7d1225524c6161892f89c22de2495c92f12620cb449552cb849a1a12964c5010a4544a62fd9128a3ab0e5c2b991d521cd47f62b691fd237514ce2a0853309d54b1e2be91568117030404552c5873a11d62b68474a143157c275455b8ab6428261ec38706ce30f290dd21b068d4b0e2b6837b072e162c425884d10aa227c449879323761d141de86e50d6a0cac39752c1855a0ce43fb52bf839a000a952d2a50ede265a8ebc39723ad3c4630e84428c87190c3e54e999d323c4240bc02f102d06761cd819ca3e304648f8514d8e364532724c13f1c91221611688849b3f154c6cf47b387421eca07ac03901e90db61b680350c620d6c13047e7841e1f9a236c1c908d94af6572851915c52fde1ce8bf6a57717e44284bff872e0e4c1c88bfea573155417252b787021d12702c1470da2381477552b58ada15bc59152b39c5a214266dc85114d1328e66d8cab0a32328a66dc51b0a3a336a775c3431dd53c4e09e8f12a5633af41039004a55f15b42b7856916b949b62ef8406936315b42b789b09c73034471c40c18036004c0604b3fa4da162a23bc477167d416687c850c9d8708bc3174ec19d821064761441ba0b2106c82e52ad8a8214cc27751fda3fa22a223ac4750b154aae2b691baa5530d7c1aa82e6a10b15b41cb90169c4b0e1c12e8e2504c1340e8428d031c26342c1078ddea54f0e5c41c52a58aa62662951c367055a366a950c4ad253f12bc568508d8186074c8468cf09db7133c76d49eb832a27aa94ec64f2405421e1c381d31c62421c17250e786f6439a94dc40d08f93c4e2698f12a53305b474d5297895e12b464952958bbe0baa949cebd04164012948c5d30bae0b9a947c5d523cd4a3684e912ca5170de453b5289872e2802943c5510a9e2b8a843c387210d33ae675851919bd4a161c491dd0e994a0e2b18478a5031ca4176527f8ade43740cf527d8176009a76dc2af1db52db61cf8b6ca4f717747f24f13855e3c4a93cc395077d49de0228402a4eb154c2a88aeaa4e7154c2a88a0a85c71a1427682e309d535a61c38d689bbb154c2a78b009a9b011c6ee4b3f8bb6353259bcb3f166e2c82938c37906f629e2937c043012d49b63de81a09c030e54700526b808621d2681c2d71a053a86935926f24da082410a8ea0a4df49ac10b820d1d4149b6752820f1f6549ae935926d040a0844750526da022081c762526b9fa63ee41058ea8a4d3069c0c752678bbe1b62803c36706b20bb2234c38703aa174c12e846906ce06241764eada4ce400480382171d59499e9338ebf041a3ada933c20f041640d2932c18d05d5498e0b3850ea4c301c40398e9a969f154c2a88b4e9b7b430c6de8372a3fb1ffc2c54a19a3fa286292fc5b10b4a1b62500c37b14023dd292ec89310a1496e2b783952297162c3de81a298e731fc28e8c72966f0cc459b4b2787261fe48968b2687330e648a54cbb8aa615442a78cbaa4b30ba43548e19a24638624e2c37906f627123f5c89f2136089414a83ab0fd51b3600e801302951afe35f86cca4af0e5c1ca8b60984b065461281ac912f1a1444b92558dc611f2926c3332499494e1bd909ea45f178436d4c25825a0dca5c2cc25170a2df41968b90863348bc626412d863204b2913c015244d49460c690849e57005400980ec9173078400e85a905711ab645c86ad0a953c661998c809d333a6410b8f189e233c4479582151d313c7e78f8f1104123caa927c5df0dc149360e68fbe825b04b4925c6af0571125e2bb80d5092d49260c98a40a48f1584275524586f60cb43c690b1a162443a921c6d10fed0c0e0a983029ae30e846b852418b02461290cc3ab243141ae83d88970dc619f483591cea47f0ddc1df523d86f61d1a87ac4d10a951fa637986fb23791f0610e837d06a5125e33184968e930dfc3a4423b8fbe0d4c15f823a84d71efc3e083530fd20a9487a826a86030a9c1c891b3100a0c0291dd09d236548e62ef86dea46f) (ReplayFast.packedGroup 6 0x1ce42a181c509d64b540c58e530c26218443390a50a1605646d2818509c235f40be84491a224bdc88f830f05760b6472a84f71c4e1e6419a85a522c5061672985430a6a13ac02a835d06d62e5c224817d1afa061428a8e268317150c29a84eb00fe17b4005869b00aa0c140f583e7172e11240c584fd10ba218435590a502b206146b544fd8bda363c424880f214a05640c28db287cf137426f8d1f0316363a0f5c07f00160c142f6805503d6137426f8d1f1b1e05f43fa8db31d1221820f5c07f25aa150c29a84eb0bda002c34d805506ba1cdc1b58b9712762ee4224804303d605f417481e116f217741f386ab1b1d0f9e2f683d310ba1adc43188610d56429c87188831b1507ae39c8bbb0e6e2ee42f687310a7a150c2878bb509fe140427e84f91b6633d46a38bb71e6e218c2e690e307ce15642288789114646ec3bd8b8c80ff002c34d80550a7a14d42a18e4b03d613ac73e84dd172e112403f85cb02fa143c6d685011769172e7198e7d06ba0dac6c3851585d20b145bc41eb8d36392c00580551ffa43646c384df172e1454224400b8d36015439d8737001607ac7258d1700ba172c2f08ffd21b2361c37084df05b6063c3c58e331cfe082c87c8df08b971a6c0f58e4b0016345c018844900aa14d42a184eb1cfa13743c38ca1101e205440c90a522061e7488f92c91cfe36b487c8df1117a1c8c71944818bc21f5a0f5c5ed001601540f58d11041e379c703868d0d32394472783c910c2429488f81591caa43e46d241eb8b9617b434d800b08921cec39b848103d617847fe82db21b21b820f5c00b0bda1a8470f81eb1a1512068248d0d0d324b9424081eb1c79120602a85470a6a17847fe881b21b235ec240863d1a5d172e2f6869b0016112402a85470a6a0cac10b820d2092344468387810d32172c2f08ffd1036436467f848119f618f626f84631919172e688832b089214d42a184eb1a3e13745fc8ca11a0203ce87c872e80171a6c02a8043001617847fe8f2703be145407985c10b9635ec1068d731aee1a64179824d1b16363469283c9006e2592079c0550d36010c0058ffd0bc23c9c28a85ed03be389c961820d0c62379c703811b05e639441e48861214a05643db8da51aaa09e407945cb80aa1a6c0058ffd0a2a17b460845159c96361c26f81811b5a14045fc85911fd5001e27f80070f15002e34d80550016392c73e92dd0b9614047f581871b0d01fe2e580550316361c3d28815220606146d685011e19002e02a85ed25aa002c729807f02b236cc0c2800b00aa17b496a8e5300fe05646d98e3d041a37ec70f90f90d320bcc743863d1d2101fe02a881d1046438c43487a51b1e062c71e820d1bf6387c34c82f31d0e0f24748400b8a8614d4275853d001601fc28a814d0a02143c378872318911bc602a85ed02b2208c43485430a7a0534287873b06ca1ce41b5831f0e32180c378820d1c76380c1e486991c6d1bc66f384dd17f1145600592d50a2a0604291cd99041a368228ac5ed00aa148c0c2818b1fbe35aa03fc00b25aa0154378807f09ba39546d2818525e101fe00586f10d3601fc42385150a4706146d2451589fe015429188351066438c85285150002467a423c1851b6901fe29e85430a1a14d4275872f00fe336410684ff1bf9148e02a85228de34b542f68055231e0562005d2d50bda01546d8800b02b22084423886d09ba138472a8d7d0d4e1bc417882f91f76389c2d2866a90db01545fc400ba5aa36c402a886d030a36d46d284dd09fe002c3c54c498e6e33a466c86bb09ba138462482d91af921b629e85430a6a13ac96a8db10a1a1a6c02a872f1a821a641798d23222e208c43483c910d901fe29e85430a1a38fc03f8e269a8344bc7114d238d361cbc29e85430a1a14d4275869905e6445c31e886d9d2601fc728463da5aa010c02a835d06d60f243db862710c621b46a0817d05d207840ed85a5046609340ff863d1a46118c6aa4d4186ca0dac1918d4104f235126d8c5ed00aa181c87c92f902b2367417981ff1b621edc6a052f98bda01548c74799a14a42b439e873b0e7224d45d085b90c0e180c6f38e512062198c3cc43118e761ce430383110e214bde5cf8b970d762dda825c3210416412a978cde71c4e1e160348784a1a3358c72780630b8243423c0c7811a3519ae026866aa5cb38dc10b8d1aa25f150c29a84eb0a7a1b942868e0700fe387a88bc5430a6a13ac29e850d1d0e393c03f81149053082c89747d78e761cdc7fe90d90db11e0634c8d0a82370dbc1ae811a80ff137427f8cd880ab104c02a807f0f064b9234fc5470a6a11ec06784788d231f5c68984351cb101fe3c086911b12093434f882900fd1f5e212841d1a291a7e3c08691019e151c29a869b08f11a462a385350d3e1a1423d869109011a7e1b7854706ba14d4328847f0d3e09823c0c78100aa345c2128e5c8f0301540f8c4390846344a092d1171a2a109c72c40558086015434980eb03e24b7c72e411b8236049413041f180aa03ac0218693082e4b7c7254055882601540f892f30e4b4bbc3c141f180aa01fe705841d1c1d015602a807f1cba1a7c705407fa5ee01b46d4806f1bd601ac6ac808f0a7a0d941b5807f035a0cac10682f5063e26d458d80d317050156211805480ff104c29a854325be4b8c2068f270f01015697b806b00da))) (q (q (ReplayFast.packedGroup 6 0x2742dc85ff0c0239d496c824f1a6a362413dc24d1c1d093e2e381eb101e42948cf409d804a002c73786831ce2189c02085c70bae015400c8f090466027440d818b9a6a118c70a81ea813b0f94012c0250d0600943458e13004a1a2c04e804100aa17b42e0818b1a9e07fe8c7806283171f646958ddf009200ec005820f1a1601ac08280d6813b009404e8040829f09ec302867a813b01543458e130bda093a012c00b0d3e053c0128e83020e386a012c14f008201542e3845d004a347401883eb21c6218c04e869d1c35027673d85ed1e9d0096020845d0c62053c005869f00aa151c29e85350a860094351809d1aca12240c5409d813a39ea012c0550e7a0dbc39d835d038a175c7f381330912359c0ff8261052e043c012861b24d507fe021810522750276305800b0139061608c80c6829f002c34f8041029e061402080cf00161a7c08381ff08be34aa0ffc48700161a7c02a818a830b002c34f8041029e17cc02a86a3030a169440d81ff1cf234ec127c5c1241d07fe243804100161a7c02a81fe830b121c020800b0d3e01540c281ff88ba062e2218c8a830b121c020800b0d3e015473c81851a76117c62d8c8b101e111c85280632062358c0ff8df4830b121c2f9800b0d3e0154024824d229243420a7c4870bae015439e873b038a04cc22e845f0d1e0f8a020c0411c96053c3478e4e829f002c723814f1ca2121c0c2414f8c62010472585d70e7a0dbc39d835d038a17f42dc801903be301c0208e4b0bae053a0c2c0411c96175c0058e470d3e015439e873b038a0614099cc8b12d6172a020c00b1c8e1a7c02a85ed00823554031882310d2381c0838f4f1c9d03ee23080fb0965041e39e87370bba093c32d40419c0e01042f6860b0016015404e8d1100ba45fc411886925d6183204ec04300d6043c06b40418016391c01d8487091239446aa87d91bce08341078e27031a344201dc00b0d3e015401d8e47026635f47fe809d1c9617b496a80411a62184443090a500c6041c6aa406380c612248bf4041807604cc6be804d0016391c34f8e070082393c230868b066a3942099c00b00761a7c39e87370266393c2ee865b049e381a099c133001600ec723869f00aa1cf439d87370e720714318809d1c9617b42de861110c20f9c49a8b9f172618ec2308b671a620934351840f0f32449472a818b1bcd103e02a85350e6e150c2f081d509e64bdc72943e7813a0f9a0c5d0a5215a0f4c0df912b22521bac37790a7179e18cc5d5409d8076002c02a81c50bae0274723873d0e7624d42dc85fd1ca2121c5ca418588c234c40a7c81b1c0d0276723873d0e76186c2dc86831ca2121c49c403b80161a7c02a873d0e7607140a7803b0bae027422e818b1725027601d85d7013a04cc0058055038a061486c873b0e6e1b64370871d057639d426f8006830b04cc39e873b0a6a150c2798e73081e138c49e85ca8077053c04e803b0266002c34f80550a6a150c0c285e109e612042f684fd1ce6138c8c344fd9fb6433c28a44819cd639f422e84e317490f960058e0e830b027402a8185029e171c04e803b00161a7c02a8e6b08ba2e4c1f584471026010c43781df0466473473d868b1c25053e04e800b00aa053c737868f1cd606162f687ba829f0274099800b00aa1cf439d81c521b2053c2f0848109be2e5c49e8184829f027409990d9001601540a7860b0886137c5cb414f813a04cc86c800b0d3e01540a784fd09c62e5c49e844307ca1cf439d81c5019e177469b85cb8c3616e20a7c45f14a5045639c8e790f8a045204ec5350a86053c7fe84eb013914562f6917489fb3a1c0678d3e831724dc0c5440f89ba2e5a04ec09d029e002c7fe8e7300aa13745cb8bb7061b188c22141eb806e4ba204ec14f03d6117422f830d01390f962eb83e387c634ea186c04d0bae0c3406783e39036385a186cd3b008234aa04ec45f08ba01541f38b9707c60f940c3840f1a6e33ec02e881110d20274186440f819e39e44478d1a87cf002c2214335890e2e8a0f5c00b0d3e24dc02a8b930e7a1cec0e284430bae062e2dc861d1751053e005869f00aa360c0c58b9321b2053c5d2844509ba3c9c6c7418b88ba117c6c580cf1a49053e6bd800b00aa0d7439b836b038a43640a785e10bae448c6c7844325ed053e39e873b0a7a150c0a7850d1b2213fc4a08b99177e061678885b8829f0614280814f1ad617ec87c8d72830b436439e873b0a7a150c0c2850f21f235cc0c591291b0e208c434879a83171cf439d85ff0b723ffc49e871d09ba363a0c2c941173216e42ff8442829f1cec39c84f70a0235ac87c8d7300d2053c207917110460bc443487190f3617fc6c3414f9b061cf439d8739090e363430185b90e1e24d403fc6231ae9002e02a873b0e6e002c03f85ed030a17847fe848121b21b8415d82db029e17043fa86ab10c2219c6bd90a50a16062c38d8d90831717b41e9873d0e7614f439c85430dca13fc3c2850d12822f0c49f840b1ae644946c6865f0dda0cd20a7c1850bc21cec39b8ffd21b21b8416d807f0bda002c02a873d0a7a150c0e28d7d1c4e062c2878da500ce14040ac814f128220846f385b905de181c8e482f91ca9062e0c285e11ffa071402a869b001635f40c084491a2201748fc8797214a1e6488f8e54830b01fc2f6800b0d36015439d85350e6e) (ReplayFast.packedGroup 6 0x3ac01882db25ae179c342805100aa10f4687811b012e1034715806d09ae2fe46d0402d801603ac01882db1c5600c47fe800b01d60b6c6bd8d0d005a178c1ec80550e7a1cec02e80c51c7e447c3c588251046135c3ce88690496120c044846f1bc64b9489283c91c7503160188ffd001603ac16d8d7b25ae01543038de30906083c30b4031801600c42f1866b0a6a150c277806a8063002c018806b881a12ec125404182b23682018c00b01d60d741b587f68057092c9778e0e804b00ac020800b25ae00c40628607004a033c06f80d6804b01ac00580eb0e7203ec06280250e26150c29a8472804b00c400592d7018a181c37e818b004903ee00592d7018a1bec035802500aa2e745d883ef1752128c8ef40c5818a01ac00580eb0056182c0188857004a015429e85430a1a32a466683ef197e128c04a8a1e81af377c1068e02819f37d41068e36806301ac012800b0bc614d42a18f270061031601280c50a0213fc0c08db4818b399c28181811b5101ae015800b0bc6127412592ef00d61cf41ec873b224a1a14206860b1be5028670584ff1c4501ae24e800b04964bbc206802b0c161a146f9800b0bc64b5c301849d04964bbc015805500d6033c6bb866b014101ae005802525ae180c24e824b25de00ac07582bb00aa031403540cf8016009424e824b25de00ac02a84e11c3e031679380a19c16380c6ef81071c4501ae70f85bf1c16377c71180690d4e467c89a86bc80570094020800b005610fc73c80df1c2500ae020849d00164b5c075868500aa1e0c20687250056382c0a384d705760d7429e836b0a860ba470985ff0a1a194408a80071b1500ae005840d0f0600942f185431e4e035a012c00b004a010473080df1c150096020849d00164b5c01287252596037c68d8d3b005638dc0358e831f5e4b941058e790c0237d2035c5fd089500ae005849d25de03141254025893a002c96b85e307b21cf439d80250c024494225800b0d0a12744b98782804b010400592d7004a342c70b8e13019e17f469587cd1c350096685860b00160104075805500ba009430b80a1010e00ac03540a1808203fc035ce17019e34aa020c11901f6342c08c8e0b00161a14318836f06ba0464130806b008212246a7404180164b5c02086030c0a04640c0853d0a86145c1b2836b0652377c7118d9d09fe0bf463140418c620464020827a80d7002c075805107b20dac2a181c500d6041405091330a122cac6a681308083002c342863106de0d7408c826101f64b5c02880550a7a0d9439c836b0bfa17fc3008d0b087e1a0420680bd012e49ac0369185035a0ca40998041049b12242438d668267325c64e8c59203e2d0a08cc0fb093a002c96b85e300aa1cf439d81c50e4a4b2c9778119087e17f46898cfb1a3a118424381328233002c3428297093a4bbc125872525ae0d941b580c5089604643038ff11a89046624e800b0e4a112c977824b018a03ac1ae836b0232490c0c5c53d06ca1ce41b5854303020c7c0a7c50f0e25046600592d70d161822083c20d23a503ee318849d00164b5c03c80fb0e4a186c22540fb80164b5c02a80fb0bfa186c30c8c991c36121c70540fb801601e424e92d701d6015422586a30c0a009452840d78cd647ca062c00b0bc6014429a85430fa900c633584ee804b01e41b7837106ca340c824400b804a127434f800b00620b6473040318016390c0188e5d004a12740628079088e1a7c02a873d0e7211748b78b9321c6083c4318e0b1bd6053c1e48e62806303140058e43006201e4012849d0d3e015439e873b038a175c3478e610b8e11741f5881310de035c11991cd1cc617f42dc844512c1035e0058e43004a1a3c730845d018a00c402a85c707d6203c85685d707a21cf439d81c5205a3c2400c85b90bfe18040c58e671bd6399441482db1c5503160058e0b018a002c6898fe70466390c2eb8025093a1a7c02a81071036398469985c708ba07ac409886f239a1a1c73140c5804a12740058d131cba010c1f280c51a6603ec09080d681f7002c19a8e6100d603ec6ac40c587ca010c012849d0d3e046412680c501ad03ee012800b1c86015462d8813106203ec3458e6287cb002c70543e38916356219ac00b004a127434f82d9820e382a07dc48b01f509ee24e86a2849f0f2443291cc80830104731418b8bce17f42ff86011cc6399c6f586270d4e06fc85341859c560d941b585ff0c02399c8258dea813b1a347054025804a002c3508e0a8083010c32e805506de14f41b2926f10ea025c6f58d59052201b41348c05139606b40698b288077061c6c040259cb2002e005869f00760104012809d1cd6093c739827b03160cd469a86e3030a0b646c18419101e4294707805525da35743db868b1ce1061671782171a2a0614707433580161a7c0208025013a39ac13d8e6f0bda01542e0896703d509ee0838e0e831708cc020800b004a027473585c100aa39bc19a8e710c4e062c012800b04f50cd6012800b066a09ec69a4335804a002c04e8e6b00761cf41b7835d0e7202b4130814f1bda083c1068d15031a38ba127c5c100aa1cf439c85e11c1e041c40d8e6f1a6a118c0f5881310de0cd411991cd1ce2053c6f6820f041a093a19ac5e103be1e3c0218e2f042e3452127cd151e4e38ba04ec68f0bae0094020800b00aa1cf439d81c51cde)) (q (ReplayFast.packedGroup 6 0x24241ee88fb0a32240a1eec3dd00d913ce1d6816506721ed2271c8011291117684d889f211e037c8dd41ef874e0a4c86540858ada0f9a03fc3cf079a3f1c75f8211206900860dc89090042154c3bb8914804306d445884e308ba01fc24e81b9121215bc2c5884b213635c44698299074e426c8f680cd010a16cc010923305160d9c416833d1d0102260f78089040a3aba03fc07f049d128e11b904e89030e8433180d50f2910661b784a287a312446ae4353a562000a044d001041240d2042c3d10cba0d4c22e808508324a9c471808508ba0d4c32e8480810b0d4c042808912d612ac4b14089894212944b04085810a0d4c04488bb094222fa044c353095a0222240c1b10901139e2b6875088bb117448d44c983c209721a9c4c90d120d4a264c45d1236132432e89150aa620e41cb83a311c6138e0d888c68993127447b84a511d601fe03f890e897b0e5489644a3800a0972241c00506de0d74149825c80af0a4c02b4481883220e41d188c688df0cb41bb923b12f510ee2a9843a884f109c765445d8eca243a1f5c3b307d510ee1bd92ce886f0e4c1df44318942162a20dd09b12f510662a888ee881f0eb44b443ed8da225c21a9c56306a50c36186841b1d8909be10e80db04dd0fae33a828c87cb193c33743d983be0baa186cec1084e10c482a40cf86fe42ec3c640198032238c19a89090ece093c0da81b1019e154c48d830d1162231c2c583a31096426c69488f6861b0f6418640df829a251200cc0df11ae0dec00c88cb066646cc1de894911ba0e5c463848f123501ae1998346803320243ff806b066a00641ec88eb1212240c2a985690b160c3624e830c81bf01ac19a83d91212240c2a980df1006224c7ba86b50a3225c447d40df91960dec06f83db866246ca067c5670ada15bc2b480ce81bf2374873837b1236123c93c88c680d70f9406f83d100d6246a1e8c335121101ae1e8806b065a0cc4496406b8ada154c1c8837b00320f6c1ec83dd2366230440088090c62426c44f87ff2376162c372849d0a1a30ac289852f029a11e4847806b0382247a1e8c56d0aa60dec00c83dd06860f447ba86b507d646cc400909b113e46ec3728c2b0a261cbc0a6908f0c46247a1f5c33111950f9e256858a87a3485c06f8891113a1e4c1e883e50662250c1c8889f07ba15b427391bb0dca30ac46343e5a42e23721e8d1b3077a0e5c4ae408587b213140424335849e0cd4311890e86a70f6c1ec91da866f0a4c86b433587b2093c2c78442849f006447541338afa143a091d0471f8608dc7794057874e445200cc019083a0cd402b824f07b21a7481f410d90f21ea407040578032108c19a83d90d361a84820401980ae104c010801902460cd42098057049e008400c809707b21a3c838868320e641b408681171e5a3bdc23e848b02650cd602b84130b6616ac010801907b2105c2168429066a41f404b8625022e061c34787271df63db483f847d09e2137c231896c866b0cd421684170d36411219ac429085a105c34e86a120f9093e1ec824f20de10cc836424f8846107483b41238246025a02bc3d900ae093c34d82d9884a10e4217906e849f015c34d83d9049e09ee20b84231d99094e36483d907ba491a06fc57f01bd093e76481c3885a3b420e0c3d90c460254224411b8ade0e6c59f405780ae0f6408d418b88623ca2099c46112d5046e08c8ec9083a3b2a08cc429082e3b3a02bc42f00ad045619c9298820f07040e18352820b0a5c78b40fb81a647b206fc3dd2411033e1ee89252412249a044c4a912d5021e1cb83bc810b0254222406d8b02498a035c8b3095a248202bc3d9086a1094836405598b610ac4b3405180ae03f421b80868063170c308402d899643848ab402b8daa4b02012c71b0bb21d2c8a9400ba09a084c8194007807a0fb2002c00b004a001c00284d700550016003802500164b5c02a80051cd617fc300802c800b001c012800b25ae01540028e710c0a180c016ce5925b21e2c73a4005804a001c7078025000e00b47fe8d83001603ac15d805501be39bc1e4800510c500b6012800700aa002c96b80eb06ba00b41b582e90c16179c72c8bf91b56383c0be844b0e4900b60128007001603ac2f185350a860b6c33584ef005500a63508e12800f1a540428051005200b42c7800b01d600c416d8ffd0d6a009496b85e70d0a08cc2f183d900aa1cf439d835d0a7a1cdc39c836b0a86001c1258e1908b612f4036806b25ca085c10685bd1a0e44941278d1c80d70aec52b8089019e2ef45e08ddd00d5033e28c80c584e226f2044cbc30a322f22036c6fb0a1901ae2b6858b2512213419b88930a161d044339190800f0aec26b86d114ba085c1068cff1a26341c00386071a410146014800b01d600c416d868500a2015429e83650a6a0dac2a1843d1a1e046c935926f012e1034239806d173a455c18f8523035a32a462f8153169100a600585e30d0a0dbc1ae8029087a343c2644029801603ac01882db25ae01540148d131cba10ec0c24029801601ac016800b01d600c416d8ffd25ae179c15d805509ae2fe4042843b1b0e345c6d680071cfe180c3038e7b1be2082c3e88e1300520bc412940858016178c342836f06ba0214264402d801603ac01882db25ae01540448d0d005a38cc2ff86010876061471f92db081a135c3c540898016) (ReplayFast.packedGroup 6 0x6040c28029000a00bc06b835d06ca1cdc39c836b063e053c3bc81ed17022e7c5d0812517362e2c372815525560dec17388ab16ee07ee3c9832d236507b6014802f030a053c3bc836506d60c7c00280d706ba061c1728e031bbe35dc6ce8b850a3617bc8fa414f86ca0dac18f80d70a7a1ce42a18717029e163c2888125179a2e1c5df86ef086639d20c2c029005e0edc3bd81810362035c29e83650e720dac2a1831f029e14440fd8bcd1642407c5c3414f8a7a1ce42a1814e82ab14f439c85430e36053a092c73917420d941b5831f170214f42a1851125ce2e6208bc73b0a6a1cdc2a186db0dba177c2764031842608246f1402f805e1a7401840a19cca0b0c7154031805e00c439b873b005205540f685350a8604940c2872102aa0d941b580a1038e0c843bd81c71c063a7c49540a180321cec39e87210e6e05540f6853d0a8616e42868601022e028474f8b7a824b00a42a187370e7605540f68535024a06162ea84eb0d36387c70781171c0e342c26e84351859049600c873d0e7604920aac019000a1cf439d835d06d60b9c9488727024b04942dc85ff0d361a442d981851a2504962da8624822f00147018dbf0586387a018c02f0052001439d835d06ca1cdc1b58181030e0b94092803f022e165c18f803102aa06fc0f6c727242505562a1853d0a2200141b5835d05ca380c1b2836b063e367471182f90a06308a092c00506d600a41ae82e506de151c29a854304b61a3c07a812502aa1a0427681ed0ba606fc5ea8bd707c2394c2708d7c837f00140df41ed8a8614d42768737000a0dac1ae82e50e761b8434d81ed037f06fc6e18dd9058a35ba0f6d2f317a906fe88982c3058e35ea0aac5350a8e0dbc1ae800504b603d453681258d3611fa07ac0051b7e34ac11b8e16813718047dd405b800a376c1608d9080631c8428a402f9c2600bc68b8031005238cc01780051b9e345c10886a10d1639ac1218b9480631a8421a8e6a805f00146e780291c660d741b586a11cd6061c0c082e51b0e0b046d6853d0a864bd472e850f0a0230ba014c0310a4600a4017405980ba10947ac4031805e016402d8ddf0062063468540318136014401882151c4610e42f58861214a447c705409b8e460c4202dc051037a00c439c85ef04120634685805b0e521c8c70f8e230d4e10e44998ba10c26218c43091b5215a1a240f686611c35016e1e6858f0e2d0166350802e80a300143508dbe80630014018402f800a07fc01780318b8616f41e88dbe805f026c0aa852301ea04940ff831500b200c402d82f1000a00bc969886110d2429419380511082376a028c05b000a1ce4391871309ee44a44208dca805f07fc0aa852301ea049404d8315006200bc43192d2805f088c02881ff02aa148c07a8125013600c42f781bf0f9200bc8da422382aa04940ff809b062a24ca028c155024a07fc04d831500b21ce43748ba0805f055429180f5024a07fc04d831500621ce45d085ef000a1cc4309886110d242b419381ed0cc2088c7388dd719f200bc0e883c700a20df43f34031862a37e4018805d1bd50c56002820f042a36ea02cc09b03fe0494291815501ea001402c8dd71bf217bc02d831480b3026c0ff8125000a17a41e5805887a31a5c6e9405983fe026c0928155006201640c18d98806300146dd802f0bd245b401843cb80b647fc8568861079636fc34b89231ba50f2e2f48315a3fe42b44308030813706340ff852302aa03d40028d151a0e347468285c30412026c68941ff8a4607fc2918155000a373c6f8820714a20496291812482ff1f0440140f58d16384c70784330d1603d470980051b7e377c1048b9c81eb384c0028dbf0b86377c10485ef0e521c8c3098e1f1c46218c43087c9215a03d48bc8d7702fe3672126c0050b8616fc6ec41ff831a345a0aac52303fe1a2c70986050ace383c219853d0a86353c18a8e0b1b3a143c0aa42439cf6121c72e41ff8a4604941958421079607fc7358e7b1cba0f8c2438d170b5613542e68d5e83ff148c21083cb024a0cac00281ff000639647388243042a34548f8840507a216aa121c73917422e54331849116de09e46ae41ff8a4610841e58125065600141f185c70bda090c26a824d172a179c6828cfd0b8607fa2f3c005042a35242e6c0fd023a27f22e5c0051bae085468e4243800a16ac2438dd71a3a34f407f82428b8f00142a3853d0a6a1ce42a18d132342398c10a8ba1172a198c2458b6f04f235621f1d1f10b56101412683e31cc51016037885f021e09e420245ab800a0dbc2a3835d0a6a1cdc39c8c9d193631b434b826317ce0e5c23f8be10776322c92e8802884304940028e131c1e36fc70d8e0b090e2e5410a8d0b12de16aa092c18d024a39ac68b84211cb9159e39e87390c0a0a1433d45238a46159c2d9c6830d361a742d5c5430a7a14340508e0f1c3610742438c968acf1a7470545238e5a14f42a18515227a1cec39c85ff0e1d145639d873920790f0625483c08a1700641d58225055a3a9c71a819906da33c4013926124410ea61d491808a130d9c1ac82e4847b073411e4335803202d493e424f8032177402740098032047c00440198032243a0e0c7b32132408a010c3391ea1006619a80190042093c0e081ba89fb0cfc90c43dd86ee46a2129c397225900661ee890f0032094c48a43dd8366))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c1e043a984e2280a1b5c3a90ea50b462018118849f3c5c33f81ee82b30e0c11283a71a12011c0618e8f049d030e7cc807303dd011e112804107060e9c023887b06da0dca023c041074e38d41128047030a1a0c1d382250082011c71a81850d120894061909707060e9c02082d106e6047c29b81590a9211e484a81d5008e112c0a391e682b30e9c11280c3212e0e0c02082d106e606640da908c82330b6408c814184f63b2207ac271144101fe03f80f5042645da07acea3042e3efa061c3a7008208940238e35018501061c1836b0e6e1cec00282e7008210642ec80f50ef61b6207ac38306d6001417283a706de010412d8cf102821242020c1b507060dac00282e505ce1cf41b785470e7614d41d380f5005e031c1468287008205642ef868908f103d63bd80f483930a340e481fe81eb0e0c1b5800505ca0b9c39d8737030e051c36c92910bb2412407a8a48892300141b7841904b6030e33f81848037006c00980c288db0ab419c82e888431ccc2ab8788883f0e542cf8e38882b15c42538409093110161af836724651006116864287c715441ca863b04ad0f8684e902287a3174c87243cb81f61ef41e0417189a605c428843c98e0e1c0401e43c78ade38e212bc37b1b81093e11282872182093c12d410d821a199a124c24904ae0dca1b2c5ff0d5e00f217cc2f905ea402a17bcf9d05ee3e32197c0930122009a193c41f096244748bf43218b5e0cec15685b10b4a053a18ec68524f611f218ac47d0cfa000a188c37b24f10c3e1b5873706ba001417286e0860f15f40464019803235a2182c0192509093600c8e5a848b00646de424380321afa0b7c01902dd08de00c8b2a844700643f44201803219da0ffc0191bc107c600c8db883db006412241eb803237a20e8c0191ddd073e00c8bfa837f00648df4185803211b20bac0190b39047e00c811e809f0064027415980320c1a0aac0192379053e00c895a824b006420a40d78032252a059c01902e9028600c90f0813b00648fd40638032477202dc0190165015600c913080830064892403d803216e2013c019004d00ee14d828a8063107c25b8062805f011c7fd4029808a1002003c0190076001c04e8031038e00bc30580290e7a1cec29e854300aa016c126872f0c0e43e42dc850f0142176c2f68041007a368471d8e3702b2462c1e440418bda182c00287d90d161a24306904910c2007c85282130081016e00c873d0e7614f42a185df0e364494286805b0143001471582131b95016e002803d1b8638fc71d821509fe380c6868c97080a12446a9403d800a084c10b8dd7007a36fc6828c97080a12446a44055800e00a4002873b06ba1cdc1b580550bbe155417286da80ab027439c8cb1007600c40178029000a1cec1ae853d06ca0dac2a182e7049a30cc0df8c99171e1434654805b0646015202dc7391962182c00285470a7a14d42a1807502fa412489f85cb0bd2198c32f860d1816218414b827910e22f9474c888b2341015662f86ef065e38fa028c5950646443201dc019000e027401881c7005e00a4002873d0a8e1cec29e85350a8600ec8d085ed007a014402a86070b72216c2dd81bf22b621848528159061e36540be8d0480ab150c2a380050a7a14d48d0803d0a1a2e62028c0310076150c2a380050a7a14d48d0803d005200bc003809d0c160d741b580510dca14346548c2f25721cba028c031007600140148007013a071c39e835d06d6376c303885b05ce2dda01ec00509ee13fc2808ddb063a365201dc029000e0274002835d06d600ec2aa82e516ee00640148031013a1cec39e81c7000e00ec2ef85b90aaa150c29e86070a1a00f402884ff1731014671582c11b0100f602d8e3e807700a401785c3013a00ec05081bf0bda456c4308869214a0c9c0ac803d02f6368201ec2c3102e36cc0be8d1e807700141b5835d00520b9c04e8b76800f0274018802f005201442e180071c4e390c10985ed22b6218c43088690f9242941938ff302b2205c6be8da502fa3442003c5c3000e38ac2f6803b042a343430685ed10c6218487190a5109205646bd817d1b4100ee2f685c3060a456c3558d0d10c235ec0be90a50081001e2e1873b0a7a1ce42a182131e7a00ec02a83051cca035c01e85c30e761cdc87187c9000e074426b82bb0dc217647308fdb1c161a8472c40558b861cec29e87370a86344c68f85cf22b60aec43190e30f92001c3cf820109ae1b8436e85d90e36346c2868d210c7613fc655403b8426015401d40d790c617ac733871b171d00ee781803a80ab084c7818f3d0b86173c8ad82bb10c6438c00384d7030e01548f88d7680ab1cec39b8d8f1a4a1b840f585d91b15014600285470a7a14d42a18dc31b8e46842f680510006035c68280551b7d035e10b830480ab170400291f100aa349a04ec02f25be00a4017803125c6001421c84230866372c6898e590426343c730809d1cc617a430788630f92073c69991f11c1500c601780d703e200c208bc6b5251100c601780290062294206bc0d70d4200a40178031000a0d7429e836506d6049497083cf0242011443a8181030e06b417281bb0ef2045c0df8b7e824b00a401780d7006204943bc8b9c824b00c4002835d06d60f3c0c081870e2e0494172871b037e2dda018c005029e00c46e1414f800a084c1068dba81af) (ReplayFast.packedGroup 6 0x3872346c3d707aa1cd42b9883e8d0f43ac24591ec8d03114c01e44ed8142009c1fd84ec8cef012c857466f8a0617d2335d0bb10a119861568f848c2706cc309465f855a0ce444646138c262312321c6b50e8e18f63188dae8c271dd4309462986f62522309c9130c260dec0db8629115e427c06988f48c5315e447a461d8a064752188c7930621185e22a80a08c2706e447046118b02455a307c383224d182e362803c835b07fc0d646099416128450a4537844a0d5c159825d04aa012401345298a6e28c2240c5d10a5212022f5c225052e48422f3c5590109177631184bb0899174e6258cdd0d7633ba2e8c3a10952173e33188388b9b194419b45cb8726405a2e3c5510109170e1bc90848b83140c27f8f9e832f1acc85b85310a8211fc1254117822e065a197c117065d0f2608b83c88643045c190450b822e142a19ac11706690c1608b830485fb045c3564243822e090a0b7c11702dd08de08b82368447045c11141ff822e07fa0e8c11703a1073e08b81ce837f045c0df4175822e05d20aac11702a9053e08b814e824b045c09240d7822e035a059c1170165028608b80a0813b045c04e4063822e018a02dc11700b500f608b803c804f045c013425b8c62393208bc25b022e0bf22dcc36b0a824692137c66304dd020e2708039010516d62a885b386ee42122d7c6f719ed16ae1d090a28b47129480b459f87c21fe2189c313068916761c088510c7643da2cad0030781044e06985790225164e2b7841e8ae3154c1e0404d8d0a0134278424d83a609322b3c86f10fd020e09580828a931bd415a83228a5b1564228852c84ab0a5c860424784aa091c8dc4537948a1e3451e4197832e016c1b6453584be128e075847c8017002c001442b89463bd2180c37706010dae2af836a861f1cec1874249800a092213dc42504f5062e215818a8273001409c44b1800a207a1b2c29f0961072e0e5836482e316040b840c38766030a015c389005510662e992d083d70d840f5435d86ba1062291c647175908ee1be823a829f0eac0a74301865a0c0228ac7391d1913d60a1908689d70d7c95144698ba211a217fc37705fd08fe1c0823e83a30cec0e8436f8686490a0f5c36f03d5137690c880089af154c52f44d5872a2db225bc38b0cb243ea258c0bd1dbd0bde153830285cb15ac80b41ef871607ba12dc76f12150806928808883cf154c12b41c78d721adc2d141c586620ef20d0c33f04b500c62448030822f045c48581a111b2244417288ad03ce071c0e288c90e420804090808883cf079c47c834309622352172c2e5120a1de448542e59222068446c890b022e079c47c855707220dec1df88090ffe13520f3c6e507220dec0e28eeb05ca2354482832d0776200444f92ab0eca245a08bc1a111b2242c08b8911038a3bac1728905096e0dec1c888d5065a0eec17b8553100620243ff81e7115a13561e088f283cf232415389110e66071c0e2829b119e079c14f88cd039a36dc3e042f7838a3bac46a832d1192071c0e282f70e5a494217bc1c7038a3efc17b82c702f63d8225bc2e5120a154c46a84a7865a11c61bd8b450e89045e2388917094e244447c8557022d12c61c8832d019d129e48888f91216068446c8391094e0cac1a180cf11a9129e48584a70ef22412253c90b11f2387428e88e688e31d9448541a1921624440e3833f04b623fc0e58471118615d41bd84a7029a0e542cf81a0894f071c0e5831f064a0ebc37291d5122d12662a98f7488cb47b48d790ea87cb15b43ab43698aa6280217ec36911bd0be6400912c85ef0f9417c82f71f2d0be617e82f920010f9681d82f91f39069633180db03490dae25d8d3886d31dec48542e5836e22b40dc82e511be0da41b543a9865a0d1a1b4c39506d248fa1b5c1b311850da6400909b1a5223ca172c1b70ee222d44ab81b90366254448e895301a615e492942878b263f8212dc16d09e908060e381c51d4223220f8c57f246907be14b83e4830b0b043958ff2823f15bc2bd857919a9044e7008346818b0d5418f40c38cea1632027c6d51e29011e0578a7a808306d4027836d00820e9c71a822507060da46788185008e0ba41728683023e42540e2850b229a042c89180f501861db43b38201018a1b1452c8519176d030e8a6865d0a7e15140ca80c281eb14fc2a2850c818729845158a4d1d0a407c0a6851714b1013e02083a71c6a08941c190c31a1203d4027909703aa01240928184809f0e9c1c1804701ea096417582251a121764027867f018606c4089404f851a013c14341598036054207ac041044a0e0c78b825b02b203d40e985dd074e207c0f786290bfa07c2127c1030f62162a07ac3a70706089412d81d3008242cc0ac824d1d4e0544071824f0372060404b90c31c6a07fc0668f170bba18c4684877b0ed61ddc0928df30d2a05540f784430c0e0f7c28980f506d60ea4202c4a9095a2b821d4c4050752269c25089a487530ea4513440593ce12844f243a9a03e287a1b5c2711356288c4f68ce310a503d607a9275255e162c425884d104e0dac5aa846516990dae84d840503460e6c635424f80820e9c1c190c3044a096c0e98e351d4e05640a881ff2166093407182d31e2e17746848047049e013c6c286070e5e0dac34a844b0eee1df43288403023213c41d48a19197632c45a48c992466)) (q (ReplayFast.packedGroup 6 0x1e4c1d489870dfe216487946138afe184a3c5cb5516ca120459746df95de147456946118c2219de2a98acc8c2328d41e58ac28bc3153c56240ab8b0a06ec05584c982ce18420a5c6fb0f7902ae128814b015631ca0a5c4c90296088e1c583b10f1607bc12a80490195052e2c280ab09921d841c5864f0cee131c7f686a11fea1bcc912870510521b7c066806d0046489c2f082230296451c0568e8f06561eba379c1670a2519de05584c90ec2059c1c5864f0cee43cc03692270a6215043a690af250620d233bc8351fda158c9128241250619dc23f44c9815631cc05581670b0a1bcc264877e8de702ac4248aa489930a5c11284c91f0d14d62c2877e89931c2c28940ab8156094625484af15a502ae3b78ddd0eca02ac2c284c704a22b3c2b6858b1096227c26492170ada059c3ea89450ea913260b386510b020a5c0368f21044602fc0d642518eca211c0b386510b021a8434d806d09a6088c05f81ad10c1088e73b825e81571dbc05581d790ba2afa055c1670b02132403684d109a61bcc14b81ad10b2088c39086a30a6a04940eb825101551bce0368765108e489c28e85410a62210c32887b70de611e2264c765108e032c1d8885f0992218628e87b79606350c3db44c98ca20d841aa869d0c3e14d4264485f8a3a210e581884321ce1eda423cddd108d217628e8ac490b716cc5814859834e144a08dc11b18ad215e2a88ae890930ddc5478393077e200c4498aff0a3a1e3456e4049809244ea41ad287252e20d4423cadf0b662a6241ac4af10690946128825e908b059c61588110e5e13449278478908715b46ee88090ffe162c042929e8a6b02fc29a484187ea112241acc730a3a31142d98cde90531a7c87987108cab195405b80268b970ddc2e5482582aa00f40ea895890471a8434d8eac903f1a2c67b479d8ade452a28bc79d16b102ce130825f044e07540e9803d0166134428b481d9852321c35d8c7e8c83190432583c9103719fc67b4819942607044e64467815a119a405c3971096202c42a48179436147450346618676198240ac9a90f1a267a409c6d9139d173e4f889f30faa272425085ce902314c478d480f8c5e00f23fbc4a124b5195e1b3895486530ab419446478cae191c01e46558caa009a0c8c70d0e0a0642349c69301d611223fac9c1136626dc4dd89b909ae198c25292a68fd31b2c7f647e7855a1c3400c47d7880e092c2ea85db1aa11c8e38d872305d1109e0028ff883173aac0c5842720d91f561d08bf68fa3098c1b392810a111f3602a910a8f9312bc2548c9c8f8b12a42568cb6835b0ec40d64645a48219147b1462b8c56148a3dec4cb04861a641fc90a08cab01548d146458caa191434c47bb82da0082188c311113905860b581608f6f332c35e8c188f6b1aec94442558c9e09523d8c37b21091ea625484ad18e91e9625484ad19691e7e265855f08e51e7635d8b328ea70a5c112857f076619d406187010e0e1d4a3cdc67504e505860b080268dc727241cf89f301b627244fc89f10dc627ca3ccc12503ea0a2a3cbc1f321891e3e708836b0b72030430b478b9fda07bc1c5864d04aa01240e48f7c85df1d2c3b78b0680230bbc00841fb90aa0ddc0fd47879cae068a3c2c4c70d451e06716923c8edb46e435791948e971d2c58443e7878e426c425856f0aa20f9a3a5c74b03721db23bec01b22651dc61fd84f08edb1d2c4c981b3158e0dec57890b5147d1d2e398874b16091d4e0aa917b04a91d2e56389930e960dec2a98b0b15e212a484247518ffe0f023a5c765160d1d061f9847c8e2720ec38947318ef62c1a396c5530b16436c428472b8ade43741e343d38e763cd20e3c3d3038d00461e98010801f0f4c007472587a6210a389c3d310891c3e1e991b482df089c0b746fd87ea13c237ac6191b351bce30f91e6847f087411f41c9876206543288387044a0a5c49481051a120d7405f81251c6a0722378c6511c2108ee4498733247a4424295823a8ddb089414b83b1032a1ce42c18765018619d433c837321961abc8dc871487330a9c1cc46bd895212022b3d1cd0ace1af2321c6430e891bae1e983810746154c2c588391096213484d889f112603ec2fa92b70e8e1a9c2f885c50c6a21622c9c37b0b2509ae1d181930e6a35c4068821d10a61b9413540a381460dca374c3b102ca0cfc2a481f5064614de0aa85368dc7198c25090d48dc30d0c6fb46db872e0de484987b28d93154c36446d98942198c95346c990a2436c218463d8d6a18f235fc395251a408a35cc3a30e6a064c84d889f1af21fea359c6e51b9101360ed907b009910ee1e9857b07460ddc1df8801113e1d5c3aa85f1213647b41b481e708761adc35c848b23ed0106149834100811ab635a8e1c8d331bec379803c8d1b0ebc381858c8c271c2c06143d38c26241c1e9855312261dbc48645dd8da225da1e9c3d311e90f5e8d892aa87a724341e984a511d212a44578095093a3b821eac3ef0bb90f4e48683d312020f543b2891887ab15ac2c5884b10561a64066889f07ae0f5439a87b3107e23440c98e4111890f4e2b5858b1096227c1e9868d069e064c4628765123216b43aa88db0a0605946d3468d909a212c1eb83d50f121a3439989190ebe244a355d0b110a10c2639b84cb0d920c247b1469f876a032a34cc3d307aa15ac24a4691867e) (ReplayFast.packedGroup 6 0x4a1c08d87170efe0954327801b04ee38947538151071e0ec45a087a90b16212c84d8c7b1a5228d208dc019044a02ac4948297070e414c94380b3010a375409287a903ae0c240828e2506ba006c13b828d05163a9c1d8882d16821bec289858b029a212c84d811b14690c2634a834902a9075e04281d6835716040b381ac8237481408d40b38032089405583870afe24a414b80c30ea60fac07d80a98c82389200cc0190b0a0c2200cc085035627dc0d58019010a31ec54086bd1911006605585850032173c0dd86510d3e191433880fa8033173c2c281ab0e2e02ac05980190151173e0d5808518e506ae04280ab0eca173c2e889c913f227cc0e089a103561bca2e7c0ab0ede37743b280850b9e17463b78765010a2b3c6ee8a810ba22b0a2e7c9f90dc6173c33089a0809f158402744b1851612c4351465593f612844fe462b8a6225e22b1c147235514364d68819144d02162c281bb010a02ac0b38f130b0206b42b180bf044a02ac1c381671e2616040d681d304c50216315850d0ac6195c2c280ab061206ec04281ab8ca2059c78985810e42143c2988541035612ec225847f016e0cba0d5c1670b02143c2a085310cc219447c085850f6e1c841a187e9241a0e1c3fa81ab0caa21d44118ea1081a11e232ac167019601dc1af81870e4506ae0b38f13070e195402a80970356451c213818e8c8b059c40882410ca212ec09b847f0c8a19567898387019619541b090b88f6f0e1c0e980bf02861f4232bc5850156158c18481bb010a1a7c36f86410de6195c33883c88dbf08a431f467189760e1c0ea83f10c42451c6a5844c8caf1d9450c4645816e03ba2b1c5850376059c2c091570ac502ce055858503761a7c67b9227227619c4059401983761ce432086a1241a06ec1c3869f076a1c0438392271c4a45041b381d5003111a650684a1142d09362ff844a815306ec90683870d3e0ed4320922722761f5c1a480b30e0211a405485a70c42487441240a98e021d6c1c383c9003208a432b82630c5e3a3c054824c88d3063461e844d00321a7423440b38c8216041c38cf7103e19b405945638ac618ae04289968ac716140dd816701563c4c2c083430ac6089414b83b1035a032c0a18f8b24d1158e3b785850eca0214952862b093a131c3118563142a282c4098a288c5702ac2c281bb0c5614343118343070e1c6c718864501961f5c22146458e360d0c1af92a90e46092c90e462b8eca1dbc04288170f7a021428687210ac7350c4cd450d8b0a1bcc0dd43d78d1e186440740fb8eb603ea184c4c9037502162c281bb09920212182c39707222ce2042c58503760c2404280ab03920c142b187611bba0f0442a87930a190c160e487e90eca377418243098b0a06ec1848085250e0f04426889301560e1c0ca83d7044a0ec449482971a1204941468e250c62193c91e8b1287af021494383c1061221543c983d7094e158e58a86bd151d14361eb8b12894f1d8458943d78ff22a3a184c585037602ac04292870782213c3d684a90eca1dbc1eb9287060b0f0442a8793060a1af418443d787623c4c1a18167019607fc06681432232063a042caf50b0a06ec05580850cc221543c98ab109ca2952184c30521ce2a42182ca930ff22c5a111c5630609021657a80ab010a37743f49286810b16140dd86df0156021457087e90eca2bdc57c81c9150e1fe41a1928910021ad444f83d6810b02143b28af883e342443fc419f95b6147457f40fb8a460f22055c0fb1312161405581ba829715ac22884a1092902ae07d8997029607c42b580ab033e132c07d92a5061247ac4cc8987094e0ea435a880922ba1ffc218898c83e303ec4c7419f81f6265c2c281bb0156052c07d898f0c461dbc95289910eca266c4cc86bb1a86129c24e84a1130e059c4c686ff067e090432888448297261407dc14b044614345618a351596034c2b5862b1096426c07d819f159e05340f8462b878215c42a88acd24622b02286c62b0446052c565856b0b02132c18491eb159a2aac2b8884b113e1d94567839d0eaa1b94286462b82962b0a111c22302962b2a111c14b04462b0c562854f0782213444984818f1a1dbc5664223952e052e0a58223062312a457a42238b0a088c0dd42438aa62c4a111c4c90622090c0a5862b0c8a2c542408223151d19160a5824306221d84315cddd078221344498aff0f1a2c4a188c14b1549090e57a814b8156052c24e84a9095a090c54e8a3b15c20ddc3b78af70aa60c44321878d15dd090e25684a9093a2a74570876515f2090c577876f1bba1ed457b42438ca216040ca84cb1b5e0fbc2af862b0692090a0a5c585029606ea184c38b02ce19120a5c3090ede15342c081951bba49d4265862b02961432184c0ab0f6e0c243b78829106a16cc58b4835878221543c983a9109a224c3c6885b099647ac41a8abc861316040ca88430a9a154c2a8854f15ee2b841848aee9087210c57b875f0b662be2421c76515f220d63118d428f6f16140dd8581032a1edc2a685530aa2153c5538a9b153e0c261c583088f6f2a74055876f078221543c9884d1126212c44f856b154e3dd435a88290f6e2aa2414c1670dee144a3dbc397134646c43aa40ab8156262405587bd0f6d1f5626591ea8f7b262c252898e8f6f161443580ab132e02ac952898512fa263c2b5858b10aa))) (q (q (ReplayFast.packedGroup 6 0x1cb222ec3ab224d115e19d8258886312f45324427870a28ea1e9c4ab094212b44fe43d18956128456943cf8cc6129441c43cd8ad615b45ab43c58c96356a0a4c6d70292466a1e1caf92046291a023c04713350e3e42583858ad60cda03ec7a900f90db62a886d8867b1ccc29643378aa210c203fc3cd00fd0b7616e8426864305143b84305872a0c1212ac38b04a90b2e00282ee85731c741e8429387560c82038c071091901fe1e7807e84c70e54722425d8ada11720c2c2130309096e109866884b30e1c28541e1a53a2a6a0e5c38b0c9e1d320c8c37b15d505663e2846882ab0e4c0aa401b873e006a0aac63b03cd042e1c9912c81eb336c56640a986f61aaa052c5530f6101f64f884a113e5015e12d90a88093115c7614019a4e202a45e94005803206441d38293044a00141c2876b036201242e68651016e120c12e917b0d0601f419e80a500ae44cc84a8ead13823b744ce40a5844a03d203ec1b10b9a08941d3829322f61a2405f80b702c20e14328825d090601043bd807d1e72078407585a9014a042a03ec6830d1219cc2e680bf05260e14112865104ba120c02083a700ae3eec075833706e6111c03e898a809300640c8804103621ddc3b5877b074e0a4c1128005070a072c0ac833d02da0f4c12c81550906012412e837300ae48bc18b80eb0596132c78e41598032064414981cb036201041d38225070a056479c8f2b09220dcc15c85a90b62098a165d2731362266c4c782cb08622822131c22504c6366a0acc01902b206421aec98f0942263219bc8b902a1091e2bf8f550e16091a0e5c03503960db2165c84b109a48cc44982ca84ef09dc4c143098382284a0c8c005003206c43bd81910a190b2e40a89ae856b273406d8a128507485c7c042778382263a130c045080d092628e8bb683ab0b142708c20831719c428940ab815630540698b2e803b4014104904c800b0064002822505260e9c0d881d50b9a45ec0ea8019000a173405b80bf02c20a4c1c282250ca20974241838f003a01040d883a7050a1a243418f39226642540f080eb0b520294905810b067a3ab43eb818b15b5042e1129143057214442a28372803b01041d38293044a0e147cc80570c0a19142e68651017e02dc12e81e10b52007407ac1f3021600241b9401d82a2007415c914301ea0dca0eac019000a0e9c1498225070a0754130833d02da0f4c12c824902aa0122124c00504c2006419e816d052607541128385074e01040d8838f1f32015c3b587770d121a0c33f824924ea097418b80eb04ee1e94408844d0786061c2c591e5109621344498b15243214a213bd2a102361d242e7426383c219fc12e426180320014130804103621df479582ca84c30064002815985260e9c1128f990cfe056419b425983ea1ac2024c293044a0e140244249874e08941c283730cfe120a123c2850649075601a8887039718c413b410b856a07d429b40f181aa2c72002c24701e2001207dc5ff0a2502962979192800b0e3c18880190362175c3bb876b078a0f341e780fb071e0a0c0c38005235637740854005803203ec1e783cd078a175c1418181030e0e1400280a50d1e096400540a5a45a029411380fb012644e400c876b071e0e141ae914106e6075428986af04921a0c310862f039509263518443218e045407540058122024c44385b70c1e098c130800522be092468482d3048a0c2488592ad0495183e1b3813100a90a0e706838501f240cc3238723209a188430d868f050607f41ae86610c1e487a2ebc5d7095229522ebc0190eee1dac0d887528b6f0244049854109a61f3419745238cb23fb47fe825e84a315fc7aa40fb81f6091e00c87770ed606c41c7849d0486042e08582470f15042e395878a81f700640858181078a0f340c880fb071e0e142db82510a4516de34785130bfe18942d485d70e22097412f803f06ce165c18f4523871e064400c80fb02160f3452e8181078a001c00580430a26383429189730c0619ec2db85a70e221f9c0f04523821600641c780fb079a29740058181030e1e0c016819e83231dac00c410b81f6001c00c83850b0a0f341e287d1093a131c328876b0eee1a6c344852303621d4c411807f0216064405f80b702c20752123cc1507961b8a0eacf81048e144a0c8c26106ce3e040b6832300a2063c0c88ffd03aa178c3668e6d21411d4e26b87b70ea51f4600c83cd01f60e3c3b5877703621f4412887498e9240ca3e8c4d70ea61f443ebc4a9095e2e523e8c4d70f6f1cac515475396e22dd41e58b188e93191c391904d0c0218942eb800304223af2391c2171d791b8e5b2872b183d1ac638683248ce31344388466186ce08a419186578e0a00f2024c33700920972323d2932065191639d864706b91906221844b0c23011493645d1800617441098205204917468318209201d173e0c58a50871f1dec00c42cb852608941c29161066d03c607881b1003102ce2a280b283af49fc515411b844a425404b80431fdd03ee1e780188167150c3588372815703540688b5481530dfc566408585961d2200dc0db0f39006605585850032006c494929d010a1dfc2bf80c301f602a2042c7650156006c94e8085099226243088ace81530a5c11283870ea602a41f5401b810a262400c80ab0b0a006c0e481ba8037006414b80b3044a021405583870b0a) (ReplayFast.packedGroup 6 0x1ab4500411d98a61af46214117898202f432884a306c9043e3848703013a043a088c39f22c90426262844c820f131422540b18abe13b2054c4c1112d00c60da803080670ccc52d4031806200cc0cd860e80670444018c1af00622cf40548c85053e2f7c14d826f180100c6054829b053e00c45b48b730cd22f22018cf01053e2f6c054829b0666192c400889f006233cc60d87b319a500c6054833305363c0414f8bdb0c96200444f8215066602a492b873305363c0414f8bdb0c96201c3ee88030fbe20043f2889f0062130422d80f7039a00cc10e8239047602b431886350c720c5405881070c8a2d82083c193020e1f042cf82ab096a20c439240b183d209b42f4821880670ccc054925705363c0414f8bdb0c96200c400889f0062130422d80f7129e307459685f521d617c401986310d56227c8758333053600c42608671243500ce44987ed0fbe0ccc11d8491023a1d0c110821f0066071c3d080b0815300c40548b7d021202a4088c29b1e021b62054ca5b00620424054876519010426260829f022e048440f86970d3a43e43558ea10eca0c4a054cf0101521d9467740a98062130414f86970d560ccc3b2868b021229d41d7803109820a7c1998f0117b6073405483932446033c40187df047202b43f8858d0d1a1c2466e810f88fa3c2c1fc868082131a743b2829b0062130414f80f7068a042475091cb0cb10426345869d0536130414f810f1a8a09a2054c29b151900c60d7869d02420a6c150829f1e0200c40548bc716d22df45d38b1f16e61354399837f10a2064c15e40a981521a8410882131da23b4c225841d024d02a61038333189a2f6461b859d17e900c635081db02220a7c14d8f010542141c05481fd24ae2f6c1dd8801113e0424018867d1e02113418681268213073410a403181ee3f4c752800300623f3c34b868b1d3201747eb8109090e3b9c302832683b7048434e82a1022207740ed41fd97be073410341db8536076c150829f1e0207f488685a500261a8422582d10d5d077619f81dc840f2f7c3588c7683bb3c043bf41db83b63c041508111067e1dfa0edc29b05420a7c78081db0d4219f422681190d5d076e780829f05420a6c19580a90d2e044435083451e020cac3948507051e07747808507060a2f6c1dd8801113e082c35781db037a172410381cd07c20afc5f68be917ba2fbc87585f50606033c31986b70be21c4c29041db800610d40ed420b860a3c04209820b106e20c4107821597a222645f7420f9e0203dc0e68003097211842eb420b8a4e14940678cf30b5a319a0eecbdf0ca631da0edc4331d51005e00b801302f104768e2823d17e902a65e38b6917222e9c0548b7282230484088869d0d2e207c14d82a1053e045c10790f91e020474105812d21f20ed40ca87391e023a840ee81db0b4e0054118838d06e5047608e87651789083e0888183022d082e5e38b690c762e9a103c2070412085475a4207a056081c76b4111836a044208ec20f023a083410b8eb2823b409c1058ed48223047408846599d3200c40e686588baf0df40e6863b1906175c60d46538c76320a2ebd2230fc608e2147c28f039a0f845f68be917be15641bf83952319083e8338ec7041e404a223ced308463b3a1f0c6531649049e6578be31812324495d8c7082231a7409383e105360a7c78081110cfa25d43b28bc50bae3c64223830d1959044609081108baf309c2eb850684d33c7c32c81cd1fae09a47d9411187c21d9414d8f01053e2f1407b81111d32196436c8f19039a00c601880028d633004641859d843a1672283cc4d17b230dc5fa80a9184d0f8634e83e084d309a433843e18d16048409386e305360a7c34b8f010eca09440c1832b0db20f8453a8bc50a0e19f422681191959141e0e686b10a0e46642258287194d1ac60e686b1051e11847718eed041e3a52357cb4703261aba371c76506890f865a583e118ed1b666268c3f17ea309c2cf8b308d63000c0e68aa28d5f32bc5f18c3118ba3024638873302fd1966592865917a100c67e980311f9d0c7e05c8d1880a3014418f43e1833632cc61b83e1181d198604784c5088907e61b0833902da3c4c08a866103f20152296c5610a591aae33e92548ce32dcc3388c12818b0d5c06242b3856604fc8b5467189164afa24fcae715e6127c56c426f84de31e2334cb1f04de2eba32cc0db17d5194e0e68b1e8c970eec88783971839191e23e847f07f61154013446f88de31a22ebc3b70bae312a111c6530445173610e810b0fc6327a1f0c37707c21732322c7b316a5137626e83bc8c1f06bc5984605800611847ea45d79e322f1215ec21d0579173e09e8143004d17364a483bd07262cb224dc505093516ae2bd85aa857b167415e88908b57198c06d85aa8b6f0e4c0e245b186f24aca2c3c333129105fe1c9832d054e05fc91145378b1e418a0b9c50f0a2613448a181728a5b0e2c3a692032421050616c81408a1b154c91e42e78456009a0b7c387032a0eb419d82ad233a481c1738d5717fa0b7406b816e822f04441b1405b852a1ce41d98e35044a0e1c1f5917301c6045c02d91ef0489006e250801a88bb08ac22e450b86ce0d64174416f82de161a248c377039a327c1a882c888af12845434371980632243d98c7a83a307441b88456891b12a42e144838ad615b463e4469895a)) (q (ReplayFast.packedGroup 6 0x2ac20b0c76f02c108a63b28227948e0db451d408f83a628d42a8808e83a728e43b2819795c20704576406180c2066c0e9819683f34aec12841d38aa2006c57a419780aa2ba209bd09b20462b82093ccb90a3a324a047c01b1585018606a819b00aa074c0478061169e049c1bd8393047e28ea093c05501aa28e2047ca4500c31d845a68a4706da2d5202ac19b024e015403082ef158e023c3b7839f026e1d940fc8cd11dd60fb40cb868483f307045854137811e167c11c408f8ede333c3b781c10eca33b2030c055024e066c06a808f00c233a42cf8ccc80c30bbc26082150712441c3b0864d026e1f4c05e829f04be0f0c113852305b602540948061031d04de2018ccc811f2b1c02ac13700aa1dbc093819b1e26023c0b0c76524e2485c0b0859f15f229bc10e810b10021ae4558416195ee070435f8bf2826f01540cd81270eca0ca2047c387059619443e980bd053e0c7c1e2822880ab2b2c093819b0b0a023c3bf819b024e2b2c7898161070e0b2c32887d3017a0a7c36f831f078a01541e4813682c305848118af482c3426c400810b14ed023e1c4864d220e1b4c789840f05961f4c05e829f04be0c7c02a822703f2148c7c082db02c2023c7478076881f1d8457a84038382408c84d880102162fc21f0c54f16060704577412783360354521812716761dbc5ad87f91002227c5a887b30eca2d72093c0d514861e7c06a812714850f0e13682ca824f03540cd8a350ede049c3b28f1306860f0c1f084028787200444f83c30f6628ea1e1c80121360f0a201c10b14590f861c386510fa602f414f83c509ea08a602a82290d3204da093c005164e20043b2889f148e1ecc1a18127134d0eee2a98a44875f291c4d686bd16a90cd62a78a3c86532b0c0e08ace83a7035451a419b94fa048654780d50242103c0cd8a2f036a154c4c18a9307962a1a0cdc773152104865478121070e0f840cd849114fd066e54783350242103c54083af03360f84178832915162a241dd81471dd60fb43cf84130dc2074c201419b87c20e1c39f841503361246156836f1511066e0cd89c6882b0b2c178901f033627421f0c3e107c9103e3b28a8e87cb14641654121951e3814547812115120f8628e83bb9506041e04a810682432a3c19a8765075e2a041dd8395068604844c143bb8aa627449668c16876f050c0c743af81aa28ba083c623020d0cd6547876f15210ca6549901f14fd0c9e2a78a88823b400c25e40d581aa04740d88a8081ab035408e81b1152d0c4e350869d0ba10c3695b8a6481ab06c408e80d5060b1d9456540d5835e0352181cac3094a2afa06ac11d03620352172c51915fd0356565876f159e262456682d1000a035c5638aab0b5a22a43ff80d50bce2b0206ac0d7155616b445390df1586198c06a8519082a2b142ee8abe85a329a443b8ac2857f190c56242bd834e3b6a151c5471b2d0a3e4498642823b06bc08e426f9542146c54c426d817a194494d8364842b0e2410a426995c24aec5374251a4ea49c41c98aeb15ee08fe25082e4847b2bdc36d8a7884770cd43a04177876a43cc128870b02ee1f64194423995e21464577421986f208e210bc33114c1065e05e837b0ada0e1c1db8585053e1f4c1e283670452065c32e867b07ca42a430185fd11460cac449877f1b9212620cbc0bd0982194423e8365053e25cc3bf86190e421c9c0cb803c842b1b5488341e78a322a2208ec1e7023a2a3a0f3c11d154a079c08e899683cf079c08e876115ea1af458a42118ada15ac57c420f8a362b6a105c8090ffe081e1e08af483fb153c57f41e9944a270c0aa8a0883cf04744cb8393023a079c1658b1306d2407435a84af095212b428c8c99196a25dc66441e78726047493883bf10121ffc58981dd8ae22bd20e3cb170ae22be208ec76f023905be1cb8553014a146425681c6823b04740b78a7c83372ffc5488a930686048206bc387068606541d682ad081e2ff46ab80d682df260c3b28a9115260d0c1cb81218ada154c50081e721ce029435a85c5100212bc254889f0eae4aac31386e50be21a9c3338e1d10e62534387411d82420b2c0b7811d13be066c3b289e083370b2c1c985531402475435a851b0dca1bbc4eb869113a504763b28233072604742a9901d1402079c24e84af095a1ad43188519038e311c61c8daf186905be0cd81210eca26644cd92a507260d0c1658a0123aa146c35a86e50dde05bc70e89e2838f0dec2b483bf1402079c0e388008337048416587650335071e44f81dc833715a411983930336154c3fc901d1402079c40084ad0a32227c0ee81c715d907762e291d50eae1b9c2b3419b962e1af457b41218242066a0edc3bf1002146444f8a1d0b5a27a20cdc765072627141df899b1002227c3d9898e824304841db8bd3086e200444f83930eca0edc5538aa903ce02942b687570c621274257865d1532188c15186a282431d94090819b24e210dc40187df162e29ec11f8aec833704841c9819b0e9614640e3cb17160640740a386d112be1f220cdd271086e20243ff879f1bba0f0457c412183361d2c35e856d24e210dc400889f0b5a4aac3728343081e04842a98aba82430d0c1c99017095e04820cdc3430b02059c93884371002227c95586e5230a049e938856d0726377480b84af086e200444f92ab0dca1af4090caf715a6) (ReplayFast.packedGroup 6 0x14c1fb82510d42112a0ecc3b1032a0b5c16681d903d906a602380e901ce173c079813d02a235b487281a909b61a6c34e844503ee3e1a0d4c047027a05446b690e505de03a407385cf0352401c7c386a10896146c28c8ca0835306c4177856901e60cac3428141089206a450284a9193106a66ee858b10aa1e4c13a41758cb61e12079c04702ea0d8c0bd81b101e604f40a891ad0b060ec487c81a906ce0d64284850b22d2496434286b507da3a740a08449157e2b741b4839118bd06a633a829082eb039c07485cf24d105461568165067205a41b1926901ce173a0a7c7ad15d2265c3328100827b160c06140e3855a1452023c0e3055a0ce40b2914f09e61b9402381b1076204f403c818724020d6429a8f851c0a0bbc6ee814f05d61a147f3926f088612743508689051a033428c841523fa2c0a0a7c04701c606c429a871b09e504f607184f3055a0ce40b28169008e06c41d88195042a3e142a48e05031e04f40a185cf035a07fc115853b0a7a0b748858151018e0bbc390814f02ea179428d83c2825f146c097415185c20992097c51915a903ce0b383b706a5038e10a834303d6038c23d80e3073a08540f58e05068606c41d880f302860ebc6f2812f0d3a1a0c37a412f85de1cbc114840708920504251829281e70d0c1d89269031e142c89b868b0d3a03cc14840e3842a0d0c07181870d9e3f942848e05061e0e740d881eb05de0ec40ca8727025e024c048815101ce09141ba829302b201f41cb840503b505460a886a10c8104be177833b0525038e10a86c10d9e0ec40ca812f027a050c0bd82e105aa07fc0d691670a7a00f41b9822b01c504be10a86cf0b0a011c0d88727073a38140f582ef0d6a15941a1927507620654934818f061e06a409782d30a1244dc350864109720a4a169c3b1032a0b7c16981df22ce11620f5c16703d61c6c28944b982b201f495092890c11128e95086548933051c70443c38a32328c4ff8c9518de32942548d42873b08541ce81eb06860f0c23dc18705d6010c1d743c3842a38141ce81eb05de146c28c8ad509763b821d7c1df1e1208a4397439d808e08543688ddd0d6a06c41ce82ef0a320f0c1d7884b109a227c449847b09322b1223dcc650b5a33821e1ca1b143a4a244fa43af878208e21cec34302ce0d4c0a18063031e01b404580450a621504736869508f50d4e78981aa85b7050c0c7806324d60baa167c3ef234a14e42228181012606b210ac047036214d2031c093031d011e39b8389008e0ab40b2833902d227ac8a7822b03ea173c0314047808e1b2c0f582151c0a0bbc28c8990842b08542028215008e38140d886cb03d60bbc149c5190ad24a1c2c5884b10aa227c3c98ab30b5a2eec2728ace842b011c3658389220d07ae1a1858102ce3c4c0d68143242a0baa023c215044608540d8804705de15a40f58857028e1b542c584f110aa1a143c98ee913462b2a13ac347157d0856023821503d70b94177404783d60e740c68047044710144cb404f880a25fa023c32b0526013c94383b1019606c41118275132e03341c48047018e1d3434b875d1de909d61c487370762065416782db06e609d413f8352873b0ec406580e901ce173c789804f02ce063c197819e86770f4c950898c8527013c9438f130762032c07480e70b9e03340b38581071206c42c2849d098e0ebc197818f05260cec40886e5073a27bc9628a26873b0e2419d832b093a011a19dc6950e99011e027928702ce20443728acb23fa1ebc0238cc48447088c4bf4293893a0e2439b81b10762065416782db06e609d413f8201250e26fc111c2930b160f041e141eb809e0ec4065816707121cdc0ca9107044619343618125080200f40f582cf06e609d419d80fb0d450cee25d819e83d719341d880cb01d2039c2e78f130356059c0f5818f007e471a0f5c2230712441c36181250762032c07480e70b9e059c35086f31d6207ac144429390aa1e4c5268a4f149229841ce912c81c7061c07185ce83d70d9c8e1818e829f0494156833b0526053c04e81eb0f9511e655c8b150c262c1a16ccb03203e2aca0fbc685200d038e0fb8076816b08ac0718455016a442a13dc6070a2509461d9875b0e02128a111c5a50b4e088a05dc53b0a5e02ec12841c38abe42842998479099a02720a0c14105b209ec0e142bd857a07fa25ac5312311128e0f58d9a89230d9c1ac8483a522373220ac5e10906093c4fa42e38a5e0b8a173c2e702a1103e4cc84a915ed100e1c1868321120a2c1b3822d0c024a4401e43eda40e05243054063876206548b3806305d10f262c287d7234e26e21e2c2851b4636121e1c56d17650ebe07d818b8316143a18fc4c105360e2432691070da61b0c092840100761a8c300806285070a54112838723dd0946094804508f508fe26591d0845316a42d2871882c30e4c085861d1c51018605e86f080ab0184398805480c301540da819b00c201543b580050eee08a4702856f02c238e484d87c3109622a40e387b315e908a63bd87771bba074e4cb83110e55058613b899a80c301540cd80d500c1023e3e5803c80c3023c0da876700c225f2047c1b50ed60eba030ca3b0d7a291a02ac0610336035402a8a3f0aa2006c578405580c20154572406180aa066c06a8061011e074c2a883430452006c0b08005053e485c1418a551bde)))) (q (q (q (ReplayFast.packedGroup 6 0xce40238553007e2802023c02b162500be0108047160e2ae452e8331005d011e0238a770042002c0a384cb1626154c55c8a5d066211c41f186b523e62ba2023c02114ee0de403a829b001615bc0a383890daa480c33f83951c1213c419586851292401c176880106be426c3c3402180ea004e0da8aca801700843b78a770042002c009876f1485004e010876f00fe0de4027819f00420e2439b801315720ab419c806d02da011a009c0210ec22c5403f856f1016004c0278f13033e018c574833715e901fe010876f0eee2b2a031c4c50c9a0c7c05a80e50476009a023c06322d100860058021145a00840238ddd0ade01fc4c08a7114f606d414d8a6924e229dc1a1808f0b16147424e8a6b012a3b82047c84b10164864533407f80421d9453b4021808e002c0108a43147a25f428e8107146d008602380df00422664580851d020e2b72010c0df0ef601fc2b78ddd0702023c5818ac501e62b5428d8afb00422acc405858b094a2bba079c047011e264408380de811f0e0439980df068601fc2b78193008e377428c851d01e603e40838adf15ae37540108aad101638b42d8858b256e1d1c56886b509b218c4047872f0dca214c2fa88a90ffa1214569408f8c3e18642488125011d03e62b785190a3a03cc1c087330686064c4cd89931316008431189871a8638b495b86b509b238744c786e510a617d4242908a81e71dec4c480e3820e2afa06fc07f008e16144cb81b50efd01fe3b2856f008e067c4cb809515ea013c58986c915d2131414d865f0afe030c380824d013a15fc061867500fd03762fa80df240901fe351862104a101d6009877b01b9011e07b80130ef603dc06e40218dfe1eea009c0130042011c0a392030daa49ec9324047808e265a027c2e5160d011e03b801300421cdc1c4804703fa01fa023c2ad0672013a010c99701c6051c01080750ade03741a080471c121ad4079874b1626154c23492b711361ffc1e0858b095e2b4c2b18ae081e7090c58992b7112203b620d8ab880eb00840718147001604d41a08e090d6a0eec52292b711361d4451d402180ea037402380210aa629e2010ca6f00420e6c53340e380ee03740238ddd00ff2bd4010839b1571011e1a08383008e004a03bc00b148501d60058a2c809f01b48e14047855a480201fc6b51c1100be2b481532516098a009c01306820372010c4a901a61e72009c0130016005e2c287770375004e06e83a700421614005911101c60a640178013028e05ec07980471d5a208c34181272192144a009c29922220e9c0c7801702d63c4c0098e090dae1b14092803f226e0b9c201822d047e21040ba403f874e3cac076916903be08ac2758fd100fd004e0098ead0d0600fc8c1828a805f03742c2800b22220a641d3802101c601d478980f9028e050c0bd802f05ce01dc023c51321923ac42d48dd0805f05ec0a384d70b0a002c888802f009e01cc28990c9008e049c33990c70502062c29f8d08824f0a241b3849122421a8a023d2b5093a162c425909b113e011c2328a2a809f002c2e790cd220208ac16e8d09024e0a2434490c70cfe204423f804f025f000c2158b6a824f09ec41640f98b0a002c888802101ba0e9c14c807509ae063c07c84cb1c121b5c3628125024e44dc145850905c64162093c16b019a03b4093822b0511049e0b5814d105a18040eb849d08960f2207cc97f00161614888802101ba0e9c14c8075031e05ac0098127226e0a2c1b386890c2a03e2093c5850016444401080dd074e0a6403a818f02d63cac076916904560ac401f86890d06049409386852529049e226819e80eb002c03a8017031d01d63a5814705c9005e00b916906be0abc03a4013802620b41b38673007d008606e82ad0b0a002c8888299024e05ec0368021229e150c29e850f1129049e15681690756002c23686a5031e448c8b48685001205b47959167024e1b143cc83ec824f1d2c92f8127089204ba093c69b088a1892036c2ad02d201b42e740f385ca1d2a03ac01702f245a4747807523c1038e3b580dd8b0a002c0dd4013a2d2004c174406d83321172009d25f002620b2023cb231712270474b8bb2807f366c14685a524be3cac1ec400b835e011c3b2804701e606c42c28e5f0ec2011c09e80f31a96063407385cf0016059c0bb835300c61c1c01f8045008601b47dd82db0a1200b487285d91cda3e1c06e831307a6049a06ec2491739002e177804701e6352c07385cf027a06340058d6d078a3f9417585090d52439438a8e690cf207fc19786a1007e01142c480dd06760c4a06ec51b1739002e1778569008e03cc6a580e70b9e161409e83b1031a1ce40ca82ad02ca453c07187030e1209fc142827906ea04c473482bd065e010c0a481cf0c4a18fc93a84c70d4618c406e833b001503761e480dd14bd04c6177812f1bba0ab42b480cd01260cbc8aa813102a20bac76c82b90bb2177c73686a3093a162c0a7884e82a337742b480791fce49ec351849d049e265a079c0470ec2011c0798d7f01e6011c09e81510762039c07485cf035239a40ff84c90b0635b40ec8e9d09b61c7c37e41d985de210410741a981d2039c2e780f3008e04f40a8873903520d4c380870703b2076c15c869d200e3e1a0edc0470e7203cc0d48353027a1c0438381d901d2039c2e78151033e04f438391e9018e) (ReplayFast.packedGroup 6 0x6bc9139155021e1a8406a800b0cfa0fe40e7863f045e03bc34d80730402022a00ac00b008e06bc03b80f3071a009400e876501aa0bbc2b4855f076a160c39c81950b0a05940ae812d1ac246b46b6813105460dcc72f82fd0462060c74e801503c63a84045c4d7149e02cc2c5401d8eca157c1da85830e7233dc40f86890cda19fc34180a306c6008c91391550c8e11f418a80730cfa00740974025801603cc1c68077076a160c39c81af008e04f43b2812106c6039c07480a1024e10648a880250f1e04fc04581d922a9028e2af819502ca058c0ae80b10c8e1be4051413f9cda43b2098d1ad249634b207cc077035e03e2093c55f09de13c426783fb035904860ca816502c604b46b6837322a608ac0508771046d03e63b2899681e71d8403b40e582f6051409f81ac8163157c2a58455016101de02381af00ee132417740a782ce455a03bc077014e10140d7807706ba029a06fc4a1131d029e053807714da29ec2a881b1001629942d98a68814f06c40538077162a2b2c42b85c2814f06c403b8569014e1dbc93a80df08d22bb42e18ac081bf2b342e18b16814f06bc072899a80ef01dc0538a7b01be12a453740df824229dc3b780a514f101de0d880a7001601dc2548a9d01be12a45618af5008e1dbc1be84a9095e12740d78397225a200c449840f0aa6190c56940df814e03e403bc00b01be03cc03b81270aa6170c565412780ee06bc0238b130c9a1e3c1074077808e06bc00580df01e60df42b481270aa6170c2c5884d11261d1c318878f00ed049e3b78acd072e023c8968abb1002059444f92ab0a3613fc2818add09763e92079cacf162a15a43b78b170aa603cc2c540df95522a5c1cb901d154e1dbc55240a7835e26040938131014e06c40d780471312265c047898702ca0acc06f849d0f7a0f540c382ce826306bc0058984824f029c0d880e5801606bc2b492a50b1621543c980e502622622072d2a50b862752053c1af133501fe28d8a0480ef146c55f406395d2214453b404f812a0f52023c06301ca018c57f804700c606bc538899115122bbc08588090ffe0f043b78ddc808f011c031804f00161a7c03b8afe809f013c3b2804680ef06c43af838d028d018e0d8800b00c62a5c0d78989008e153c56183c1109a224c3c68acd0ebe2b2a031c1af00fe011c34f80cd0016018c06a8077014e153c10380b386ee21543c98437151d029e0d883b50ebe1bdc2d7838d1856029c24780b280ef26044c18393021620043f291590cba16bc4cb4063835e011c2a7807f03621a7c0b3812700c6002c0a1838d028e01dc1a388031012224c3ff878d07822bda0a3c3b5091e09cc37b80a7016630aa0a1c75f00ee082c1a340778656091c03b40638016299454e806306f215ac1e0901710aa0e443c98a95068e0cac12341278f36265a090c1b114d101fe0d7851905dd011e0238a71160601fc0d88ac5072e44b4400889f25561b94379407f808e01fc072c1b1158901fe0238afb160629c40058a9f072e023c8968ab315fe200419f889f2556059457d8a5706661702023c07f008e06bc07281b1159e0b4454040e58362262203fc04701ca03541bb854f035e084406f807f202e0efc254851915ea20045788a8714de06843f290f3043a364a072c393072e2a4a03fc0df04220ddc2a78bff00fe405c09084a9150e2ac4922876f0479037e4cd8981131e1b6c4c14047835e06c428c82ef01ca011c90b8aca808f06bc0d8800b0a9e037c023898114f629bc065c4a90b65011e00581af0a9e06c428c82ef01be03941088127008e485c57a40478a9e12341d880cb02ce04c440088031012227c44987ff23761e3419b86e51332265c4c68811008d04c6035897e824f266c57c83c101e721543c980f281cb002c2a781b101be03944c48ac3078221344498481159503962a7800b01ca26045338a6f0b2a0ea2072c21102ce153c07288011006202444f88930ffe1e342c5851d093a103c09091bb0dca09040b881ab0262263c5698127080904c62c5849d07820cdc3de898d024f19341f992828243266c07cc4a915f103ce0358a6081bf2a5c06f8a6481db2b3c2d68aaa81cb037c1d482531579037e55480630b85023e2d69091075101fe53b8af5162a1b6c5474077865a2ae203acac715162c2c53986db15e101b622b8a8480c726142548a9c808f0cfc2a4832506461f640fa8357080200f43638dc48057085c55e40218c461aca005c0211c0a0aec00580550a3200ac06a8a3c8057011c010802b1c0a3772015c0210eca018c02382bb001604841cf80550ad200ac28d851900da0e0403a92cf02c2055412b8a01093a2c0c56f863d15d901d615d800b06520482036c2bb0016048458b823d159900ae0318047057600841a1800b00aa04841c1802b055a0e941b78519036a2c045818991070209aa015c0210576002c02a85190055018e15d800b0042015428c8e0514e1011e3b780208057381416c402180420aec00580d51485008615d800b005600840908a7700c6011c5654063990e1afc66b40478b3e2bd2015c1b500420aec00581210486074a010c2bb0016048401080550056011c53b8acb021603b440040478682008436a8498807f21543c9810b146900be08587e30431008615d800b05ca0152005c00b1c0a01dc0058e050016051c0108395005e)) (q (ReplayFast.packedGroup 6 0x4b3a050c075002a01cc3b78a43162a02342a880e9151e0704569408d832e2a12045c19b03822a7203fc551003501d6039800d00ea19d414d83b323c6023404a84c502520324025844480eb01cc00a807f01420054077856f04ce01d4079808b070a2bdc1f18a6e81170a6c425811d011613f453d40f395d623b421d8aec81df0f34070ca2d147228ec3648a4481431dbc00a807f94860284574838515e901d60058a6515362a743648aa680e7003400584c100ea1d8400c80e100e601fc3b080e30eca090c074ca8f00c62bd2071ca8315a6167c56e407f8ec2005403f8015077628bc51d8a37072615ac2d140e1801a130403a8073011b0a6c3b28675051607943a7800b041e2a9458384790afe0234372830081630ccc52e409f8eca290a03ac0b1013e003403a804f01c101d603a80e1951e2c54061c1c115e901d63b780b300ea29ac56986db150501d60598735001600640c9851b00ea485c06181c114de2a740bf8ab0818715bc53f8a871522202c25290e881672a4c57c8adf162e154c03140b1813e00545168a2f148e1b6c51d409f801a130404f8073812a01ca04fc09f15b6130400580a314ee2bd42528a5d01524afa050c0a110a9028e0058aa481431e4c25e8a76813f0034005807904ce1dbc00c80a10146485c04f80b10aa62c5c5538abb07520974400409f80162b7c56e809f153102c62b78267001602c4045858b094a2be457b88f10875022e42a8793011502c62b78aa9153a2a5425280a79016162a051c00b154223f4585843b16110286133800b09ee146c1378adf15ba027e472843a81170ea425e8a6680f300540058a31079a01e403fc04f148501e651d8a370a36129451f8a430ede485c1dd8a3303f6162a039c3ef0889017e2a88a38801b003402f8ac480c70e7c06d84a50f39017e28e800d01c62b2a023d09b113e00be3379204801b0074005800d005e2994536837714de0e1442a8a490f26161a017c00d005e2b8c08e838515dd00be023800d00be042c400909b20460de494392cf15c200bc0e68a54805f00bc23085cc80bf011c02f909b1002212c035800d00c5017e1ca805f05f1018e529838514a9017e2b78047001a4a1c02f806300da162a031c8550f2601ac525405fa11e15bc1ca81a3008e0de40069287032603dc14d811d0b16146402f806307d61d8410d8073070a01e415387fb0e662bda03cc76508f101ce95e879b15d1017e44f805f03261cd43ab8755091617c403987fb01161ae415587a680e7087c110810c80c72bb41c28af8808f00340058a9b023a0e1454e400d801600345328377008e20044a483331491011e1ca856f2136227c0d1804700e6298a023ca710a9e011c2c5851914ee29cc3cd8a7b238229ba023c00b14ca2134449878d14f21dbc53b400d801a37743b781fc801b0474023856f0b160034031880100d6295a031c3950ade426c44f81a315de122c8758b030eca2bfa006c56f023a162c023845b072a03dc03f85190a3a12cc4178871110201e44008891021601ac1d4878d00c6298400687c311521d5c3aa85f10b4100361ca856f211e00340d1407980fe15bc08e851d0b16146402383952136423c0d180790216200c449878d01272bd43b78af68117064c39a86b90ff60aa40ab407980be116c07b84b3105e21c43d18379001a038403c809f0d72166203fc395251a011c1ca856f034604742c5848b05f201e61ca889f21d60de41df880311261e340318b1500ef1dbc58b4047872a002c54f82f921362a742a783950ade064c00581a32046066c08e858b0a32122c2428aa1154a1e6c3b78aa9154e1d5c451889308421364186400d80be12cc41787a323b2003200ec047002a002c521876f0a52007444e4073a04629ba031c765094d014e42a801d8f260072023c015001628c2012ca69098202a495f8a4e803b01ac5154015836201dc2c18047014e007400a8077035e03cc012807d0eca10140f489cc804b00540d7807705de03cc00e80d50eca15a493a858b109a224c57480b301e9008e3ae8996803b00540d7801d00ee1d94111401d80ee160c02380a700ee1d942c180c30046011c07380f300160e3439c8195003a00940c68093065e08dc4ba8e4905660d9c3b68f8706262972012c0e90eca039c0509269004a11141fa8237004e0acc1a240258eca160c06186a10d36210411b80271c920acc15b83670cf21c5200ec1af00ee0bbc2b487650cea160c061802301d2011c07380a1019a0054079927500160e341da801d00f206340128d6d0a2a25d41b3831705120c4c12789be804b454c93b84f0803b06bc00a80770eca160c061802301d2011c07380a101e6002c1c680c7076a1ce40ca9269034e007415987090e060c2c0ff81ed07fa13c4917805280470054079800b071a01dc1da85830e7206bc023869f06c60bbc0b2817b01861d946128d6d22a608ac278823707ea008c950807e804715a493a858b109a224c28d806315b900760058344802b06c402384c9035e01dc1da8583008e002c07c80f3002a127425784a90eca32641f7878f0c92206c22191531d3a070a00ac00b01e60e340d7807705de15a41da85830e72011c0ca80250eca007400a83630046489c8aa81310e121c0c087809d0d4212ec045813f1cda06240c390a1016210640398ead02822e72045c077008e) (ReplayFast.packedGroup 6 0x224c2864013981a070464d4009836a00241828009036a06bc00a829f0ec2004c112805b0eca0fac0668a43072a15bc0d1909b100203d4084862901622a92009c0090eca004c0048761151e2bd42cf8b12802700240d7809e801306d40d78015053e00245618acb159e28d40e0876f07462a0433b8013012a131402983df004a03d4560402589420e1402a879c802706d40048acb0ede19dc56781af146a2b0c0e08a810746084400a83030b1611d442586e52136227c3f5920501da05342898ac6801306bc00a829f0026002402f8025044a028c25b80611bb900962a8808d00c20f8419340098026131404a81af002a0a7c0048b1515f2291c02983df004a015c07a8aec80af12841c2925b00ab2134066882708ce04a2012c009162a1dbc58b81af148e2be42cf8a928013005403180f50026131404a8ee1004a0054031822500aa004c262829f15ea2ba4552807f09420e1c494807506f6496c9538b13019a1974327920303de00248298660804b005415d811706ee018c02a8013098a084400a807f0ede188c02b808b15d6350c0128801010e0ccc529405786ee005414f8af701422ac4196805701f102861bb8397067e02e452a408b89420e146a1884b10161fac55d407f95ea2ba41c2884b1016043a031c0550026131404a8063033607047708af480c7015400a82bb00c60ddc02a83970026131400a829f01c21dbc31180e9150e2bdc2fc923d0c621a8c32e909321d5015600981af002a290c51d876f0c4629146a184a11472194405e8061147a146408b810500a9004e009808b00fe004c04585530aa2153400a80b3014e194405e84c101423c2c2a080c3044a095407940b38026005415d8117014749d43b78856811706bc521876f0775004e08e801300ff2c54071876f0165004e00a807f0242022c07a807f0242022c10881b5035e00540098ae90ede028a009c07f0242022c08e839504220f442c5847510961b9484d908f029a03241bd80130ede144c5844013835e004c56d40c981920052045c0550115048603f811d002a0a7c27b81210ca202f426080a11e16157c2a080c31e2e09ba061c08b033611cc06141218242047203fc0150576045c0938377023a084400a807f011a2b4457084a5019101fe0938377023a084400a807f07a203262c5884b10161fac12e8ab480ff0ddc08e81af019201fa093c2bb023a005408b81218242146c56841218a36011c1c78ad2823b06bc5218a371476291c3b784a5014a2912053c55124ea0784943405f80be018419a4063822e0232009c013162a2bd400a8225053e029c031819e814f12ac2a88211002a2c4c52180a7070a2ae43f5884a821f1fac55c410d86720962031c64f0a59004e574801300fe1544547810d15f2018c523410d80fe0434045820f00a9043625585b482170ddc8db407f95062b4c51b807f15a1042693a8acd15d629143fb8af6814f0dec05340f986f61e02051c225053e03cc2a98a9b158206445708ad11472074425280a30b1503d63288365010202f408240f3954e2bac1c387d281c700540d782110ede06d414f8acf162e2b7c57c8a470aa612942c588550f2618a4015ca6100560ccc0e88aa8811706bc518808b155102e619984dc8153127432140a390162aba027c61f009d0286260826c8103045c054407581720a0a006c2330019015615d805480e70a5c3744009801212c2027c68307ad005600680e314ed003600a800d00e6028403a876b0aa615bc040846915da23b4202804e810315bc4c686c9131d01d603a8081097602841c085530c86226c3ff807301c607744cb40818102038c56d408181c602842a98073002a15bc051884f0f5a265c2578a5d0102040c077c0d315e9028e2c584af0f79028607180a1162501e62158002802b00540718a4280eb038c57f80e300f2028c03a878d11361ffc0ee407580ea038c589407980f2038e3bd800c81431ddc0064075801a1d8c050854f01c601d458a83cb15e9038e00a8075148502860398075132d01e6039899680eb1dcc0064073836a0032036cb010a322c22029c6230211013e2b7872b0dd50076620878d1991006e32187c8801b003400a8134801b005400e8a350ade29a400d8ac1001a1d8456686c91585003600e8acf002a007451a83a300362b042a8800d019a2b0c250879c8037007400d8305159d006e00a801d146a0034066800b152e29a41be801b23da1efc44984c1009e19dc566878d057d00be0af82b2803b00bc00a801d147200540058a311476014c1c2401d802a04d400e802f8ade003406683950346426c400800b247e10c200ec01d002a027a00ec0790039006645187bf005d003600a85850376003400c8304801b003400a8019168229a45608ac30d922b34027c76f159500fe1d083ce804b426c44f8686801b00640068aca8037002c00d8a96801b002c00c8a97001a013c00dc3030049006601f801900ea01cc05085510ade01b400d8a6f0ec207e2036c06d14c61cb43b08a90814329b4542810b026e200201fc07500e600545168a39145e00fc213401980ea01cc00c80a10c461dbc071808d24ea03a4543826915ed03a600d84a11526350c54840e3802a03ba050c01501420234070caf50aa2006c54740a19472089c517401980ea01cc00a800b0142006493a821101c2023407180c98956))) (q (q (ReplayFast.packedGroup 6 0x4e0208765002500ae0028ad8802700140db8f01008200ac0d7803319ca33cc6608b5f00260cfc0028f01189a00c45e38117010249345f64033800a06bc0158041036e00c40198c4f19ce2d845e48cc3022e02045f7924d067e11ba019c00506f606bc92b8031007e00cc08b8081160a00140478ab7067e001452d924d14e900ce0028cbd19662e9c5a5808f03820ccc6308c0f067e1372009c005189a004c17b8c66805700140db80311e0201045518b05161e2c440d7808f14822adc0198a8d00562bca019c005067e0e5c1bb803309b900ae2ac87330aea064c22887b31146229c454878921be1f0c0154041800a06dc586403f800a2a8a015c5730222198c06d849a804b047c508401d872a0efc40088032136224c09d801d19ad006675b903301fe3bc200bc0fd1e49005640083dc8027001418c400d8a2e2d8a005c37f0ab218ec3ac8351010900261388005807e00ac00680150026002c0e48225052e00241d88195070e34244948125051a389432792750c62001400c80170ad2010420291fd0b161bbc426802515750106015803f072e00540ca801307620034005822503920a5c00483871a1224a4092828d1c4a193c3188005003226644bf89870662230201fc00d002a004c00581c9044a0a5c00483b1032a0e1c6848929024a0a34712864f24ea001400c80170ad20104031807d0b16212c44f80ec8057003400a801300160724112829700120ec40ca83871a1224a4092828d1c4a193c93a8631002e15a403181590b162134449802b0a1a02c2015c00d0016004c020809e80330e1c06b89eb02ca0ce427988951d35005600680090016004c0208134801b002400a800d0ef62a92006c015130a018c5548017001a2a5c00c816f154d00560048014803707cc0154015802e146c01f80190036014c00a877b00c2154c0358047157e032c569406b808e262a030c04715b9005602980170a36146400a800500da2b544c880610ef62b12030c6231a8612a411c4053802e146c28c806315be2c0c023c3ef0c4612ec221401b807e0064023877b002e146c00d806106fe49d40298abf254216ca029c01500260a5c39a80170ad208940318623080a162c6a1884b109a2b04561889f1056224c22880ed0e8a0eac19f86b50e5e1b9427384750cba0d3c146883f019a014a030c98d1316025431180df1a85011e00b801b15d626642e3884b10aa011c3c98a4503622b341cb83dd14bd006e93a80170ad20054009806302b2162c14b88550f261dec00d8ace807f018400c801700c62c4c4cb8b1503ba212c023803e80c300642c280630efd00fe0d88a428033002403080150ede0e2c009801905c900ae07380728037004c031802b068d00662b0864f0bd6072a00bc01500120b2a009c0130362006c0048019007e01ac00b801301aa2a1c54884a90aa616ca035c017014500fe00b89828037005c03f40199502005e043801700321af407b801301aa0054165801b06ee0234401880911261ffc2e3851b0a3200fc2a980a515de2b840548ad2807f006435e809280371af456140178036004c06a83770032005400482cb00d601d428c8991254a0e844c786630f6600fc41c88a3002e262a03ac009132e1dbc4cc406b8012263c1b6898c80bf0594444401b8012262200cc0130362002400a82cb0ad2017c00980d500320dfc2a98063013e01d421b85cb10061274449801b0012005416585190115017e00980d50032154c39f8063001201ac3a58569010e027c0ac85ca8033006403180150012017c58b806324622c5202fc00500c601dc675401980260354031800900320054165856900be01d42e584ad198e1dbc6624075801201d2043c1b10025017e00981b1013d0066031855115d9004e0048012802f12741474013802e004c51740178026005c00c86bd14750066009897c802f0244009c0a1002e15bc00a82cb014e004c0cd807f1522154c1bf83cb0032021c44985c70a36162c24e8a850c863012009c0a7002a0b2c05080170ade064c1e383e701a21efc28d80b30e6a070442980130aa6164c27d8789089e017c328836b041e1dec55f405f87ce164c02f877b1581017e1f38ae880270054575865119ae017c00940b3878e426c4258063038d02c60318b16814f09dc03a40a18142028e3b78a8e8143005400b856f0eee1dbc94e80a1078e1f0c45480a3083e0ddc55240a380c60dc2050c7770ede4a74184856f00c601d404f841f06ee2aa204fc063159d005e00b81e700c1005e0508017013e00541658b0101461dec17240a38b262b12050c98300ea0704507809f87ca005204ac77b131102460318a46811b0ddc21b408b80c62c0a043c047109501fe0318a9280eb266c031c06300fe002c1c38009000a01d437680d480ff018c3b28aa480c71d943b0806280eb00243b5813480d7001400a40639626002400a800505de15a42a9806300ea265c57484ad0b1621543c9806b14b901d603180751626002400a800505de14641bf855300fe2bfc57a8571259a213442a8a4311261e4c2c1813d0e8e1d141d486310d6a2ae44428165005e073c07281ad07f202fc8e7407f8012265a03ac0631626002400a800505de265c547839306224072031c76b15950186165801480bf0f541b585b90122185a02bc0d301a2305202ac2972195014e27c814a804b) (ReplayFast.packedGroup 6 0x200484d80e9001200fc05e8085065a0e44067807d00ee1d9401f802109920292010c0bd010a023c040400f866200c2005c00b098602f2005c4c3097601fc26284c3001e02140c6832b01aa01d40058031010e01b401f8021015a0134031810b1002426c41580e9092e020409d86a10dca038c019922b037e489c349825e809b130c262807501aa003c042849d0016021c036845100620cac04a8131052e268c4008807213620ac3d680e902060284040857723ae016424a4021807e01b4018849d0286018c0988100801f130c04284c3097601fc26184c500ea00c406a8095007e0ccc00780a3009a03a2007c4c30976131403a807301aa00fc036800f01fa00cc6cf83a9100201dc44f8765010215dc94480212375003e018803f066602440568165001e1a8409d81bf206e097c23180eb205d003e178803f066601b42288095093a02041cb8577077220044038793113e20ac3d6849700c60a5c12a81311bfe3e5c0588795092a040c6cf82570c6e4a2419e91bb00ba1adc282800e80e7130c26280d500ea12ec0a0808d012601cc005808a811b0234005809e8127130c26280d5097601d40a08093018e0ccc09f41418986131406a8075097600c40a0808500da01fc01f8063028742fc3c8810a82831314261803101aa01d424e8141020304043d587ad2136201c14b8085007e03a41ee80a1072e02020a0c4c5098600c406a807502630a5c11280cd07d60254042806d007e020406983330aee028c098865d017504fe3508ef082771a2467b4131876203ca096c20324cd03fe07f8f3b02423cca07fc11d024a3cc207bc0f71e5a03b479940f7823e049479740d9824a03da059cef901da3bfa050c22501fe3e1a04dc03f011e00ca03dc7db107901ae0358129022e3ae2035cebd005640fa016c02d1d7a049c821402d824204a475d401f81b202a2001c141003e3f0c21f8fc70bda02cc0018f79015220cc852802c8007050400f8fc3087e3f1c2f680b30142000c01bc13b0f8d00b605980a100060504096812f0912121c0348f0f1f963ec414287ce803f02cc0a080371dca3f0c00f813b0166028400181410f8e04b47bc848900e23c3a00fc14101423f042218fc3000617dc2fd8fcd1f6201bc04d807b030e060403583ab062e3d34787801f1c42137c244802d199100de7e08141016600dc050800308be04c426f813e8263029c8698130816722847e140a18282110421e8fc71f863f040598f4d028605042208fc7087a3f047e185ed01663d340be8f790152019c05041438a0205f47bc41419f8604947e381210d36000a09fc1871e9904f62c780e08277208488180a8826f17b406dc0a901433dec097406b8be617ec7e587d91f61018614d806300ee0a8406d81af043a1d9409b80a100d6018209bc0db035e01b435f80a281b7036c043406b8b5601aa089c11315e9048e0918121023e41e2091d075022e420203cc0790242048a00ac0a301d20e5484d801481d303a4051413588261832054c413015104c620983e8814f104c053412f88261042096c413081500ae217802a825310d40154127884a00aa092c4230055048620e802a823f105c015411d886600aa02bc0570569030e2ea80c282330e8c26e404180820bf208bc429005503c62ab807c819302c403180c90145034606880f11631034606880d316e1044625a87f108fe14442298656802f40cc00b8eb6815702ac15a89ac821f0464226802a820b1024015409d8c92027402090f481c3112c07040bb810a42a404040b5816a02ec01340f79dee03b6216802a81c30384015c02b01ee03b455f81b9005503b60768adf0ed200aa076c0ed021e28da076c10501da439a087c1b3005504260f887b2820b06dc01540f78eea2b72076c8012136262c09d8ad281cf0e5c07340bd8ef601da00ec00d15fe1aec589400d801a06e405e400d817a00740d9800c803b314440e837b017a06dc00e89dc81d304ec0364095807e0ddc04240938126002c04a409181ee03a4076809081ff123c03b40f3852e43ba057cbcb176e1aec5bf404da136138a005c03f001600c40e6804d223603f2026c0f3010a00c40e6837d0fc21f7c02687ef100601f427080af0591002e0798031039a002c07ec0bf016102be1a584e8809b1f7c40180f701e6021401881cd06fa116c11980c7015e01dc0268ee7067e0f6c01940f3810a03cc07cc333006103ce004803e81db01d4057807e81d302bc04340e786f219aa072c0452031013e120804f0e5d038e1bb85b7100a0e62070c0e1086a10cc20e8ed081c3111c21c842520f9037e80a8209008d036e0db81af052a018c051806d053a021405f859f0161035e19c8946810f29dc3bc808681ab002403a40cb80c603262cf806c818710fc02291e6800b001424f40bf800a3c0205ec0050ba5016600280588173001492440b3800a22da058c005161d02a60028524814f001428f40a5800a2c12051c005148102860028b3c813f001463b4095800a2f62049c005186d02460028be8811b00145ef408b800a2da2043c00514e902160028ac881030014588407f800a2b9a03ec00515f901de0028b0c80eb00144ca4073800a2e9a036c00515e501ae0028c7880c700145464061800a3212029c213041a3ef2023d02b1fee081483440418e761cf401e4033800a2ada018c00514b5)) (q (ReplayFast.packedGroup 6 0xb04102892e80370bac0f282f5009e081400d81d51ead013e17a8b35136a2c6c5c180d31e0d011e01a8181005e01b40618045031a061c02c84f7008e013c0038875081a42bc175805300ba3dbc7f19083040a020a02ec2f5041a3f144da8b1b1706034c78240539e8a3e9c7bf8fab041a24c2027c047006a060403680c3030e13dc21e800300a63e9c7d485ef041a16f402780a880a701b406184f700ca0bd40298f6f003f04ac00f40539fba01ec0544047830200d4289806d008a0f7c0c6818709ee3d9c7cf80230bde011c21e800320be16f400a90610bbe1c6c01690e4802b138400a80a6808f10348578fcf20c20824041403f825645f40974035806a00fc0288442807f06040028035065e01ac2a285410a62144c02d85ff007d00d60c08007008e144c2ff805b0e4200d2023c05100a60474023405380a6048408b906e80a7014c83b4057947a30ec06989da80a7047c83e4047824a03b48364043804a010c023805f00c201b42ff816d2451011e0bd806c8087132c00ec06b03020382001c6970d1e000c01d8443003a014c0c0805b000e00d6012818a803b014c0c0851300060d2400380530302061c016807300b20084017805b0df61c1c2ff806d008e497c091801d05d6010c43a8b3702e6015c07b400380a606040c3802d00e618c402d80450bb6017401d868f0d2e00d40368477080e19442358513063a0274406860705d60224057900920723e6c17a800280e70634029c68f01c1011e023812100a5011e82b811f20b500160238004807b00f4002401380260012036d2c7000901ae099800480c714dc0024061860e001202fc55b000901768a2800480b715f400240598366001202ac4bf0009014e08b905480a3163c002404fa20a3eda026c13d0009011e2698132807b05b428986830d1e001c0b680fb0c421dd438282b9007a0124099854109a618bc4ec832f06ce0d841ac822d031e120c3668050807f188434786830092010201dc7790009006e00d8053008d000e00190511eca061481c4007800a163c90b816d0a26001c070869d0e1a18942ea806a806704a409081171d9100c6057802d8eea0012015c4e121fd008e82e80c320a9001e002818d02da001c90b81b3258e04cc0db802d004601bc04b80e50055008e06280230057048c3ba801c804742f40618029008a03ac07f8097232e12d40608023005603444bf402b87560a5c08d402381120a5c055400782da00142be9157000a1dd4002858f005e15f4003921702da1b740188187005604cc289835b070e1504268880d057204b431580c70046036405981211df900c690b86dd067200142c7816d031e155408782b90a2500be0db8004805b0ce40db818708da0bac1aa926f022900ae19c82ad005605b406b86a5036e485c93783250eea4962015c57d02da455a012c769000900860dc80048037037c7ec4015a20a04d2009c55d0f71003e0078ecb024e41b2007c02b023e3b3a004c3311571001600980150012003c043800500b602f404280bf019100160098005017a0054051806d001201840078087010200840e887170219004e01f80bd010a03e405e80850012004c00d8063002a028c1ca806d017e02c41bd90aa8037001400a80a3017a021400480bf01620dec0308613010201dc19f8118800b01dc01980150146001405287650102006c0a68025128a17d2012c03111561e4c00a80a3017a021405f80b106f60e540e240218382018a00dc033017a021405f80b106f601b400a80a30af200c41988262800b1d9404080bd010a00240368015014615e400780870b5a1bbc0a981a5114a229c45480630fe6437c3e1819d00620334198827d03ca00ec07a81070cba01b403f8451020a00142494015835e002605e8025017e01d405880810012025401f800f010e021403681090aee018c00a803301360cb41d480a523ae02ec40088030dca197484d889301d21e341d8858100fa01540f29185029a0bfa00ac0bd010a01d4004803f00360054018401b80ee009404080bf016202f4042807500da042403183ab001e021c2bb8009012a00fc018833323ae02ec372865d00aa006c079400f804200fc06a8021007e003c01981af01460ce403080bd017e009404080b1010a439c40092190195008601080258eca01da010c0bd010a03e40078033017a021415d8021002605b405f80b100c202041cb8379077a039c400880300fe426c44f889309821e3403e81af099600bc051862d00da009487585f50db6033432e86e500c61e5c05a4021817a06ec03b80810ede02c405e808500ea439c40188930f1a01f40078033004202948ea86e5069a01fc19f805f009a1ad41908e1d0e5e1a7434d859700590136007803302ca0eb405e808500ea1dbc0588021014a4754372833f06460a94873880311261e3403e834d00fe20041cb873505760de41199289221214ac3fd823520d60a1a010c0bd010a1f5403e80f10f69003e07e807700ba03c405e8085009a1d9401080a306f2020402c83431baa02e471687450d6a003c2bd87330722098c8eb8629029a1b9417d880118aa013a02ec059017a021402687650042028c040879f0b6201fa02cc03f017a021402687650042028c04083a91002426c44f80dc809b1d9401080a3014a407c0404021804206bc03a4021817a0214004803f0752) (q (ReplayFast.packedGroup 5 0x132005c00b00760144021400b800e00141ff802900990016028800700020012003c02100762b2c02c80070012290c1958112801300ec0178996800f00bc0058021000e188c30d8043004a00f434e899714ba0004565800900b6005c00c80710315001e000800b01c10016019800e800300d40c0806d000e10f4002832f000600340008023003601ac26885450a86030c289818d030e13dc008815b1f920c6c1789217045648dc17580131ea600ac7f4401380263dbc84182c1007d004e0c282131ee20b0c5bf4011a0363d6c7da8ff321fa02a2006c685049602dc00940078002008c00d8035030201b40618045030e001c20690af02b63ed48108f9120363d6c10980828003008c00d8035030200bc03680c3008a06340c3805909ee0004008800d10ea103485782eb024a3c8c7dc902b0582138402b400d89ee061c0c0803500da030c00d8023000200440068513087a000c00a90251f2600dc2c8859b0be640a48a6902b01520b14270887c802b17b4054883310764294434812f00ce3e542de813480233d047ae8067026e0492006c0010046006c0c0803500d61344298806d01860014289818d030e13dc00381a1018a1c3421e832f0006026400886a5247200347ae8f4b1ebe084c01840118bc61a1412580b70221003606282f10d4a48e400885ed030a00e47bb400180460604017803500d613442a285430a2601b40618005008a06340c384f7027201bc0ad8fc90636025c01382f1242e08ac04c923705d600342f680a910664294097800100ce007c0c28f890b7e005200fcf3f04b63d22006c4f700223dcc7ab82c3005a0032008c0111f06019c00f4011858200447d6803f89c23112008c0670256004201cc067007d008e0c08035000a011c1978099003601ac2a2806d0186144c1ef818d030e13dc020802320223da47d0813902b604ac0338fd305e200468e481bd00720042020c181006a0014023832f003601ac26885450a86144c036818d030e01048068f670272056c7e4831b1f9e485c115923705d6418427082c7188901060c08035008e10f40018005065e006c03585450a8214c4289806d031a061c27b85ed00a6056c17880410c2209842dd804920ca3e8c7b587c700ce323a024c5ed026e019c00a8f428083181c02d84f707e2010402482f3009e3e5a029c4f71f1e013e0338136808f006c01a818100da030c0c6800702b6403409290108037060401a806d01860634023801b009e04840928062809f011c27b85fb00d2036a00dc0470bf601a427b80db008e00d40c0802f00da030c022818d030e016427b8007024a21d420690af05d6006c7a38f831f5a) (ReplayFast.packedGroup 2 0x1d800100422b2a000c02d00020dec58940018006000400480ef1d15000e02c8a428003000401782ee8003001c01d8005001601540008043001a003c00280070016015401d8043081a0004001825f0d3a0132007c00700160154001803b000a0004021800d096a103400e869d00f2021a006c04b251e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30905 : (runProg 6 (evenMask 217) (s30905,get4 s30905 0) p30905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h60 h64 h76 h78 h80 h84 h99 h103 h108 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z7567 u24 24),(R u1 Z3 1)⟩,⟨(R Z986 u84 84),Z4862,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1760,Z5537,Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R Z6450 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z160,Z3850,(R Z7773 u99 99),Z160⟩,⟨Z1190,(R (R Z5104 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1975,(R Z5744 u60 60),Z1975,Z1975⟩,⟨(R u120 Z2869 120),Z6674,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4167 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1382,(R (R Z5176 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u44 Z2198 44),Z5968,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3037,Z7029,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4753 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1509 29),(R Z5353 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),(R Z6200 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3317,Z7312,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R Z7602 u99 99),(R u65 Z27 65)⟩,⟨(R u29 Z1051 29),(R Z4895 u60 60),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1825,Z5591,Z1825,Z1825⟩,⟨(R u120 Z2666 120),(R Z6486 u24 24),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u120 Z1247 120),(R (R Z5121 u14 14) u78 78),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2032,(R Z5771 u60 60),Z2032,Z2032⟩,⟨(R u128 (R u120 Z2886 120) 128),Z6793,(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R u80 Z396 80),Z4220,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1408,(R (R Z5205 u60 60) u84 84),Z1408,Z1408⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),Z6024,(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨(R u128 Z3083 128),(R Z7098 u99 99),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4773,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5381 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2499 49),Z6252,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3380,Z7347,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7646 u24 24),(R u65 Z63 65)⟩,⟨(R Z1121 u24 24),(R (R Z5068 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,(R (R Z5629 u60 60) u103 103),Z1863,Z1863⟩,⟨(R u120 Z2764 120),(R Z6534 u99 99),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4028,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1321,(R (R Z5139 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u120 Z2072 120),Z5809,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2976,Z6829,Z2976,Z2976⟩⟩,⟨⟨Z495,(R Z4292 u84 84),Z495,Z495⟩,⟨(R u76 Z1451 76),Z5267,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2322 109),Z6108,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),Z7175,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4798 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5406 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),Z6358,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3464,(R Z7502 u24 24),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R Z7702 u99 99),(R u1 Z100 1)⟩,⟨Z1145,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1145,Z1145⟩,⟨Z1940,Z5675,Z1940,Z1940⟩,⟨Z2802,(R Z6584 u99 99),Z2802,Z2802⟩⟩,⟨⟨Z323,(R (R Z4147 u14 14) u78 78),Z323,Z323⟩,⟨Z1352,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1352,Z1352⟩,⟨(R u44 Z2152 44),Z5852,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,Z6918,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z542 76),Z4556,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1490 93),Z5306,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6150,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z7227 u24 24),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4837,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1723,(R Z5465 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z6406,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3530,(R Z7531 u99 99),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3618,(R Z7575 u24 24),(R u1 Z10 1)⟩,⟨Z993,(R Z4873 u60 60),Z993,Z993⟩,⟨Z1770,Z5546,Z1770,Z1770⟩,⟨(R Z2626 u99 99),(R (R Z6458 u24 24) u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z165 u12 12),Z3857,Z7835,(R Z165 u12 12)⟩,⟨Z1196,(R (R Z5108 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1984,(R Z5751 u60 60),Z1984,Z1984⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6681,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z382,(R (R Z4172 u14 14) u78 78),Z382,Z382⟩,⟨Z1388,(R (R Z5181 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2231,(R Z5982 u24 24),Z2231,Z2231⟩,⟨Z3043,Z7054,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4757 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5362 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u44 Z2446 44),Z6214,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3323,Z7317,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z7619,Z35⟩,⟨(R u93 Z1077 93),Z4903,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1829 44),(R Z5605 u60 60),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),(R Z6498 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1260 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2039,(R Z5776 u60 60),Z2039,Z2039⟩,⟨(R u113 Z2921 113),Z6800,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z402,(R Z4254 u84 84),Z402,Z402⟩,⟨Z1412,Z5225,Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R Z6054 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3091 128),(R Z7110 u24 24),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4777,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1583 93),(R (R Z5387 u60 60) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),(R Z6260 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3390,(R Z7365 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R (R Z7656 u24 24) u99 99),(R u65 Z67 65)⟩,⟨Z1128,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1128,Z1128⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5640 u60 60),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u120 Z2772 120),Z6546,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4126 u14 14) u78 78) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1328,(R (R Z5143 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u45 Z2084 45),(R (R Z5820 u60 60) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2984,(R Z6839 u99 99),Z2984,Z2984⟩⟩,⟨⟨Z505,Z4334,Z505,Z505⟩,⟨(R u29 Z1470 29),(R Z5274 u60 60),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6116,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z7185,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4815,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1649 80),(R Z5411 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2529 49),(R Z6366 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3489,(R Z7507 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,Z7720,(R u1 Z104 1)⟩,⟨Z1167,(R (R Z5091 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1948,Z5701,Z1948,Z1948⟩,⟨(R Z2811 u56 56),Z6606,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z343,(R (R Z4151 u14 14) u78 78),Z343,Z343⟩,⟨Z1356,(R (R (R Z5162 u14 14) u60 60) u78 78),Z1356,Z1356⟩,⟨Z2182,(R Z5860 u60 60),Z2182,Z2182⟩,⟨Z3012,(R Z6950 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z546 76),Z4568,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1494 93),(R Z5322 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6170,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z7242,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨Z943,Z4842,Z943,Z943⟩,⟨Z1734,Z5476,Z1734,Z1734⟩,⟨(R u49 Z2576 49),(R Z6414 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3540,(R Z7536 u99 99),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7582,(R u1 Z18 1)⟩,⟨Z1003,(R Z4877 u103 103),Z1003,Z1003⟩,⟨Z1789,(R Z5560 u103 103),Z1789,Z1789⟩,⟨(R Z2651 u56 56),(R Z6470 u24 24),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u76 Z176 76),Z3873,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1200,(R (R Z5113 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1996,Z5756,Z1996,Z1996⟩,⟨(R u120 Z2878 120),Z6692,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4182 u14 14) u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1395,(R (R Z5186 u14 14) u78 78),Z1395,Z1395⟩,⟨(R Z2238 u108 108),Z5992,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3047,Z7084,Z3047,Z3047⟩⟩,⟨⟨Z618,(R (R Z4761 u14 14) u78 78),Z618,Z618⟩,⟨(R u29 Z1554 29),(R Z5368 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6228,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R Z7323 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R (R Z7634 u24 24) u99 99),(R u1 Z39 1)⟩,⟨Z1091,(R (R Z5060 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1834,Z5612,Z1834,Z1834⟩,⟨Z2734,Z6510,Z2734,Z2734⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z3980 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1287 93),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u56 56),(R Z5787 u60 60),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2939 113),Z6812,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,(R Z4270 u84 84),Z455,Z455⟩,⟨Z1418,Z5242,Z1418,Z1418⟩,⟨(R u109 Z2314 109),Z6064,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R Z7137 u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4783,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1593 93),(R (R (R Z5394 u60 60) u84 84) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6280,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3399,(R Z7489 u24 24),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7675 u24 24),(R u65 Z71 65)⟩,⟨Z1135,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1135,Z1135⟩,⟨(R u45 Z1873 45),(R Z5650 u60 60),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2776 120),Z6556,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z308,(R (R Z4135 u14 14) u78 78),Z308,Z308⟩,⟨Z1341,(R (R Z5148 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R Z5827 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2988,(R Z6850 u99 99),Z2988,Z2988⟩⟩,⟨⟨Z525,Z4426,Z525,Z525⟩,⟨(R u29 Z1477 29),(R Z5286 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6126,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),Z7205,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z907,Z4825,Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6382,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3498,Z7514,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R Z7736 u99 99),(R u65 Z125 65)⟩,⟨(R Z1173 u24 24),(R (R Z5095 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1963,Z5712,Z1963,Z1963⟩,⟨(R u120 Z2818 120),Z6616,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4157 u14 14) u78 78) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1360,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1360,Z1360⟩,⟨(R Z2186 u108 108),(R Z5867 u60 60),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3023 u60 60),(R Z6971 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z551,(R Z4628 u103 103),Z551,Z551⟩,⟨(R u93 Z1498 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),Z6182,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3302 128),(R Z7262 u99 99),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z962,Z4850,Z962,Z962⟩,⟨Z1750,(R Z5507 u60 60),Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z6428,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3572,Z7542,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7597 u99 99),(R u65 Z23 65)⟩,⟨(R Z1011 u24 24),(R Z4886 u60 60),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1821,Z5570,Z1821,Z1821⟩,⟨(R u120 Z2659 120),(R Z6478 u24 24),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z194,Z3877,Z194,Z194⟩,⟨(R u120 Z1236 120),(R (R Z5117 u14 14) u78 78),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2002,(R (R Z5765 u60 60) u103 103),Z2002,Z2002⟩,⟨(R u120 Z2882 120),Z6734,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z391,(R (R Z4187 u14 14) u78 78),Z391,Z391⟩,⟨Z1402,(R Z5194 u84 84),Z1402,Z1402⟩,⟨(R u44 Z2243 44),Z6010,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3051,Z7089,Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4766 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5376 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2495 49),Z6244,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,(R (R Z7334 u24 24) u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R Z7640 u24 24),(R u1 Z43 1)⟩,⟨(R Z1116 u24 24),(R (R Z5064 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1838 44),Z5624,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2752,Z6518,Z2752,Z2752⟩⟩,⟨⟨Z285,Z4012,Z285,Z285⟩,⟨Z1304,(R (R (R Z5135 u14 14) u60 60) u78 78),Z1304,Z1304⟩,⟨(R Z2056 u56 56),(R Z5799 u60 60),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2964,(R Z6819 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4284 u84 84) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1442 76),Z5257,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2318 109),Z6082,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7143 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4789 u84 84),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5401 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2521 113),Z6350,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3427,Z7495,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,Z7691,(R u1 Z90 1)⟩,⟨Z1140,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R Z5664 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,(R Z6572 u99 99),Z2780,Z2780⟩⟩,⟨⟨Z315,(R (R Z4142 u14 14) u78 78),Z315,Z315⟩,⟨Z1347,(R (R Z5152 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u44 Z2139 44),(R Z5840 u60 60),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2993,Z6876,Z2993,Z2993⟩⟩,⟨⟨(R Z537 u12 12),Z4490,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1486 93),(R Z5295 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R Z6136 u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,Z7210,Z3237,Z3237⟩⟩,⟨⟨Z929,(R Z4830 u103 103),Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6392,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3505,Z7519,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3825,Z7745,Z141⟩,⟨Z1180,(R (R Z5100 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1971,(R Z5727 u103 103),Z1971,Z1971⟩,⟨Z2831,Z6656,Z2831,Z2831⟩⟩,⟨⟨Z354,(R (R Z4162 u14 14) u78 78),Z354,Z354⟩,⟨Z1370,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1370,Z1370⟩,⟨(R u44 Z2191 44),Z5938,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3032,Z6993,Z3032,Z3032⟩⟩,⟨⟨Z564,Z4650,Z564,Z564⟩,⟨(R u29 Z1502 29),(R Z5345 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),Z6190,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 (R u120 Z3307 120) 128),(R Z7308 u24 24),(R u128 (R u120 Z3307 120) 128),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨Z982,Z4858,Z982,Z982⟩,⟨Z1755,(R Z5524 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2590 49),Z6436,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3585,Z7555,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R (R Z7569 u24 24) u99 99),(R u1 Z4 1)⟩,⟨Z988,Z4863,Z988,Z988⟩,⟨Z1761,(R Z5539 u60 60),Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R Z6452 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3852,(R Z7784 u99 99),(R Z162 u12 12)⟩,⟨Z1191,(R (R Z5105 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1976,Z5745,Z1976,Z1976⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6676,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4168 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1383,(R (R Z5177 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u44 Z2199 44),Z5974,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3038,Z7039,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4754 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),Z6204,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3318,Z7314,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7603 u99 99),(R u65 Z28 65)⟩,⟨(R u29 Z1057 29),Z4897,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1826 44),Z5592,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2671 120),(R Z6488 u24 24),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1248 u84 84),(R (R Z5122 u14 14) u78 78),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2034,Z5772,Z2034,Z2034⟩,⟨(R u120 Z2889 120),(R Z6794 u24 24),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4222 u103 103),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1409,(R Z5207 u84 84),Z1409,Z1409⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6032,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u128 Z3085 128),Z7101,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4774,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5382 u84 84) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),Z6254,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,Z7350,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R (R Z7652 u24 24) u99 99),(R u65 Z64 65)⟩,⟨Z1122,(R (R (R Z5070 u14 14) u60 60) u78 78),Z1122,Z1122⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5630 u103 103),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2768,(R Z6536 u99 99),Z2768,Z2768⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4122 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1322,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1322,Z1322⟩,⟨(R u120 Z2073 120),Z5810,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2979,(R Z6830 u99 99),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z499 76),(R Z4312 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1455 76),(R Z5269 u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2323 109),Z6113,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),Z7177,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4810 u60 60),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5407 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z6360,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3465,(R (R Z7503 u24 24) u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,Z7706,(R u1 Z101 1)⟩,⟨Z1146,(R (R Z5088 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1943,(R Z5681 u103 103),Z1943,Z1943⟩,⟨Z2807,(R Z6588 u99 99),Z2807,Z2807⟩⟩,⟨⟨Z329,(R (R Z4148 u14 14) u78 78),Z329,Z329⟩,⟨Z1353,(R (R Z5158 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2156,(R Z5854 u60 60),Z2156,Z2156⟩,⟨Z2998,Z6946,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z543 76),(R Z4560 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1491 93),(R Z5310 u60 60),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z6152,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3294 128),(R (R Z7229 u24 24) u99 99),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z934,Z4839,Z934,Z934⟩,⟨Z1729,Z5468,Z1729,Z1729⟩,⟨(R u113 Z2558 113),Z6408,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3531,(R Z7533 u99 99),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R Z7576 u24 24),(R u1 Z11 1)⟩,⟨Z997,Z4874,Z997,Z997⟩,⟨Z1786,(R Z5548 u60 60),Z1786,Z1786⟩,⟨Z2628,(R (R Z6460 u24 24) u99 99),Z2628,Z2628⟩⟩,⟨⟨(R Z166 u12 12),Z3861,Z7844,(R Z166 u12 12)⟩,⟨Z1197,(R (R Z5109 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1987,(R Z5753 u103 103),Z1987,Z1987⟩,⟨(R u128 (R u120 Z2875 120) 128),Z6682,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z383,(R (R (R Z4178 u14 14) u60 60) u78 78),Z383,Z383⟩,⟨Z1390,(R (R Z5182 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2234,(R Z5984 u24 24),Z2234,Z2234⟩,⟨Z3044,(R Z7059 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4758 u14 14) u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1535 93),(R Z5363 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6216,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3324,Z7318,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,Z7620,(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z5606,Z1830,Z1830⟩,⟨(R u113 Z2719 113),(R Z6500 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z3886,Z244,Z244⟩,⟨(R u29 Z1261 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2041,Z5777,Z2041,Z2041⟩,⟨(R u113 Z2927 113),Z6801,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4262 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R Z5227 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R Z6056 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3093,Z7122,Z3093,Z3093⟩⟩,⟨⟨(R u80 Z758 80),Z4779,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1590 93),(R Z5389 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6264,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3392,(R Z7367 u99 99),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R (R Z7658 u24 24) u99 99),(R u65 Z68 65)⟩,⟨Z1132,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1132,Z1132⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5644 u60 60),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u120 Z2773 120),Z6548,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1329,(R (R (R Z5145 u14 14) u60 60) u78 78),Z1329,Z1329⟩,⟨(R u109 Z2110 109),(R Z5821 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2985,Z6840,Z2985,Z2985⟩⟩,⟨⟨(R Z510 u78 78),Z4336,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1473 29),Z5280,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),Z6118,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3195 128),Z7202,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4816,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 Z1650 128),(R (R Z5415 u60 60) u84 84),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2530 49),(R Z6368 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3493,(R Z7508 u24 24),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,Z7725,(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),(R (R Z5092 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,(R Z5706 u60 60),Z1956,Z1956⟩,⟨(R Z2812 u56 56),Z6608,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z347,(R (R Z4152 u14 14) u78 78),Z347,Z347⟩,⟨Z1357,(R (R Z5163 u14 14) u78 78),Z1357,Z1357⟩,⟨(R Z2183 u108 108),(R Z5861 u60 60),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3015,Z6951,Z3015,Z3015⟩⟩,⟨⟨(R u76 Z547 76),(R Z4592 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1495 93),(R (R Z5324 u60 60) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),Z6172,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z7245,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨Z957,Z4843,Z957,Z957⟩,⟨Z1735,(R Z5483 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2577 49),(R Z6416 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3542,(R Z7537 u99 99),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7583,(R u65 Z19 65)⟩,⟨Z1004,(R (R Z4880 u60 60) u103 103),Z1004,Z1004⟩,⟨Z1818,(R Z5561 u103 103),Z1818,Z1818⟩,⟨(R Z2652 u60 60),(R Z6472 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u76 Z182 76),Z3874,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1229,(R (R Z5114 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1998,(R Z5758 u60 60),Z1998,Z1998⟩,⟨(R u120 Z2879 120),Z6696,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4183 u14 14) u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1396,(R (R (R Z5190 u14 14) u60 60) u78 78),Z1396,Z1396⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5996 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3048,Z7085,Z3048,Z3048⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4762 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5373 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),Z6238,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,Z7326,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R Z7635 u24 24),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z5061 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u44 Z1835 44),(R Z5614 u60 60),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2742,Z6512,Z2742,Z2742⟩⟩,⟨⟨Z276,Z3984,Z276,Z276⟩,⟨(R u93 Z1292 93),(R (R Z5131 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2053 u56 56),(R Z5791 u103 103),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2942,Z6813,Z2942,Z2942⟩⟩,⟨⟨Z459,(R Z4275 u84 84),Z459,Z459⟩,⟨Z1424,(R Z5244 u60 60),Z1424,Z1424⟩,⟨(R u109 Z2315 109),(R Z6068 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7139 u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4785 u84 84),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5396 u84 84) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z6284,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3413,Z7490,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z87,Z3763,(R Z7680 u24 24),Z87⟩,⟨Z1137,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1137,Z1137⟩,⟨(R u109 Z1905 109),Z5652,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z6560,Z2777,Z2777⟩⟩,⟨⟨Z309,(R (R Z4136 u14 14) u78 78),Z309,Z309⟩,⟨Z1342,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1342,Z1342⟩,⟨(R u109 Z2122 109),(R Z5830 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z6857,Z2990,Z2990⟩⟩,⟨⟨Z531,(R Z4438 u103 103),Z531,Z531⟩,⟨(R u29 Z1483 29),(R Z5287 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),Z6128,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3233 u64 64),(R Z7206 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z926,Z4826,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,Z7516,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R Z7737 u99 99),(R u65 Z126 65)⟩,⟨Z1175,(R (R Z5096 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1966,(R Z5714 u60 60),Z1966,Z1966⟩,⟨(R u120 Z2820 120),Z6620,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1366,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1366,Z1366⟩,⟨Z2187,Z5868,Z2187,Z2187⟩,⟨Z3028,(R (R Z6973 u24 24) u99 99),Z3028,Z3028⟩⟩,⟨⟨Z555,(R (R Z4637 u60 60) u103 103),Z555,Z555⟩,⟨(R u93 Z1499 93),(R Z5335 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6184,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3303 128),Z7280,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z979,(R Z4851 u103 103),Z979,Z979⟩,⟨Z1751,Z5508,Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z6430,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3575,Z7544,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7599 u99 99),(R u65 Z24 65)⟩,⟨Z1042,Z4887,Z1042,Z1042⟩,⟨Z1822,Z5579,Z1822,Z1822⟩,⟨(R u120 Z2660 120),(R Z6480 u24 24),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 Z1237 120),(R (R Z5118 u14 14) u78 78),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2003,(R Z5766 u103 103),Z2003,Z2003⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z6736 u24 24),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z392,(R (R Z4188 u14 14) u78 78),Z392,Z392⟩,⟨Z1404,(R Z5196 u84 84),Z1404,Z1404⟩,⟨(R u44 Z2247 44),Z6012,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u128 Z3079 128),Z7091,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z724,(R (R Z4767 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1565 29),(R Z5377 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),(R Z6246 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3357,(R Z7340 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3730,(R Z7641 u24 24),(R u1 Z44 1)⟩,⟨(R Z1117 u24 24),(R (R (R Z5065 u14 14) u78 78) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,(R Z5625 u103 103),Z1856,Z1856⟩,⟨Z2754,Z6520,Z2754,Z2754⟩⟩,⟨⟨Z286,Z4016,Z286,Z286⟩,⟨Z1307,(R (R Z5136 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u120 Z2068 120),Z5800,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2965,(R (R Z6820 u24 24) u99 99),Z2965,Z2965⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4285 u84 84),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1443,Z5262,Z1443,Z1443⟩,⟨(R u109 Z2319 109),Z6084,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7146,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4791 u84 84) u103 103),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5402 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2522,Z6352,Z2522,Z2522⟩,⟨Z3430,Z7496,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R Z7697 u99 99),(R u1 Z91 1)⟩,⟨Z1142,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1142,Z1142⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨Z2785,(R Z6578 u99 99),Z2785,Z2785⟩⟩,⟨⟨Z320,(R (R Z4143 u14 14) u78 78),Z320,Z320⟩,⟨Z1348,(R (R (R Z5154 u14 14) u60 60) u78 78),Z1348,Z1348⟩,⟨(R u44 Z2140 44),Z5841,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2994,Z6887,Z2994,Z2994⟩⟩,⟨⟨Z538,Z4492,Z538,Z538⟩,⟨(R u93 Z1487 93),Z5301,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6138,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3242 128),(R Z7218 u99 99),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4831,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z6396,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,Z7520,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z147,Z3830,Z7761,Z147⟩,⟨Z1181,(R (R Z5101 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1972,(R (R Z5729 u60 60) u103 103),Z1972,Z1972⟩,⟨(R Z2839 u103 103),Z6660,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z357,(R (R Z4164 u14 14) u78 78),Z357,Z357⟩,⟨Z1376,(R (R Z5172 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u44 Z2192 44),Z5956,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3033,(R Z7001 u99 99),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4652,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1504 29),(R Z5346 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),Z6192,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R u120 Z3308 120) 128),Z7309,(R u128 (R u120 Z3308 120) 128),(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4859,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1756,Z5526,Z1756,Z1756⟩,⟨(R u49 Z2591 49),Z6440,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3589,Z7557,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7570 u24 24),(R u1 Z5 1)⟩,⟨Z991,(R Z4865 u60 60),Z991,Z991⟩,⟨Z1762,(R Z5543 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2614 113),(R Z6454 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3854,(R Z7789 u99 99),(R Z163 u12 12)⟩,⟨Z1193,(R (R Z5106 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1981,Z5746,Z1981,Z1981⟩,⟨(R u120 Z2872 120),Z6678,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z380,(R (R Z4170 u14 14) u78 78),Z380,Z380⟩,⟨Z1384,(R (R Z5178 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2204,Z5976,Z2204,Z2204⟩,⟨Z3041,(R Z7044 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4755 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1528 93),(R Z5358 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6210,Z2435,Z2435⟩,⟨Z3319,Z7315,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7606,(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R Z4901 u60 60),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1827 44),Z5593,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2678 u84 84),Z6494,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R (R (R Z5124 u14 14) u60 60) u78 78),Z1254,Z1254⟩,⟨Z2035,Z5773,Z2035,Z2035⟩,⟨Z2893,Z6795,Z2893,Z2893⟩⟩,⟨⟨Z398,Z4232,Z398,Z398⟩,⟨Z1410,Z5217,Z1410,Z1410⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z6036,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨Z3087,(R Z7107 u24 24),Z3087,Z3087⟩⟩,⟨⟨Z750,Z4775,Z750,Z750⟩,⟨(R u93 Z1580 93),(R Z5383 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6256,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3384,(R Z7362 u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R (R Z7654 u24 24) u99 99),(R u65 Z65 65)⟩,⟨Z1124,(R (R Z5071 u14 14) u78 78),Z1124,Z1124⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5635 u60 60),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2769,Z6538,Z2769,Z2769⟩⟩,⟨⟨Z296,(R (R Z4123 u14 14) u78 78),Z296,Z296⟩,⟨Z1323,(R (R Z5141 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u120 Z2075 120),(R Z5815 u60 60),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2982,Z6833,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z500 76),Z4314,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1461 u84 84),Z5271,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2324 109),Z6114,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),(R Z7179 u99 99),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4811,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5409 u60 60) u84 84),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2527 49),Z6362,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3467,(R Z7504 u24 24),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,Z7709,(R u1 Z102 1)⟩,⟨Z1147,(R (R Z5089 u14 14) u78 78),Z1147,Z1147⟩,⟨Z1945,Z5691,Z1945,Z1945⟩,⟨(R Z2809 u56 56),(R Z6592 u99 99),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z332,(R (R Z4149 u14 14) u78 78),Z332,Z332⟩,⟨Z1354,(R (R Z5159 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2170,Z5855,Z2170,Z2170⟩,⟨Z2999,(R Z6947 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z544 76),Z4561,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1492 93),(R Z5311 u60 60),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2381 u78 78),Z6154,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u128 (R u120 Z3295 120) 128),(R Z7235 u24 24),(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨Z936,Z4840,Z936,Z936⟩,⟨Z1730,(R Z5470 u60 60),Z1730,Z1730⟩,⟨Z2574,Z6410,Z2574,Z2574⟩,⟨Z3536,(R Z7534 u99 99),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7579 u99 99),(R u1 Z12 1)⟩,⟨Z998,Z4875,Z998,Z998⟩,⟨Z1787,Z5549,Z1787,Z1787⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6462 u24 24),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z167 u12 12),Z3866,Z7846,(R Z167 u12 12)⟩,⟨Z1198,(R (R Z5110 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1989,Z5754,Z1989,Z1989⟩,⟨(R u120 Z2876 120),Z6683,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u80 Z384 80),(R (R (R Z4179 u14 14) u60 60) u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1391,(R (R (R Z5184 u14 14) u60 60) u78 78),Z1391,Z1391⟩,⟨(R (R Z2236 u99 99) u108 108),Z5988,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3045,Z7082,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4759 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1552 u78 78),(R Z5366 u84 84),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2476 80),Z6220,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3328,(R Z7320 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7625,(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1832 44),Z5610,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2720 113),Z6502,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R (R Z3978 u14 14) u78 78),Z247,Z247⟩,⟨(R u93 Z1281 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,(R Z5780 u60 60),Z2045,Z2045⟩,⟨(R u113 Z2933 113),(R Z6806 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4264 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z5230,Z1414,Z1414⟩,⟨(R u45 Z2312 45),Z6058,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3096 128),(R Z7128 u99 99),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z776,(R Z4781 u60 60),Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6272,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3395,Z7385,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R Z7661 u24 24),(R u65 Z69 65)⟩,⟨Z1133,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1133,Z1133⟩,⟨(R Z1870 u108 108),Z5645,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2774 120),Z6550,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z300,(R (R Z4130 u14 14) u78 78),Z300,Z300⟩,⟨Z1335,(R (R Z5146 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u109 Z2115 109),(R (R Z5825 u60 60) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2986,Z6842,Z2986,Z2986⟩⟩,⟨⟨Z512,Z4381,Z512,Z512⟩,⟨(R u29 Z1474 29),(R Z5282 u60 60),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R Z6122 u24 24),Z2329,Z2329⟩,⟨Z3209,(R Z7203 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z894,(R Z4823 u60 60),Z894,Z894⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5416 u60 60) u84 84),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2531 49),Z6378,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,(R Z7510 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R Z7733 u99 99),(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),(R (R Z5093 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1961,(R Z5709 u103 103),Z1961,Z1961⟩,⟨(R u120 Z2815 120),Z6610,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4153 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1358,(R (R Z5164 u14 14) u78 78),Z1358,Z1358⟩,⟨(R Z2184 u108 108),Z5862,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3017,Z6953,Z3017,Z3017⟩⟩,⟨⟨(R u76 Z548 76),Z4596,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1496 93),(R Z5329 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z6178,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3300 128),(R Z7257 u99 99),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z959,Z4844,Z959,Z959⟩,⟨Z1736,Z5501,Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z6420,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3564,Z7540,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7585,(R u65 Z20 65)⟩,⟨Z1005,(R Z4881 u103 103),Z1005,Z1005⟩,⟨Z1819,(R (R Z5563 u60 60) u103 103),Z1819,Z1819⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6474 u24 24),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z185 76),Z3875,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1230,(R (R Z5115 u14 14) u78 78),Z1230,Z1230⟩,⟨Z1999,(R Z5761 u103 103),Z1999,Z1999⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6717,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z389,(R (R Z4184 u14 14) u78 78),Z389,Z389⟩,⟨Z1400,(R (R (R Z5191 u14 14) u60 60) u78 78),Z1400,Z1400⟩,⟨(R (R Z2240 u99 99) u108 108),Z6000,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3049,(R Z7086 u99 99),Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4763 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2492 49),Z6240,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3341,Z7327,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R Z7637 u24 24),(R u1 Z41 1)⟩,⟨Z1102,(R (R Z5062 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u44 Z1836 44),Z5616,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2743,Z6514,Z2743,Z2743⟩⟩,⟨⟨Z277,Z3998,Z277,Z277⟩,⟨(R u93 Z1293 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2054 u56 56),(R (R Z5793 u60 60) u103 103),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2946,Z6815,Z2946,Z2946⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4276 u84 84),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5252,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2316 109),Z6072,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7140 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4787 u84 84),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1595 93),(R Z5397 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),Z6288,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3417,(R Z7492 u99 99),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7688 u99 99),Z88⟩,⟨Z1138,(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z6564,Z2778,Z2778⟩⟩,⟨⟨Z310,(R (R Z4138 u14 14) u78 78),Z310,Z310⟩,⟨Z1343,(R (R Z5150 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2133,(R Z5831 u103 103),Z2133,Z2133⟩,⟨Z2991,Z6869,Z2991,Z2991⟩⟩,⟨⟨(R Z534 u12 12),Z4444,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5289 u60 60) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6132,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),Z7207,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z927,Z4827,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5433,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6386,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3501,Z7517,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R Z7738 u99 99),(R u65 Z128 65)⟩,⟨Z1177,(R (R Z5097 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1967,(R Z5717 u103 103),Z1967,Z1967⟩,⟨(R u120 Z2822 120),Z6624,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1368,(R (R (R (R Z5169 u14 14) u60 60) u78 78) u103 103),Z1368,Z1368⟩,⟨(R Z2188 u108 108),Z5890,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3029,(R Z6974 u24 24),Z3029,Z3029⟩⟩,⟨⟨Z556,(R (R Z4639 u60 60) u103 103),Z556,Z556⟩,⟨Z1500,(R Z5339 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z6186 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R u120 Z3304 120) 128),Z7285,(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨Z980,Z4852,Z980,Z980⟩,⟨Z1753,Z5516,Z1753,Z1753⟩,⟨(R u49 Z2588 49),Z6432,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3581,Z7552,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7600 u99 99),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z4888,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1823 44),Z5580,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2662,(R Z6482 u24 24),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1241,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1241,Z1241⟩,⟨Z2030,(R Z5767 u103 103),Z2030,Z2030⟩,⟨(R u128 (R u120 Z2884 120) 128),Z6737,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R u80 Z393 80),Z4202,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1406,(R (R Z5200 u84 84) u103 103),Z1406,Z1406⟩,⟨(R u44 Z2253 44),Z6016,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3080,Z7093,Z3080,Z3080⟩⟩,⟨⟨(R Z745 u16 16),(R Z4768 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5379 u60 60) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),(R Z6248 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3359,(R Z7341 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,(R (R Z7643 u24 24) u99 99),(R u1 Z45 1)⟩,⟨(R Z1118 u24 24),(R (R Z5066 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1857,(R Z5626 u103 103),Z1857,Z1857⟩,⟨(R Z2757 u56 56),Z6524,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z289,(R Z4018 u103 103),Z289,Z289⟩,⟨Z1309,(R (R Z5137 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2069,Z5802,Z2069,Z2069⟩,⟨(R Z2970 u60 60),(R Z6821 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4288 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1445 76),Z5263,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2320 109),Z6088,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7165,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4794 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5403 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6354 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,Z7498,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z7699 u99 99),(R u1 Z92 1)⟩,⟨Z1143,(R (R (R (R Z5085 u14 14) u60 60) u78 78) u84 84),Z1143,Z1143⟩,⟨Z1936,Z5667,Z1936,Z1936⟩,⟨Z2787,(R Z6580 u99 99),Z2787,Z2787⟩⟩,⟨⟨Z321,(R (R Z4144 u14 14) u78 78),Z321,Z321⟩,⟨Z1350,(R (R Z5155 u14 14) u78 78),Z1350,Z1350⟩,⟨(R u44 Z2150 44),(R Z5844 u60 60),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2995,(R Z6889 u24 24),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z539 76),Z4512,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1488 93),Z5302,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6140,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,Z7221,Z3263,Z3263⟩⟩,⟨⟨(R Z931 u84 84),(R Z4835 u60 60),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5449,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6402 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3512,(R Z7522 u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z148,Z3843,(R Z7770 u99 99),Z148⟩,⟨Z1184,(R (R Z5102 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1973,(R Z5731 u103 103),Z1973,Z1973⟩,⟨(R u120 Z2867 120),Z6664,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z360,(R (R Z4165 u14 14) u78 78),Z360,Z360⟩,⟨Z1380,(R (R Z5173 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u44 Z2194 44),Z5960,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3034,(R Z7003 u99 99),Z3034,Z3034⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4751 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1505 29),(R Z5347 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6196,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 (R u120 Z3310 120) 128),Z7310,(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4860 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1758,Z5527,Z1758,Z1758⟩,⟨(R u113 Z2602 113),Z6444,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3591,Z7558,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R Z7572 u24 24),(R u1 Z9 1)⟩,⟨Z992,Z4866,Z992,Z992⟩,⟨Z1763,Z5545,Z1763,Z1763⟩,⟨(R u113 Z2616 113),(R Z6456 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z164,Z3855,Z7810,Z164⟩,⟨Z1195,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1195,Z1195⟩,⟨Z1983,(R Z5750 u60 60),Z1983,Z1983⟩,⟨(R u120 Z2873 120),Z6680,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4171 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1385,(R (R (R Z5180 u14 14) u60 60) u78 78),Z1385,Z1385⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨Z3042,Z7047,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4756 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5360 u60 60) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u44 Z2440 44),Z6212,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3320,Z7316,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,Z7618,(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z4902 u60 60),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z6496,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),(R (R Z5125 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2037,Z5774,Z2037,Z2037⟩,⟨(R u49 Z2895 49),Z6798,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z399 80),Z4252,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1411,Z5220,Z1411,Z1411⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z6048,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R u128 Z3089 128),(R (R Z7109 u24 24) u99 99),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4776 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1581 93),(R Z5385 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R Z6257 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,(R Z7364 u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R (R Z7655 u24 24) u99 99),(R u65 Z66 65)⟩,⟨Z1127,(R (R Z5072 u14 14) u78 78),Z1127,Z1127⟩,⟨(R Z1867 u99 99),Z5637,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2770,Z6540,Z2770,Z2770⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4124 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1327,(R (R Z5142 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2078 u103 103),Z5816,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2983,Z6834,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z501 76),Z4316,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1468 29),Z5272,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6115,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),Z7182,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4814,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5410 u84 84),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2528 49),Z6364,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3488,(R Z7506 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3797,Z7718,(R u1 Z103 1)⟩,⟨Z1148,(R (R Z5090 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1946,Z5700,Z1946,Z1946⟩,⟨(R Z2810 u56 56),(R Z6596 u99 99),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z340,(R (R Z4150 u14 14) u78 78),Z340,Z340⟩,⟨Z1355,(R (R Z5160 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2179,Z5856,Z2179,Z2179⟩,⟨Z3011,Z6948,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z545 76),Z4565,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1493 93),(R Z5317 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6156,Z2382,Z2382⟩,⟨(R u128 Z3297 128),(R Z7239 u99 99),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z941,(R Z4841 u103 103),Z941,Z941⟩,⟨Z1733,Z5471,Z1733,Z1733⟩,⟨Z2575,Z6412,Z2575,Z2575⟩,⟨Z3538,(R Z7535 u99 99),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z7580,(R u1 Z15 1)⟩,⟨Z999,(R Z4876 u103 103),Z999,Z999⟩,⟨Z1788,Z5554,Z1788,Z1788⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6464 u24 24),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z172 76),Z3868,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1199,(R (R (R Z5112 u14 14) u60 60) u78 78),Z1199,Z1199⟩,⟨Z1994,Z5755,Z1994,Z1994⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6684,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z385,(R (R (R Z4180 u14 14) u60 60) u78 78),Z385,Z385⟩,⟨Z1394,(R (R Z5185 u14 14) u78 78),Z1394,Z1394⟩,⟨(R (R Z2237 u99 99) u108 108),Z5990,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3046,(R Z7083 u24 24),Z3046,Z3046⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z4760 u14 14) u78 78) u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1553,(R Z5367 u84 84),Z1553,Z1553⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6224,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3335,Z7321,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R Z7633 u24 24),(R u1 Z38 1)⟩,⟨(R u93 Z1088 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1833 44),Z5611,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2731,Z6504,Z2731,Z2731⟩⟩,⟨⟨Z263,(R (R Z3979 u14 14) u78 78),Z263,Z263⟩,⟨(R u93 Z1286 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2048,Z5781,Z2048,Z2048⟩,⟨(R u113 Z2934 113),Z6807,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4266 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1415,(R Z5232 u60 60),Z1415,Z1415⟩,⟨(R u109 Z2313 109),Z6060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3102 u108 108),Z7131,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4782,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z6274,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3397,Z7390,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R Z7662 u24 24),(R u65 Z70 65)⟩,⟨Z1134,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1134,Z1134⟩,⟨Z1871,Z5646,Z1871,Z1871⟩,⟨(R u120 Z2775 120),Z6552,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z302,(R (R Z4134 u14 14) u78 78),Z302,Z302⟩,⟨Z1337,(R (R Z5147 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u109 Z2116 109),(R Z5826 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2987,(R Z6848 u99 99),Z2987,Z2987⟩⟩,⟨⟨Z524,Z4401,Z524,Z524⟩,⟨(R u29 Z1475 29),Z5283,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2330 45),(R Z6124 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,Z7204,Z3211,Z3211⟩⟩,⟨⟨Z906,Z4824,Z906,Z906⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5417 u84 84),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2532 49),Z6380,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3496,(R Z7513 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R Z7735 u99 99),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1962,Z5710,Z1962,Z1962⟩,⟨(R u120 Z2817 120),Z6612,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4156 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1359,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1359,Z1359⟩,⟨(R Z2185 u108 108),(R Z5866 u60 60),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,Z6955,Z3018,Z3018⟩⟩,⟨⟨Z550,(R Z4625 u103 103),Z550,Z550⟩,⟨(R u93 Z1497 93),(R Z5330 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6180,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R u120 Z3301 120) 128),(R Z7259 u99 99),(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨Z960,(R Z4846 u60 60),Z960,Z960⟩,⟨Z1749,Z5502,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6426,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3566,Z7541,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R Z7588 u99 99),(R u65 Z21 65)⟩,⟨Z1009,(R Z4882 u103 103),Z1009,Z1009⟩,⟨(R u44 Z1820 44),(R Z5565 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6476 u24 24),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z190 u84 84),Z3876,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u120 Z1231 120),(R (R Z5116 u14 14) u78 78),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2001,(R Z5762 u103 103),Z2001,Z2001⟩,⟨(R u128 (R u120 Z2881 120) 128),(R Z6719 u24 24),(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4186 u14 14) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1401,(R (R Z5192 u14 14) u78 78),Z1401,Z1401⟩,⟨(R Z2241 u99 99),Z6008,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3050,Z7087,Z3050,Z3050⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4765 u14 14) u60 60) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5375 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2493 49),Z6242,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3351,(R Z7332 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3727,(R Z7638 u24 24),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z5063 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1837,Z5620,Z1837,Z1837⟩,⟨Z2751,Z6516,Z2751,Z2751⟩⟩,⟨⟨Z283,Z4010,Z283,Z283⟩,⟨(R u93 Z1299 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2055 u56 56),(R Z5795 u103 103),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2953,(R Z6818 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4280 u84 84),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5255 u60 60),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2317 109),Z6080,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7141 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4788 u84 84),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1606,(R (R Z5400 u60 60) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6349,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3422,Z7493,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,Z7689,(R u1 Z89 1)⟩,⟨Z1139,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z5662,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R Z6570 u99 99),Z2779,Z2779⟩⟩,⟨⟨Z314,(R (R Z4140 u14 14) u78 78),Z314,Z314⟩,⟨Z1344,(R (R Z5151 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2136,(R (R Z5835 u60 60) u103 103),Z2136,Z2136⟩,⟨Z2992,Z6871,Z2992,Z2992⟩⟩,⟨⟨(R Z536 u12 12),Z4462,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),(R Z5291 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),(R Z6134 u99 99),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3235 u64 64),Z7209,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z928,Z4828,Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6388,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3503,Z7518,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3823,Z7742,(R Z139 u99 99)⟩,⟨Z1179,(R (R (R Z5099 u14 14) u60 60) u78 78),Z1179,Z1179⟩,⟨Z1969,Z5720,Z1969,Z1969⟩,⟨Z2828,Z6654,Z2828,Z2828⟩⟩,⟨⟨Z353,(R (R (R Z4160 u14 14) u78 78) u103 103),Z353,Z353⟩,⟨Z1369,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1369,Z1369⟩,⟨Z2189,(R Z5907 u24 24),Z2189,Z2189⟩,⟨Z3031,(R Z6992 u99 99),Z3031,Z3031⟩⟩,⟨⟨Z557,Z4649,Z557,Z557⟩,⟨(R u29 Z1501 29),(R Z5342 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2396 45),(R Z6188 u24 24),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 (R u120 Z3305 120) 128),Z7307,(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨Z981,(R Z4856 u60 60),Z981,Z981⟩,⟨Z1754,Z5521,Z1754,Z1754⟩,⟨(R u49 Z2589 49),Z6434,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3582,Z7554,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R Z7601 u99 99),(R u65 Z26 65)⟩,⟨(R u29 Z1050 29),(R Z4891 u60 60),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1824,(R Z5585 u60 60),Z1824,Z1824⟩,⟨(R u120 Z2665 120),(R Z6484 u24 24),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u120 Z1243 120),(R (R Z5120 u14 14) u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2031,Z5768,Z2031,Z2031⟩,⟨(R u120 Z2885 120),Z6742,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u80 Z394 80),Z4216,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1407,(R Z5203 u84 84),Z1407,Z1407⟩,⟨(R (R u44 Z2263 44) u60 60),Z6020,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3082,Z7096,Z3082,Z3082⟩⟩,⟨⟨(R Z746 u16 16),Z4771,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5380 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2498 49),Z6250,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3373,(R Z7344 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7644 u24 24),(R u65 Z62 65)⟩,⟨(R Z1119 u24 24),(R (R Z5067 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,(R Z5627 u103 103),Z1860,Z1860⟩,⟨(R u120 Z2763 120),Z6528,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z292,(R Z4020 u103 103),Z292,Z292⟩,⟨Z1316,(R (R Z5138 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u120 Z2070 120),(R Z5804 u60 60),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2975,(R Z6823 u24 24),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z489 76),(R Z4289 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1449 76),(R Z5265 u60 60),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2321 109),Z6092,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z7174,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4796 u60 60) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5405 u60 60) u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6356 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R Z7501 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,(R Z7700 u99 99),(R u1 Z99 1)⟩,⟨Z1144,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1144,Z1144⟩,⟨Z1937,(R Z5669 u60 60),Z1937,Z1937⟩,⟨Z2801,(R Z6582 u99 99),Z2801,Z2801⟩⟩,⟨⟨Z322,(R (R Z4146 u14 14) u78 78),Z322,Z322⟩,⟨Z1351,(R (R Z5156 u14 14) u78 78),Z1351,Z1351⟩,⟨(R u44 Z2151 44),(R Z5851 u60 60),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2996,Z6903,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z541 76),Z4553,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1489 93),Z5305,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6148,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3291 128),Z7224,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R Z932 u84 84),Z4836,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z6404 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3528,Z7523,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z154,Z3845,(R Z7771 u99 99),Z154⟩,⟨Z1186,(R (R Z5103 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1974,(R Z5735 u60 60),Z1974,Z1974⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6668,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z366,(R (R Z4166 u14 14) u78 78),Z366,Z366⟩,⟨Z1381,(R (R (R Z5175 u14 14) u60 60) u78 78),Z1381,Z1381⟩,⟨(R u44 Z2197 44),Z5964,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3035,Z7010,Z3035,Z3035⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1507 29),(R (R Z5349 u60 60) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),(R Z6198 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3313 128),(R Z7311 u99 99),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨(R Z985 u84 84),Z4861,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1759,Z5531,Z1759,Z1759⟩,⟨(R u113 Z2603 113),(R Z6449 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,Z7559,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30905 ok30905)
