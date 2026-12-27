import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31867 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1134990677302861848) (lf 138002669551686) (lf 286725)) (node (lf 3288637449) (lf 1144031961552699459) (lf 972886382303821862) (lf 3288637449)) (node (lf 65426780905495) (lf 1144001175227039774) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547861) (lf 8855446067257749012544) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268778629) (lf 107212987547678) (lf 8707601867903835865096) (lf 10268778629)) (node (lf 1482805) (lf 9371729699350954491928) (lf 1107999870696734788) (lf 1482805)) (node (lf 14832803997) (lf 1008900880974053420) (lf 14832803997) (lf 14832803997)) (node (lf 8523620417) (lf 85221278965768) (lf 8523620417) (lf 8523620417))) (node (node (lf 117110136283269) (lf 98966985834548) (lf 6125057700878335901710) (lf 117110136283269)) (node (lf 4094009373) (lf 7895918118056491204636) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 9298113871936450363438) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 138002669092878) (lf 3244337) (lf 3244337))) (node (node (lf 12684861581) (lf 1135012670153392192) (lf 936849887629606934) (lf 12684861581)) (node (lf 57729259987013) (lf 9298113862040845713436) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 622664) (lf 1957999) (lf 1957999)) (node (lf 3342691) (lf 891803996086911014) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1597587) (lf 10940022812) (lf 130855843618926) (lf 1597587)) (node (lf 1417261) (lf 1144052852273938499) (lf 114362363183152) (lf 1417261)) (node (lf 9076770979996205891734) (lf 9298239963929923944478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 1135039055815114824) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11611119757) (lf 783720896249823267) (lf 7231952413996934955016) (lf 11611119757)) (node (lf 134702322458773) (lf 116558433779736) (lf 130856380924014) (lf 134702322458773)) (node (lf 15101321375) (lf 9371909854331165917228) (lf 15101321375) (lf 15101321375)) (node (lf 3482023) (lf 1130504670667014152) (lf 3482023) (lf 3482023))) (node (node (lf 711652314142883974) (lf 1144013272338382900) (lf 6051207677487115059220) (lf 711652314142883974)) (node (lf 8523358271) (lf 8855220867485170778140) (lf 8523358271) (lf 8523358271)) (node (lf 6912794663) (lf 138550545711156) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 1044920335634071572) (lf 3547567) (lf 3547567))) (node (node (lf 1581215) (lf 138551552344136) (lf 936839992964333604) (lf 1581215)) (node (lf 100344827939107644646129676) (lf 7822194193255813709854) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1144046262788374758) (lf 15033172046) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3211639) (lf 138001057775664) (lf 3211639) (lf 3211639)))) (node (node (node (lf 11074117765) (lf 963856087936163868) (lf 1130534363923857512) (lf 11074117765)) (node (lf 1062944631225090188) (lf 6346391613663047041048) (lf 129756868476976) (lf 1062944631225090188)) (node (lf 1007699) (lf 7896017206044386557996) (lf 1007699) (lf 1007699)) (node (lf 135255501242552) (lf 1135030259721961548) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1171597) (lf 963864884029186092) (lf 1098992667415445512) (lf 1171597)) (node (lf 516157) (lf 1134990677303164952) (lf 516157) (lf 516157)) (node (lf 843811) (lf 116559910174766) (lf 843811) (lf 843811)) (node (lf 3424537) (lf 1130537656016338952) (lf 3424537) (lf 3424537))) (node (node (lf 12416393367) (lf 14362894422) (lf 936839991890591764) (lf 12416393367)) (node (lf 106115624304824) (lf 116558702215196) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449976939) (lf 963869282075770932) (lf 7449976939) (lf 7449976939)) (node (lf 3391821) (lf 114359612391446) (lf 3391821) (lf 3391821))) (node (node (lf 1351843) (lf 116561319460942) (lf 8707691955289546227748) (lf 1351843)) (node (lf 16309199059) (lf 810734799445983262) (lf 16309199059) (lf 16309199059)) (node (lf 7584161841) (lf 138554572243056) (lf 7584161841) (lf 7584161841)) (node (lf 131954482479139) (lf 134150821412912) (lf 131954482479139) (lf 131954482479139)))) (node (node (node (lf 9597689991) (lf 878296495940796446) (lf 6124985639985762959368) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 774702704026288152) (lf 972886383511781432) (lf 8781505959233624260750)) (node (lf 9224371956932425629850) (lf 864785691555921964) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054572732) (lf 1144046255204073550) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161207443) (lf 954870335063883822) (lf 747674507178983436) (lf 14161207443)) (node (lf 2056383) (lf 9298113859841822457880) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 954858784151896110) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 138002669076492) (lf 3260709) (lf 3260709))) (node (node (lf 1269787) (lf 107215269232704) (lf 118761215655956) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 954848888547246108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016382146554406048989228) (lf 9298122882434240004148) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359067) (lf 891802896575283236) (lf 3359067) (lf 3359067))) (node (node (lf 95668720124038) (lf 1080980469741125716) (lf 1098997067341004836) (lf 95668720124038)) (node (lf 121510599237829) (lf 139648580960286) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880243) (lf 1144019866924712000) (lf 16577880243) (lf 16577880243)) (node (lf 864774695835664408) (lf 891820486613844036) (lf 864774695835664408) (lf 864774695835664408))))) (node (node (node (node (lf 1138821) (lf 1144003925751349272) (lf 1130531063107223622) (lf 1138821)) (node (lf 7046733833) (lf 1080987068958376032) (lf 1044953871946678310) (lf 7046733833)) (node (lf 12618104422856248573974) (lf 1080950779504345118) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664330421) (lf 9372026958916594040896) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11476770955) (lf 963857187447791646) (lf 936839991085285384) (lf 11476770955)) (node (lf 31339638464533) (lf 810731500911099928) (lf 1098997069488488516) (lf 31339638464533)) (node (lf 6510338135) (lf 963864884029276204) (lf 6510338135) (lf 6510338135)) (node (lf 7584096321) (lf 1130481580922486792) (lf 7584096321) (lf 7584096321))) (node (node (lf 7822230218758660702340) (lf 954862087988478004) (lf 8560027918612425900046) (lf 7822230218758660702340)) (node (lf 12953559213) (lf 9371657643955939688476) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 9298167915131978907694) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 698140415546802196) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 1144019866924638272) (lf 972885281718435862) (lf 1302559)) (node (lf 1477220814650114056) (lf 9371909845535072895004) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 62129856700463) (lf 15033172040) (lf 62129856700463) (lf 62129856700463)) (node (lf 3391851) (lf 118758397141030) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 864776894858919964) (lf 138005085552756) (lf 1409359877)) (node (lf 59926403915789) (lf 6420169582758764707864) (lf 1071964470836232240) (lf 59926403915789)) (node (lf 14564384981) (lf 7084333445201925619756) (lf 14564384981) (lf 14564384981)) (node (lf 16577896665) (lf 131948912164940) (lf 16577896665) (lf 16577896665))) (node (node (lf 43432789794827) (lf 878300894926897196) (lf 8560117987306438590472) (lf 43432789794827)) (node (lf 9002839869819446395028) (lf 138548666662936) (lf 1099005866386817128) (lf 9002839869819446395028)) (node (lf 1144037465621446814) (lf 9372026947921477763116) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211529) (lf 1130512367248523272) (lf 3211529) (lf 3211529))) (node (node (lf 963857191877664902) (lf 12886237248) (lf 7231799298206673846292) (lf 963857191877664902)) (node (lf 12953575599) (lf 7084360458003596869660) (lf 12953575599) (lf 12953575599)) (node (lf 15638257831) (lf 864790089736650804) (lf 15638257831) (lf 15638257831)) (node (lf 3260741) (lf 1130534358286712852) (lf 3260741) (lf 3260741))) (node (node (lf 1581213) (lf 116553870311491) (lf 882795691481890852) (lf 1581213)) (node (lf 61028197523471) (lf 9297933719155262193694) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788341934) (lf 117661971955796) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3187075) (lf 108862053597232) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 1080953531236483100) (lf 1071986464089030764) (lf 13221798021)) (node (lf 1433647) (lf 7084261376612771282968) (lf 1071984262045827120) (lf 1433647)) (node (lf 1810635) (lf 9371756731943835041836) (lf 1810635) (lf 1810635)) (node (lf 1007723) (lf 1144052852273938508) (lf 1007723) (lf 1007723))) (node (node (lf 1712271) (lf 1080971124496269356) (lf 1098997065461956616) (lf 1712271)) (node (lf 516139) (lf 963853888912982040) (lf 516139) (lf 516139)) (node (lf 106994141370981130044981282) (lf 138550143057966) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 1130481581190922252) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007063) (lf 16107462768) (lf 114359141793812) (lf 119309428007063)) (node (lf 680003) (lf 138548935098396) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1144013269854945332) (lf 15906726091) (lf 15906726091)) (node (lf 3408207) (lf 1130531059885998102) (lf 3408207) (lf 3408207))) (node (node (lf 1351717) (lf 123151745400899) (lf 9002893903664964468772) (lf 1351717)) (node (lf 1744981) (lf 8855247890182446678046) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 954868679756546112) (lf 132507057856721) (lf 132507057856721)) (node (lf 734173610880778264) (lf 1130511270958104632) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 10134610055) (lf 878300893987373086) (lf 6051207670890045292552) (lf 10134610055)) (node (lf 4362477615) (lf 9297933715856727310360) (lf 1062968271664152632) (lf 4362477615)) (node (lf 8389402717) (lf 8265006130714777223212) (lf 8389402717) (lf 8389402717)) (node (lf 8523800687) (lf 9298167936022699835476) (lf 8523800687) (lf 8523800687))) (node (node (lf 29139004465171) (lf 1080959575597277230) (lf 114358604922892) (lf 29139004465171)) (node (lf 1400987) (lf 9371909843336049639448) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 954858784151928878) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 1130533258238197772) (lf 3211559) (lf 3211559))) (node (node (lf 1302683) (lf 107215269249088) (lf 1071975468502990868) (lf 1302683)) (node (lf 1026937276495052932) (lf 954848888547278876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057873069) (lf 9298239976024551850036) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539291) (lf 1130531060825522212) (lf 3539291) (lf 3539291))) (node (node (lf 1035923583015338118) (lf 1135023662652096579) (lf 891803990382477350) (lf 1035923583015338118)) (node (lf 134705007206597) (lf 7822284265248361283614) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 1080969471202017344) (lf 68727329169461) (lf 68727329169461)) (node (lf 89620398833688) (lf 118760410406980) (lf 89620398833688) (lf 89620398833688))))) (node (node (node (node (lf 1138823) (lf 711654507528044572) (lf 1130537660177088582) (lf 1138823)) (node (lf 7046897673) (lf 1144037459110920259) (lf 1108004266729979942) (lf 7046897673)) (node (lf 135804250415255) (lf 8855392005370522796062) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798732086116386390102) (lf 131948912164936) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 24740957888523) (lf 1080953531370700830) (lf 882780298319101960) (lf 24740957888523)) (node (lf 93089501971846011145191444) (lf 8264952076524132401176) (lf 1062963874557165638) (lf 93089501971846011145191444)) (node (lf 6376054863) (lf 1144008871808450604) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 1130485978969063432) (lf 3195139) (lf 3195139))) (node (node (lf 17044108140563) (lf 963877534721294388) (lf 8560036925811680657422) (lf 17044108140563)) (node (lf 12685058205) (lf 774704902915325980) (lf 12685058205) (lf 12685058205)) (node (lf 9003074085041038983332) (lf 105565196386356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391803) (lf 882786895388696596) (lf 3391803) (lf 3391803))) (node (node (lf 10551960982613777399822) (lf 13086851144) (lf 9076680872263355498518) (lf 10551960982613777399822)) (node (lf 128656485138570) (lf 9298239962830412316700) (lf 128656485138570) (lf 128656485138570)) (node (lf 69826438094895) (lf 14227767372) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309933) (lf 1062940781927301158) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4630618117) (lf 85767007789084) (lf 138004280311912) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 702645109585575960) (lf 1062958370958917680) (lf 90673421238059478307651596)) (node (lf 123709622493337) (lf 8264925065921484406828) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577667257) (lf 1008922871206674508) (lf 16577667257) (lf 16577667257))) (node (node (lf 9961593105863866925062) (lf 107213927022636) (lf 8707745983091911983112) (lf 9961593105863866925062)) (node (lf 4362543157) (lf 864774696573861912) (lf 1099009164921700462) (lf 4362543157)) (node (lf 15101321425) (lf 7896017207143898185774) (lf 15101321425) (lf 15101321425)) (node (lf 3244301) (lf 138003205914632) (lf 3244301) (lf 3244301))) (node (node (lf 31337759301641) (lf 622659) (lf 8707538824106122330132) (lf 31337759301641)) (node (lf 17114325167) (lf 7896017197248293535772) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 8855301945472603127860) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 747682760361295894) (lf 3211591) (lf 3211591))) (node (node (lf 1843353) (lf 123156241842252) (lf 1044925280483147812) (lf 1843353)) (node (lf 100949364644899552838074382) (lf 7084333437505344225310) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211053) (lf 139652204838996) (lf 7584211053) (lf 7584211053)) (node (lf 3441021) (lf 14496784432) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1543577607) (lf 1134992876326379548) (lf 630578717843881992) (lf 1543577607)) (node (lf 61026049777679) (lf 7895918115857467949080) (lf 1099008059235991600) (lf 61026049777679)) (node (lf 1827019) (lf 11543363628) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 1144030862041055310) (lf 2056427) (lf 2056427))) (node (node (lf 1712265) (lf 1144008874291871788) (lf 5534689831825006821388) (lf 1712265)) (node (lf 1564861) (lf 954846689524039704) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 864786791201767470) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 1130493675819008012) (lf 3359007) (lf 3359007))) (node (node (lf 101715094446217) (lf 16912449603) (lf 936849887495389204) (lf 101715094446217)) (node (lf 1728707) (lf 864776895597117468) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1135006070466002996) (lf 1941613) (lf 1941613)) (node (lf 3391829) (lf 1098963531296833558) (lf 3391829) (lf 3391829))) (node (node (lf 125906229502117) (lf 138546787237955) (lf 118761215787044) (lf 125906229502117)) (node (lf 12544308438262509879364) (lf 10603790366) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507124957392) (lf 1135012667535720512) (lf 132507124957392) (lf 132507124957392)) (node (lf 774702703288090648) (lf 138002669436984) (lf 774702703288090648) (lf 774702703288090648)))) (node (node (node (lf 13355901063) (lf 864780749256523806) (lf 936831194992132104) (lf 13355901063)) (node (lf 62126769446957) (lf 7084333434206809341976) (lf 936857587298123844) (lf 62126769446957)) (node (lf 6241820701) (lf 94563100852268) (lf 6241820701) (lf 6241820701)) (node (lf 1148555360443547838) (lf 9372081013107238862932) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 46732801155093) (lf 1144009973803499566) (lf 8707754992490189996044) (lf 46732801155093)) (node (lf 1548349) (lf 9372026936926361485336) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1144009971320061998) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 698140415144149006) (lf 3375405) (lf 3375405))) (node (node (lf 33537050976269) (lf 963875884313002048) (lf 972867689532129302) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 1144000075715411996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091565) (lf 12885524544) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440993) (lf 1130534359360454692) (lf 3440993) (lf 3440993))) (node (node (lf 7046750245) (lf 1144030866671910996) (lf 7231952430489609371686) (lf 7046750245)) (node (lf 8117540287063797563540) (lf 9298023791147809767454) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 112434676543674628493180980) (lf 8265096213702441074752) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 107212584894488) (lf 1130531062973005892) (lf 107212584894488) (lf 107212584894488))))) (node (node (node (node (lf 1204363) (lf 783712101566103580) (lf 127557308735592) (lf 1204363)) (node (lf 15772000427) (lf 1144046257687216240) (lf 118759604289584) (lf 15772000427)) (node (lf 135804116066455) (lf 8855401012569777553438) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 1008923970718318664) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887797112474035109892) (lf 1135014319085289502) (lf 1044909887320358920) (lf 9887797112474035109892)) (node (lf 103916265447573) (lf 105563317338136) (lf 1044953874094161990) (lf 103916265447573)) (node (lf 6375989279) (lf 9371900847131911159852) (lf 6375989279) (lf 6375989279)) (node (lf 3293443) (lf 1130494775062216712) (lf 3293443) (lf 3293443))) (node (node (lf 118207768879251) (lf 1080962874132160564) (lf 118761215606798) (lf 118207768879251)) (node (lf 16980091037) (lf 95667980976156) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 116560312827956) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 114359612375060) (lf 3350935) (lf 3350935))) (node (node (lf 12953313437) (lf 116561319460936) (lf 1044949472826425366) (lf 12953313437)) (node (lf 12249124504285601153092) (lf 6641602572536254922782) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507192058031) (lf 16912449612) (lf 132507192058031) (lf 132507192058031)) (node (lf 3195253) (lf 1130537658029604902) (lf 3195253) (lf 3195253)))) (node (node (node (lf 10000343173) (lf 954852741669879836) (lf 138005219836022) (lf 10000343173)) (node (lf 130303739125901) (lf 8264843990133075312664) (lf 127557308317744) (lf 130303739125901)) (node (lf 761939) (lf 98967589650476) (lf 761939) (lf 761939)) (node (lf 15638143161) (lf 1008923970718318668) (lf 15638143161) (lf 15638143161))) (node (node (lf 11745222791) (lf 94568939372588) (lf 118761215557640) (lf 11745222791)) (node (lf 12953526453) (lf 8855301930079440338968) (lf 1071986468182671468) (lf 12953526453)) (node (lf 1013431976714764496) (lf 105564793733166) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293455) (lf 1130533257969762312) (lf 3293455) (lf 3293455))) (node (node (lf 1261038683667218452) (lf 14227767363) (lf 936838892378947604) (lf 1261038683667218452)) (node (lf 4362543153) (lf 105563585773596) (lf 4362543153) (lf 4362543153)) (node (lf 13282160193960349040712) (lf 1080962874132201524) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342663) (lf 1130504671606538262) (lf 3342663) (lf 3342663))) (node (node (lf 303139) (lf 138551552344140) (lf 1107975676205858852) (lf 303139)) (node (lf 5839167571) (lf 9297942726354516951070) (lf 5839167571) (lf 5839167571)) (node (lf 7584210993) (lf 139652339056726) (lf 7584210993) (lf 7584210993)) (node (lf 3359103) (lf 129752774836272) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2617368583) (lf 1144000075715338268) (lf 639585917098639368) (lf 2617368583)) (node (lf 1071961176664260774) (lf 6641602569237720039448) (lf 972885284000137272) (lf 1071961176664260774)) (node (lf 2056403) (lf 131952938975276) (lf 2056403) (lf 2056403)) (node (lf 139104664527069) (lf 1080987063388209230) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10134659219) (lf 864786796906020910) (lf 6789140486433576091660) (lf 10134659219)) (node (lf 2056381) (lf 1143997876692172824) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 8855301942174068244526) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 828747552983023628) (lf 3490079) (lf 3490079))) (node (node (lf 14563877001) (lf 17047249022) (lf 936856484565254164) (lf 14563877001)) (node (lf 46734412128261) (lf 8855301932278463594524) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129722466349) (lf 9298113875234985246772) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359063) (lf 90170355744804) (lf 3359063) (lf 3359063))) (node (node (lf 1026919682161262724) (lf 963886879429279828) (lf 1107999868549251108) (lf 1026919682161262724)) (node (lf 12544308438262509764628) (lf 117658348077086) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896691) (lf 963875879145537600) (lf 16577896691) (lf 16577896691)) (node (lf 10939990040) (lf 1071957876786708536) (lf 10939990040) (lf 10939990040)))) (node (node (node (lf 1677795335) (lf 107212987498526) (lf 6789140484234552836104) (lf 1677795335)) (node (lf 7717953587) (lf 7895990173451506008088) (lf 1044949475913433156) (lf 7717953587)) (node (lf 15101305045) (lf 1144008871808401452) (lf 15101305045) (lf 15101305045)) (node (lf 8523849825) (lf 9298240000213807661152) (lf 8523849825) (lf 8523849825))) (node (node (lf 83418980840614172431630340) (lf 13087703092) (lf 1044953870201847820) (lf 83418980840614172431630340)) (node (lf 8389140541) (lf 6641539521041959993372) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 1080959575597367342) (lf 7852564517) (lf 7852564517)) (node (lf 3506479) (lf 85221681004558) (lf 3506479) (lf 3506479))) (node (node (lf 10478164998020038606860) (lf 1008911876090257472) (lf 882787994900496406) (lf 10478164998020038606860)) (node (lf 117661100425350) (lf 1144000075715428380) (lf 117661100425350) (lf 117661100425350)) (node (lf 1080994218402152620) (lf 123158187999296) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3162467) (lf 137999849750566) (lf 3162467) (lf 3162467))) (node (node (lf 3825524745) (lf 1135024764781297750) (lf 7305793449980110340134) (lf 3825524745)) (node (lf 9003002018649834291348) (lf 963857187447865374) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664576181) (lf 8265105220901695832128) (lf 139104664576181) (lf 139104664576181)) (node (lf 963853888912908312) (lf 1098986071620747332) (lf 963853888912908312) (lf 963853888912908312)))))) (node (node (node (node (node (lf 286727) (lf 1134996726496591896) (lf 118760544624710) (lf 286727)) (node (lf 7046832165) (lf 1144031966183538774) (lf 118761215803430) (lf 7046832165)) (node (lf 12618104422856248672326) (lf 954849988058923038) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443547829) (lf 9298167925027583557696) (lf 16443547829) (lf 16443547829))) (node (node (lf 83572078723204) (lf 954852741804097566) (lf 747672308155727880) (lf 83572078723204)) (node (lf 31339638579237) (lf 98966247473176) (lf 1044953873959944260) (lf 31339638579237)) (node (lf 16980353181) (lf 1080958476085723180) (lf 16980353181) (lf 16980353181)) (node (lf 8389533793) (lf 108862054031430) (lf 8389533793) (lf 8389533793))) (node (node (lf 6641530511650192507012) (lf 107214463893556) (lf 738668407435853838) (lf 6641530511650192507012)) (node (lf 8389107757) (lf 8264852999531353325596) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 9371900848231422787630) (lf 15638241445) (lf 15638241445)) (node (lf 3309873) (lf 1044920335231418382) (lf 3309873) (lf 3309873))) (node (node (lf 14832345229) (lf 1135012667535679552) (lf 972878684648570902) (lf 14832345229)) (node (lf 40136939708425) (lf 9371900838335818137628) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929871) (lf 639048) (lf 62129856929871) (lf 62129856929871)) (node (lf 3178857) (lf 1130512369261789222) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7158066364012550996100) (lf 10469531676) (lf 130855843356782) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1144052856904466556) (lf 118760409694256) (lf 26941055082509)) (node (lf 9076798002144061472918) (lf 9372026940224896368670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323415) (lf 1144046255204073544) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 774704907278172292) (lf 783720904101576748) (lf 7305739390291907379208) (lf 774704907278172292)) (node (lf 6936804533563976614036) (lf 117657945423896) (lf 135254427435126) (lf 6936804533563976614036)) (node (lf 17114587351) (lf 9298167914032467279916) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 882790748243132424) (lf 3514795) (lf 3514795))) (node (node (lf 7895918115861830975622) (lf 1144013269854871604) (lf 6124994653782087483412) (lf 7895918115861830975622)) (node (lf 4228243487) (lf 9297942725255005323292) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 139650057355316) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 1130531059751780372) (lf 3178821) (lf 3178821))) (node (node (lf 1843359) (lf 139651063988296) (lf 972868789983297572) (lf 1843359)) (node (lf 12249124504285601103884) (lf 7895981169550786134046) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9372026984762366017710) (lf 16107044942) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3252619) (lf 107762541953072) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 963877533110681628) (lf 1130537662458789992) (lf 13221601413)) (node (lf 1062952877763674252) (lf 6420178589958019465240) (lf 130856380121136) (lf 1062952877763674252)) (node (lf 104576584825608356753915930) (lf 8264952087519248678956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134155989614776) (lf 1144037459110920268) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14026924173) (lf 963877534184423468) (lf 1044953869933412360) (lf 14026924173)) (node (lf 499755) (lf 1143997876692123672) (lf 499755) (lf 499755)) (node (lf 876611) (lf 117659421818926) (lf 876611) (lf 876611)) (node (lf 3490073) (lf 1107970729612066824) (lf 3490073) (lf 3490073))) (node (node (lf 14563877015) (lf 15033720928) (lf 972868788909555732) (lf 14563877015)) (node (lf 565315) (lf 117658213859356) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 1008905279020564532) (lf 7315742795) (lf 7315742795)) (node (lf 3440973) (lf 138002669158422) (lf 3440973) (lf 3440973))) (node (node (lf 1368227) (lf 117653516173379) (lf 936856485638996004) (lf 1368227)) (node (lf 16309215443) (lf 810734799580200990) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 139654083887216) (lf 132507192107241) (lf 132507192107241)) (node (lf 734172511369134104) (lf 135250333057072) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 10134560903) (lf 783713199668355102) (lf 6789068426640514777096) (lf 10134560903)) (node (lf 3288719405) (lf 7822194189957278826520) (lf 8560181064089500958776) (lf 3288719405)) (node (lf 1810525) (lf 864785691690139692) (lf 1810525) (lf 1810525)) (node (lf 1139548160517701820) (lf 1144052852273938510) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7748434236364146507923) (lf 1008901980485435427) (lf 828739301008605196) (lf 7748434236364146507923)) (node (lf 1466539) (lf 9371900836136794882072) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 1080959575597318190) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 118757658820620) (lf 3309861) (lf 3309861))) (node (node (lf 237595) (lf 105558351282211) (lf 1044949472692207636) (lf 237595)) (node (lf 125358554259650) (lf 1008892084880998428) (lf 125358554259650) (lf 125358554259650)) (node (lf 110016824881924623630434348) (lf 9371909858729212428340) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3391835) (lf 1130512369127571492) (lf 3391835) (lf 3391835))) (node (node (lf 126455515504802) (lf 1080980466318344259) (lf 1108004266595762212) (lf 126455515504802)) (node (lf 134704738771141) (lf 864777994706092062) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 954868679756595264) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 878307490654584856) (lf 1130512371275055172) (lf 878307490654584856) (lf 878307490654584856))))) (node (node (node (node (lf 1204357) (lf 1143997876692082712) (lf 1062958374113345606) (lf 1204357)) (node (lf 3825606665) (lf 1135030262339436640) (lf 1062968270456193062) (lf 3825606665)) (node (lf 135804250415315) (lf 1134993975838097438) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298262528114529304756) (lf 9372081002112122585152) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 13624254603) (lf 963877533244899358) (lf 972868788104249352) (lf 13624254603)) (node (lf 64325255864357) (lf 810731501045317656) (lf 8781713136357328388164) (lf 64325255864357)) (node (lf 6510338127) (lf 1008900880974069804) (lf 6510338127) (lf 6510338127)) (node (lf 1729450434148171840) (lf 698139315229851656) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 7822230220957683957892) (lf 954862082686738484) (lf 747675606690611214) (lf 7822230220957683957892)) (node (lf 12953559197) (lf 6420241642551826022428) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 9371954891426951331886) (lf 16443547845) (lf 16443547845)) (node (lf 3506485) (lf 675621316220600340) (lf 3506485) (lf 3506485))) (node (node (lf 34636696838159) (lf 1144021520621748288) (lf 8707745990788493377558) (lf 34636696838159)) (node (lf 1663051) (lf 8855446047466539712540) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 16107044936) (lf 69826438324303) (lf 69826438324303)) (node (lf 3178861) (lf 138003206160422) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483101701) (lf 878307490923020316) (lf 135253890130038) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 6641530511643681980440) (lf 114362497417264) (lf 90671650296583557193433100)) (node (lf 15101272279) (lf 783720898263105580) (lf 15101272279) (lf 15101272279)) (node (lf 16577896633) (lf 138546787237964) (lf 16577896633) (lf 16577896633))) (node (node (lf 43432789794823) (lf 864785697394393132) (lf 8707691939896383438856) (lf 43432789794823)) (node (lf 9002857884217955877012) (lf 139648178307096) (lf 1108013065641574504) (lf 9002857884217955877012)) (node (lf 1843297) (lf 9372080991117006307372) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 114359612276744) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 12885450816) (lf 936831195797438484) (lf 1253401)) (node (lf 12953575583) (lf 810733699665920028) (lf 12953575583) (lf 12953575583)) (node (lf 16577847527) (lf 7822284277342989189172) (lf 16577847527) (lf 16577847527)) (node (lf 3293509) (lf 1098963531162615828) (lf 3293509) (lf 3293509))) (node (node (lf 1843357) (lf 116561319460940) (lf 891802890870849572) (lf 1843357)) (node (lf 12322920488879339946054) (lf 9371720695450234617886) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1144045712696983726) (lf 123159530176596) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3219847) (lf 138001997414448) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 1080949679992627228) (lf 1130534364192292972) (lf 7231862348606289805445)) (node (lf 26941189316623) (lf 711652309108768792) (lf 1099005860212703280) (lf 26941189316623)) (node (lf 2056413) (lf 105564659515436) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 1008922871206674510) (lf 2072827) (lf 2072827))) (node (node (lf 1155209) (lf 1135001675037114412) (lf 9003056017858387312648) (lf 1155209)) (node (lf 1007679) (lf 1080947480969445400) (lf 1007679) (lf 1007679)) (node (lf 1892581) (lf 139649654702126) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 698139315498287116) (lf 3473693) (lf 3473693))) (node (node (lf 10268876937) (lf 16107044931) (lf 118757188304916) (lf 10268876937)) (node (lf 1614019) (lf 139648446742556) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 963869282075787316) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 1062934734277804054) (lf 3457359) (lf 3457359))) (node (node (lf 3557138469) (lf 131948912164931) (lf 936857585150640164) (lf 3557138469)) (node (lf 64327135158341) (lf 9297969747952281223198) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507124990184) (lf 963875879145504832) (lf 132507124990184) (lf 132507124990184)) (node (lf 711652308504789016) (lf 891813891691561016) (lf 711652308504789016) (lf 711652308504789016)))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 6124994647185017716744) (lf 11208351879)) (node (lf 62126769446959) (lf 9371720692151699734552) (lf 1071975470918910008) (lf 62126769446959)) (node (lf 6510321693) (lf 8855301941074556616748) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 9371954912317672259668) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 46731190509587) (lf 1135002774548742190) (lf 118756651433996) (lf 46731190509587)) (node (lf 2056363) (lf 9298167903037351002136) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 1008901980485681198) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 1130534357749841932) (lf 3227943) (lf 3227943))) (node (node (lf 1269907) (lf 954868685058244672) (lf 738672805482364950) (lf 1269907)) (node (lf 1630279) (lf 1008892084881031196) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 9372026952319524274228) (lf 139104127639725) (lf 139104127639725)) (node (lf 3318163) (lf 1062939682415673380) (lf 3318163) (lf 3318163))) (node (node (lf 3288653861) (lf 1135023667417153620) (lf 114360349753382) (lf 3288653861)) (node (lf 121510330671253) (lf 7896071241543333707806) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781798484) (lf 1135012667535769664) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 83567984533528) (lf 118760410144836) (lf 83567984533528) (lf 83567984533528))))) (node (node (node (node (lf 1204359) (lf 774708756574732316) (lf 1130538759688732742) (lf 1204359)) (node (lf 3154485291) (lf 1135039058432458864) (lf 882806686598234160) (lf 3154485291)) (node (lf 135804116164807) (lf 9298113863140357341214) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684411689229664342) (lf 139646433083464) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 42333143932939) (lf 1080950779504255006) (lf 891787497708060680) (lf 42333143932939)) (node (lf 93091568025198314593222676) (lf 8855247886883911794712) (lf 1071971073811923014) (lf 93091568025198314593222676)) (node (lf 8523604055) (lf 7896161321232462676012) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 738675560167014408) (lf 3219847) (lf 3219847))) (node (node (lf 17044108140551) (lf 1008905279020367907) (lf 114358739140622) (lf 17044108140551)) (node (lf 16980091061) (lf 7895981168451274506268) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 12080185396) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 882790749048438804) (lf 3473723) (lf 3473723))) (node (node (lf 86441664369572064459407374) (lf 10939383880) (lf 936857584211116054) (lf 86441664369572064459407374)) (node (lf 42336231399437) (lf 9372026939125384740892) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735787) (lf 14362001484) (lf 140203907735787) (lf 140203907735787)) (node (lf 3342701) (lf 1071947981182058534) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630683653) (lf 107212853313564) (lf 138004548747372) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 702645109854011416) (lf 1071965570347876400) (lf 90673421238057828838834188)) (node (lf 14564368537) (lf 8855220876281263800364) (lf 14564368537) (lf 14564368537)) (node (lf 16443580633) (lf 1080980466318344268) (lf 16443580633) (lf 16443580633))) (node (node (lf 9961593105864873598982) (lf 94563100622883) (lf 9002893888271801679880) (lf 9961593105864873598982)) (node (lf 35737953542169) (lf 7822284261949826400280) (lf 1108016364176457838) (lf 35737953542169)) (node (lf 15101305049) (lf 8264952088618760306734) (lf 15101305049) (lf 15101305049)) (node (lf 3293453) (lf 1044920334828765192) (lf 3293453) (lf 3293453))) (node (node (lf 31337759285257) (lf 1335374) (lf 8781325800401094754324) (lf 31337759285257)) (node (lf 17114325151) (lf 8264952078723155656732) (lf 17114325151) (lf 17114325151)) (node (lf 16577781927) (lf 9298023803242437673012) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 1130494776001740822) (lf 3227975) (lf 3227975))) (node (node (lf 15101075609) (lf 123151745384515) (lf 1062939679261065252) (lf 15101075609)) (node (lf 16175079633) (lf 783713201815928862) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946225) (lf 123159664394326) (lf 62129856946225) (lf 62129856946225)) (node (lf 3473789) (lf 16846094384) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2617319431) (lf 1135014318951071772) (lf 8707493781512778776584) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 9297870665461944008728) (lf 1108015258624950320) (lf 91277957943850287122169870)) (node (lf 2056415) (lf 116559775957036) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 1008923970718318670) (lf 2072701) (lf 2072701))) (node (node (lf 114358739894408) (lf 1144008871808360492) (lf 936830095748923404) (lf 114358739894408)) (node (lf 1548467) (lf 963853888912998424) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 7822284274044454305838) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 747682759690207244) (lf 3408159) (lf 3408159))) (node (node (lf 119307280490633) (lf 16913031292) (lf 972878684514353172) (lf 119307280490633)) (node (lf 1613893) (lf 7822284264148849655836) (lf 1613893) (lf 1613893)) (node (lf 68726792478797) (lf 1144013269854961716) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424597) (lf 1130538756467507222) (lf 3424597) (lf 3424597))) (node (node (lf 810742502000967812) (lf 138551552344142) (lf 1044949473765949476) (lf 810742502000967812)) (node (lf 12544200348022960848916) (lf 10603823134) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132506990739664) (lf 1144019866924679232) (lf 132506990739664) (lf 132506990739664)) (node (lf 878296495538143256) (lf 1044936279022436408) (lf 878296495538143256) (lf 878296495538143256)))) (node (node (node (lf 13356032135) (lf 864777994370547742) (lf 972859992011096072) (lf 13356032135)) (node (lf 7583834161) (lf 783709903146827800) (lf 972886384317087812) (lf 7583834161)) (node (lf 8389369933) (lf 1008900880974020652) (lf 8389369933) (lf 8389369933)) (node (lf 1148555359906676926) (lf 9298239994716249522262) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 29139004465157) (lf 1144009971319988270) (lf 118761215590412) (lf 29139004465157)) (node (lf 4362575925) (lf 9372080980121890029592) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 954858784151945262) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 738675560569667598) (lf 3391789) (lf 3391789))) (node (node (lf 51129237020685) (lf 963875879145463872) (lf 6789149499130388987926) (lf 51129237020685)) (node (lf 98531217821735768159698950) (lf 963856087936253980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590573) (lf 12885540928) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473761) (lf 1107975678689460260) (lf 3473761) (lf 3473761))) (node (node (lf 3825606695) (lf 1008923970718318659) (lf 936849888703348774) (lf 3825606695)) (node (lf 9003002018649834406036) (lf 9371810767442782191646) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549875) (lf 8855392024062220468288) (lf 16980549875) (lf 16980549875)) (node (lf 954852741401444376) (lf 1062957274601717828) (lf 954852741401444376) (lf 954852741401444376))))) (node (node (node (node (lf 1335435) (lf 810737553593761820) (lf 138004280246376) (lf 1335435)) (node (lf 11745452171) (lf 1144046255204073539) (lf 1044936275599491120) (lf 11745452171)) (node (lf 9076798002144061571270) (lf 9371909846634584522782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 1135024762163740744) (lf 17114783975) (lf 17114783975))) (node (node (lf 9887797121270128132100) (lf 1144003926154002462) (lf 1062924286098276360) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 10201137176) (lf 1062968272603676742) (lf 101716973625493)) (node (lf 8523603999) (lf 8265105209906579554348) (lf 8523603999) (lf 8523603999)) (node (lf 3318163) (lf 85221278351368) (lf 3318163) (lf 3318163))) (node (node (lf 118207768879239) (lf 1135006073083625524) (lf 1044949472289554446) (lf 118207768879239)) (node (lf 1564735) (lf 7084333436405832597532) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 117659824472116) (lf 7986864231) (lf 7986864231)) (node (lf 3375425) (lf 138002669142036) (lf 3375425) (lf 3375425))) (node (node (lf 15100797085) (lf 117658683621448) (lf 1062963871335940118) (lf 15100797085)) (node (lf 12249052438445024641036) (lf 94568603549726) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203907735727) (lf 17046683724) (lf 140203907735727) (lf 140203907735727)) (node (lf 3228021) (lf 1107976778201088038) (lf 3228021) (lf 3228021)))) (node (node (node (lf 11074084997) (lf 954848888547205148) (lf 1062977065811017832) (lf 11074084997)) (node (lf 130303739076749) (lf 8855139800492854706200) (lf 129756331606064) (lf 130303739076749)) (node (lf 761931) (lf 7084360466799689891884) (lf 761931) (lf 761931)) (node (lf 135256306680024) (lf 1080981565829988428) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 11745353871) (lf 107213927071788) (lf 1044949471886901256) (lf 11745353871)) (node (lf 12416622745) (lf 9298023787849274884120) (lf 1108015265201700972) (lf 12416622745)) (node (lf 876645) (lf 11677532206) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 1071941932593037320) (lf 3277077) (lf 3277077))) (node (node (lf 1261038683667202056) (lf 14228676692) (lf 972867689397911572) (lf 1261038683667202056)) (node (lf 11806208975238779568176) (lf 10469572636) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175145191) (lf 1135006070465953844) (lf 16175145191) (lf 16175145191)) (node (lf 3457353) (lf 882790749182656534) (lf 3457353) (lf 3457353))) (node (node (lf 319523) (lf 139648916504652) (lf 936849888569131044) (lf 319523)) (node (lf 7718215763) (lf 9371729702649489375262) (lf 7718215763) (lf 7718215763)) (node (lf 7584194665) (lf 131956428636256) (lf 7584194665) (lf 7584194665)) (node (lf 3383707) (lf 138004547862576) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 1144021518205829148) (lf 7231763262812585050120) (lf 4764852231)) (node (lf 1071952929991475342) (lf 94568200896536) (lf 8560172056890246201400) (lf 1071952929991475342)) (node (lf 1728667) (lf 138550008840236) (lf 1728667) (lf 1728667)) (node (lf 139104664527037) (lf 1135030259721961550) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12013707411) (lf 864786790463569966) (lf 7305649320498383061004) (lf 12013707411)) (node (lf 1564851) (lf 7896161310237346398232) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 9298023799943902789678) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 882790748511567884) (lf 3522847) (lf 3522847))) (node (node (lf 14564139161) (lf 105564055601216) (lf 972885281584218132) (lf 14564139161)) (node (lf 97926681115943860034904130) (lf 9298023790048298139676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68726792233005) (lf 9371900851529957670964) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408215) (lf 137999715532836) (lf 3408215) (lf 3408215))) (node (node (lf 8412526040113556504708) (lf 963886874261880899) (lf 1044953871812460580) (lf 8412526040113556504708)) (node (lf 119311307530437) (lf 123155906297886) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 1008911876090331200) (lf 16443662547) (lf 16443662547)) (node (lf 10201096216) (lf 1107986673805738040) (lf 10201096216) (lf 10201096216)))) (node (node (node (lf 4899151881) (lf 86866519416862) (lf 936838891573641224) (lf 4899151881)) (node (lf 12148170899) (lf 8264925054926368129048) (lf 1062963874422947908) (lf 12148170899)) (node (lf 16980386013) (lf 94563235102764) (lf 16980386013) (lf 16980386013)) (node (lf 8523849793) (lf 9372026976508780085344) (lf 8523849793) (lf 8523849793))) (node (node (lf 99516071190675) (lf 864790095440904244) (lf 1062968268711362572) (lf 99516071190675)) (node (lf 4094074925) (lf 86871887822876) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 1144009971320078382) (lf 6778560549) (lf 6778560549)) (node (lf 3522863) (lf 137998239137806) (lf 3522863) (lf 3522863))) (node (node (lf 85837127663780156267462668) (lf 1080969474624847936) (lf 114359276011542) (lf 85837127663780156267462668)) (node (lf 126457193447558) (lf 7896161312436369653788) (lf 126457193447558) (lf 126457193447558)) (node (lf 1135039063399415980) (lf 131954281152576) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3195235) (lf 828753601303609382) (lf 3195235) (lf 3195235))) (node (node (lf 7046897703) (lf 1135024762163740739) (lf 936856485773213734) (lf 7046897703)) (node (lf 1761367) (lf 1008893184392658974) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 8855401031261475225664) (lf 16980549861) (lf 16980549861)) (node (lf 1080953530968047640) (lf 1130537660042870852) (lf 1080953530968047640) (lf 1080953530968047640)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1134990677303123992) (lf 138003206422598) (lf 77978150488493595035746308)) (node (lf 3825508361) (lf 1080987066810892384) (lf 1044949473900167206) (lf 3825508361)) (node (lf 12617996332616565440534) (lf 963857187447881758) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443416757) (lf 9371954901322555981888) (lf 16443416757) (lf 16443416757))) (node (node (lf 1006739467) (lf 954849988058832926) (lf 6789149491433807593480) (lf 1006739467)) (node (lf 31339638579221) (lf 7084360455804573614104) (lf 1062968272469459012) (lf 31339638579221)) (node (lf 1135030266232471708) (lf 1135001672419475500) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389533761) (lf 698134917183275016) (lf 8389533761) (lf 8389533761))) (node (node (lf 7822122132367603810436) (lf 107214463926324) (lf 936838891976294414) (lf 7822122132367603810436)) (node (lf 8389107741) (lf 8855148809891132719132) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 8265105211006091182126) (lf 16443613413) (lf 16443613413)) (node (lf 3326257) (lf 1071941932995690510) (lf 3326257) (lf 3326257))) (node (node (lf 103914386137229) (lf 1135014321366990912) (lf 7305793441184017317910) (lf 103914386137229)) (node (lf 57729259986953) (lf 8855401011470265925660) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 14227767368) (lf 69826572574799) (lf 69826572574799)) (node (lf 3211625) (lf 114360350629926) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1089541) (lf 13087506460) (lf 138004682899566) (lf 1089541)) (node (lf 59926672416805) (lf 5829873772398985314328) (lf 1044942872669356080) (lf 59926672416805)) (node (lf 9076798001593970114710) (lf 9372080983420424912926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365782) (lf 1144052852273938504) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1171471) (lf 878297596391964716) (lf 936849886690082824) (lf 1171471)) (node (lf 9002857885867424759972) (lf 123155503644696) (lf 1062977069367787624) (lf 9002857885867424759972)) (node (lf 14967038111) (lf 9371954890327439704108) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 1130511267736879112) (lf 3547567) (lf 3547567))) (node (node (lf 963857191877664914) (lf 1144021519816441908) (lf 675621311187435540) (lf 963857191877664914)) (node (lf 8523341871) (lf 9371729701549977747484) (lf 8523341871) (lf 8523341871)) (node (lf 16577798375) (lf 864790089333997620) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 1062934734143586324) (lf 3195205) (lf 3195205))) (node (node (lf 1286297) (lf 13086867532) (lf 8560036937906308562980) (lf 1286297)) (node (lf 43435743043599) (lf 8264916051025648255006) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080995317913796782) (lf 16912449614) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3309943) (lf 138001863180336) (lf 3309943) (lf 3309943)))) (node (node (node (lf 11074183301) (lf 1008895937198424092) (lf 1108013062084804712) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 6641539518842936737816) (lf 134154915053616) (lf 8707709974640019669132)) (node (lf 1827037) (lf 8855247897879028072492) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 1135039055815114828) (lf 1024123) (lf 1024123))) (node (node (lf 1171593) (lf 1008900885470511148) (lf 1062968268442927112) (lf 1171593)) (node (lf 1007677) (lf 83568118824984) (lf 1007677) (lf 1007677)) (node (lf 942147) (lf 123156980039726) (lf 942147) (lf 942147)) (node (lf 3375389) (lf 1130538755527983112) (lf 3375389) (lf 3375389))) (node (node (lf 101715094462601) (lf 15033172035) (lf 828743699055116308) (lf 101715094462601)) (node (lf 581699) (lf 123155772080156) (lf 581699) (lf 581699)) (node (lf 109412288176133265261412394) (lf 1080962874132234292) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457357) (lf 138003206029334) (lf 3457357) (lf 3457357))) (node (node (lf 1400995) (lf 117660831105102) (lf 972885282657959972) (lf 1400995)) (node (lf 14430134419) (lf 7896017198347805163550) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 139654889193596) (lf 132507192107217) (lf 132507192107217)) (node (lf 702645109250031640) (lf 138005219033136) (lf 702645109250031640) (lf 702645109250031640)))) (node (node (node (lf 11208302727) (lf 783713201077731358) (lf 936830095480487944) (lf 11208302727)) (node (lf 35737416622125) (lf 7895981166252251250712) (lf 118761215950904) (lf 35737416622125)) (node (lf 6510321749) (lf 7822284272944942678060) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 8265105231896812109908) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1220629) (lf 1008901984982138926) (lf 882782497342357516) (lf 1220629)) (node (lf 1466523) (lf 8855401009271242670104) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 1135002771931070510) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 1044920335097200652) (lf 3326245) (lf 3326245))) (node (node (lf 253979) (lf 105564055650368) (lf 1062963871201722388) (lf 253979)) (node (lf 116561454579844) (lf 1080949679992668188) (lf 116561454579844) (lf 116561454579844)) (node (lf 110016824881924623227781164) (lf 9298167918430513791028) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3440987) (lf 118758262923300) (lf 3440987) (lf 3440987))) (node (node (lf 1035923583015338118) (lf 1080980471888609364) (lf 828753594659766310) (lf 1035923583015338118)) (node (lf 119311307415701) (lf 864777994974527518) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 963875879145553984) (lf 2007157) (lf 2007157)) (node (lf 89620398800920) (lf 114362363895876) (lf 89620398800920) (lf 89620398800920))))) (node (node (node (node (lf 1335429) (lf 1144021517937393688) (lf 1130533262130511942) (lf 1335429)) (node (lf 7046897713) (lf 1135030259721961539) (lf 1071975469710950438) (lf 7046897713)) (node (lf 135804250415303) (lf 1144001175227056158) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 131948912148552) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 1008895937332641822) (lf 8560036922513145774088) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 7822230218754297856024) (lf 118761216065606) (lf 64325255864341)) (node (lf 8523620447) (lf 1080958476085739564) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 1130484879457419272) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957885309060) (lf 963869287243235380) (lf 936839991487938574) (lf 7822230220957885309060)) (node (lf 16980123837) (lf 94568469331996) (lf 16980123837) (lf 16980123837)) (node (lf 16443547813) (lf 9298239972726016966702) (lf 16443547813) (lf 16443547813)) (node (lf 3522869) (lf 747682760227078164) (lf 3522869) (lf 3522869))) (node (node (lf 10551960965571011592206) (lf 5100863523) (lf 8781532967083465801750) (lf 10551960965571011592206)) (node (lf 5302231115) (lf 9298167905236374257692) (lf 5302231115) (lf 5302231115)) (node (lf 69826438324271) (lf 16912449608) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195245) (lf 1044926383417786406) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4630585349) (lf 89620667236380) (lf 138005219770486) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 85772107743256) (lf 118760543928368) (lf 90673421238059478307651620)) (node (lf 14564384921) (lf 783720898397323308) (lf 14564384921) (lf 14564384921)) (node (lf 16577798361) (lf 139646433083468) (lf 16577798361) (lf 16577798361))) (node (node (lf 43433863667727) (lf 878307491996762156) (lf 936856483759947784) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 864774696171208728) (lf 1071986467645800556) (lf 9002857885867424645268)) (node (lf 193520556818524) (lf 98967723868206) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178765) (lf 138002669043720) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 13087801408) (lf 972859992816402452) (lf 13745439023113)) (node (lf 17114341567) (lf 810733700068573212) (lf 17114341567) (lf 17114341567)) (node (lf 16040911047) (lf 7896071253637961613364) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 1130538756333289492) (lf 3342661) (lf 3342661))) (node (node (lf 15101075613) (lf 117653516156995) (lf 114360215535652) (lf 15101075613)) (node (lf 12322848423038629232654) (lf 6641611579735509680158) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974385) (lf 131955623329876) (lf 1974385) (lf 1974385)) (node (lf 3391869) (lf 13959913520) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1105927) (lf 1080971123422527516) (lf 1099008061853302892) (lf 1105927)) (node (lf 61026184060967) (lf 711652309242986520) (lf 1108013059601662000) (lf 61026184060967)) (node (lf 1810587) (lf 11543314476) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 1080980466318344270) (lf 2089211) (lf 2089211))) (node (node (lf 14026907785) (lf 1135001672419401772) (lf 9076861008551869251592) (lf 14026907785)) (node (lf 417835) (lf 1134990677303197720) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 864786790799114286) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 666609718919331852) (lf 3490077) (lf 3490077))) (node (node (lf 12416393365) (lf 16107724912) (lf 1098959680723877908) (lf 12416393365)) (node (lf 1630403) (lf 864776895194464284) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 1008905279020580916) (lf 16040943819) (lf 16040943819)) (node (lf 3539279) (lf 1071941933532561430) (lf 3539279) (lf 3539279))) (node (node (lf 88255274414894044026257412) (lf 138546787237923) (lf 972886382169604132) (lf 88255274414894044026257412)) (node (lf 46734814781461) (lf 9371756724247253647390) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 1008911876090298432) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 878288798956634136) (lf 1130512370469748792) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 675614714117668872) (lf 13355835527)) (node (lf 4362477613) (lf 6641611576436974796824) (lf 1098997068683182136) (lf 4362477613)) (node (lf 6241820749) (lf 9298023798844391161900) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678942) (lf 9298239993616737894484) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 29139004497941) (lf 1135002771931029550) (lf 8707691942095406694412) (lf 29139004497941)) (node (lf 2056347) (lf 9371954879332323426328) (lf 2056347) (lf 2056347)) (node (lf 7852597349) (lf 1080959575597350958) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 1098963530625744908) (lf 3309863) (lf 3309863))) (node (node (lf 1269899) (lf 954868679756505152) (lf 6789140491931134230550) (lf 1269899)) (node (lf 47834058006599) (lf 1080949679992700956) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091621) (lf 9372080995515052818484) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375457) (lf 1130533259848810532) (lf 3375457) (lf 3375457))) (node (node (lf 3825524773) (lf 1144030864524427348) (lf 118758396264486) (lf 3825524773)) (node (lf 134704470204565) (lf 8265006123018195828766) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781798452) (lf 1144019866924728384) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 107212584878104) (lf 138003206406212) (lf 107212584878104) (lf 107212584878104))))) (node (node (node (node (lf 1335431) (lf 774704902311346204) (lf 14497218715) (lf 1335431)) (node (lf 11745468587) (lf 1135039055815114819) (lf 891813885987192880) (lf 11745468587)) (node (lf 118211661586583) (lf 9371900839435329765406) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086116386390102) (lf 1080980466318344264) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 42334217805837) (lf 1134996726899245086) (lf 114358336487432) (lf 42334217805837)) (node (lf 101716973740197) (lf 9297969744653746339864) (lf 1098992671576195142) (lf 101716973740197)) (node (lf 6376054815) (lf 8265096202707324796972) (lf 6376054815) (lf 6376054815)) (node (lf 3227907) (lf 1130493675550572552) (lf 3227907) (lf 3227907))) (node (node (lf 47830836387863) (lf 1008905283517022260) (lf 118756785651726) (lf 47830836387863)) (node (lf 12684992669) (lf 8855211860285916020764) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 12080218164) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 891797948303196180) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140077751713934) (lf 13086867528) (lf 972886381230080022) (lf 8191210140077751713934)) (node (lf 51132458639373) (lf 9372080982320913285148) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192090799) (lf 15033172044) (lf 132507192090799) (lf 132507192090799)) (node (lf 3285391) (lf 1130534359494672422) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 85767142006812) (lf 138004682965102) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 702645109988229144) (lf 1098987168514752560) (lf 90673421238059478307602444)) (node (lf 15101272217) (lf 9297942734051098345516) (lf 15101272217) (lf 15101272217)) (node (lf 16443580601) (lf 1135023662652096588) (lf 16443580601) (lf 16443580601))) (node (node (lf 10671480971) (lf 94568939356204) (lf 936857583271591944) (lf 10671480971)) (node (lf 3825639449) (lf 7896071238244798824472) (lf 1062977069904658536) (lf 3825639449)) (node (lf 15101305041) (lf 8855247898978539700270) (lf 15101305041) (lf 15101305041)) (node (lf 3211535) (lf 1130531058946473992) (lf 3211535) (lf 3211535))) (node (node (lf 10330428896601853558792) (lf 639043) (lf 738671705970737172) (lf 10330428896601853558792)) (node (lf 1144019871287591070) (lf 9297969746852769595420) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15503777959) (lf 9371810779537410097204) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 85222217875478) (lf 3260743) (lf 3260743))) (node (node (lf 1843393) (lf 131948912148547) (lf 1071946878650023972) (lf 1843393)) (node (lf 16107962577) (lf 8264925058224903012382) (lf 16107962577) (lf 16107962577)) (node (lf 7584211049) (lf 131955757547606) (lf 7584211049) (lf 7584211049)) (node (lf 3506557) (lf 127553751547952) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4764803079) (lf 1144000075715076124) (lf 6051171642093026263048) (lf 4764803079)) (node (lf 131403384938639) (lf 9371657641756916432920) (lf 7305793459875714990136) (lf 131403384938639)) (node (lf 1826971) (lf 117659287601196) (lf 1826971) (lf 1826971)) (node (lf 8389566573) (lf 1080981565829988430) (lf 8389566573) (lf 8389566573))) (node (node (lf 1543675923) (lf 1144021519279570988) (lf 972858892767887372) (lf 1543675923)) (node (lf 1548459) (lf 1080947480969461784) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 7896071250339426730030) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 85221546786828) (lf 3440927) (lf 3440927))) (node (node (lf 119309428007061) (lf 17046986878) (lf 9002839851673342902292) (lf 119309428007061)) (node (lf 46734412161093) (lf 7896071240443822080028) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727060930637) (lf 7896161325630509187124) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473749) (lf 747687708499165220) (lf 3473749) (lf 3473749))) (node (node (lf 1026919682631049378) (lf 139646433083459) (lf 1071971071530221604) (lf 1026919682631049378)) (node (lf 12544308438262509879316) (lf 10603839518) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1990771) (lf 105558351380544) (lf 1990771) (lf 1990771)) (node (lf 810737553325326360) (lf 1130531062167699512) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 7305658333200028598407) (lf 878307491057238046) (lf 6125057697579801018376) (lf 7305658333200028598407)) (node (lf 11216124835161333678124) (lf 783709903281045528) (lf 8560181070686570725444) (lf 11216124835161333678124)) (node (lf 6241755165) (lf 1080958476085690412) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 9372026971011221946454) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 46731190509573) (lf 12080930868) (lf 1044949472155336716) (lf 46731190509573)) (node (lf 4362575917) (lf 6346391615862070296604) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 963865983540903982) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 747682759824424974) (lf 3457325) (lf 3457325))) (node (node (lf 10478164980977407000588) (lf 963877535526600768) (lf 972868789043773462) (lf 10478164980977407000588)) (node (lf 127008023044231) (lf 1008892084881047580) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135039063399416036) (lf 116561118134336) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3514795) (lf 1130538757407031332) (lf 3514795) (lf 3514795))) (node (node (lf 3288653833) (lf 1080981569252753494) (lf 972878685722312742) (lf 3288653833)) (node (lf 9002984002601856041108) (lf 86866653708318) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662549) (lf 9298113881832055013440) (lf 16443662549) (lf 16443662549)) (node (lf 954846689523949592) (lf 1130533261996294212) (lf 954846689523949592) (lf 954846689523949592))))) (node (node (node (node (lf 1597579) (lf 810733699330375708) (lf 129756331991148) (lf 1597579)) (node (lf 15772016811) (lf 1144046259834699888) (lf 1062950674377408560) (lf 15772016811)) (node (lf 8191327264458147414166) (lf 8855446048566051340318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 1144031961552699464) (lf 17114783959) (lf 17114783959))) (node (node (lf 11610988683) (lf 1144001175226966046) (lf 1071931485487235080) (lf 11610988683)) (node (lf 134702591025317) (lf 10201169944) (lf 127557846040680) (lf 134702591025317)) (node (lf 15101321431) (lf 8855401020266358947884) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 137997836484616) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532435) (lf 1135006070465912884) (lf 1071971070053826574) (lf 118208171532435)) (node (lf 4362592303) (lf 7895990175650529263644) (lf 4362592303) (lf 4362592303)) (node (lf 7449927751) (lf 123157382692916) (lf 7449927751) (lf 7449927751)) (node (lf 3408193) (lf 118757658886164) (lf 3408193) (lf 3408193))) (node (node (lf 1302681) (lf 117660831105096) (lf 747687701318516772) (lf 1302681)) (node (lf 12249124496039062568972) (lf 7084324430306089467934) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203773485231) (lf 14227767374) (lf 140203773485231) (lf 140203773485231)) (node (lf 3277173) (lf 1130538757541249062) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13221568645) (lf 954870333855924252) (lf 1130533264412213352) (lf 13221568645)) (node (lf 846771849111306380) (lf 9297861658262689251352) (lf 130855843250224) (lf 846771849111306380)) (node (lf 778323) (lf 810742496027377708) (lf 778323) (lf 778323)) (node (lf 135256306679992) (lf 1135024762163740748) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 783713206178758790) (lf 954857684640227372) (lf 1062963870396416008) (lf 783713206178758790)) (node (lf 12953526425) (lf 9371810764144247308312) (lf 8781713156148537688168) (lf 12953526425)) (node (lf 827459) (lf 11677564974) (lf 827459) (lf 827459)) (node (lf 3277079) (lf 1130534357481406472) (lf 3277079) (lf 3277079))) (node (node (lf 10268893333) (lf 14362632278) (lf 8707601874500905631764) (lf 10268893333)) (node (lf 12953575609) (lf 10469605404) (lf 12953575609) (lf 12953575609)) (node (lf 16175145189) (lf 1144013269854912564) (lf 16175145189) (lf 16175145189)) (node (lf 3162443) (lf 1130511268676403222) (lf 3162443) (lf 3162443))) (node (node (lf 352291) (lf 139646433067075) (lf 972878685588095012) (lf 352291)) (node (lf 5704933395) (lf 98966650126366) (lf 5704933395) (lf 5704933395)) (node (lf 62129722695729) (lf 138553498501216) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473791) (lf 130852286480432) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4764917767) (lf 774708756708950046) (lf 972855593964519432) (lf 4764917767)) (node (lf 1071961176664260750) (lf 7084324427007554584600) (lf 9002893914660080746552) (lf 1071961176664260750)) (node (lf 2056395) (lf 139649520484396) (lf 2056395) (lf 2056395)) (node (lf 1139548161054703836) (lf 1144037459110920270) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161191059) (lf 878307492130979886) (lf 972867688861040652) (lf 14161191059)) (node (lf 1564843) (lf 8265096191712208519192) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 9371810776238875213870) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 1130512367516958732) (lf 3178789) (lf 3178789))) (node (node (lf 119309428007049) (lf 107215269199936) (lf 936857584076898324) (lf 119309428007049)) (node (lf 97926681079912863791333380) (lf 9371810766343270563868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110016824881924623630630988) (lf 8265105214304626065460) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424599) (lf 828752501791981604) (lf 3424599) (lf 3424599))) (node (node (lf 1368103) (lf 963886881576763476) (lf 1062968270321975332) (lf 1368103)) (node (lf 134704470319301) (lf 131951999451166) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 1080969471202000960) (lf 16443662515) (lf 16443662515)) (node (lf 13087473688) (lf 891820483057057819) (lf 13087473688) (lf 13087473688)))) (node (node (node (lf 9740205143286557491204) (lf 107212987531294) (lf 972867688592605192) (lf 9740205143286557491204)) (node (lf 16308936883) (lf 8855220865286147522584) (lf 1071971073677705284) (lf 16308936883)) (node (lf 15101304989) (lf 954857684640301100) (lf 15101304989) (lf 15101304989)) (node (lf 8523751521) (lf 9372081019704308629600) (lf 8523751521) (lf 8523751521))) (node (node (lf 117110136316053) (lf 864790088998453300) (lf 8781713105571002810380) (lf 117110136316053)) (node (lf 4094074909) (lf 7084261378811794538524) (lf 4094074909) (lf 4094074909)) (node (lf 15906709733) (lf 8265096203806836424750) (lf 15906709733) (lf 15906709733)) (node (lf 3178801) (lf 882790748645785614) (lf 3178801) (lf 3178801))) (node (node (lf 10537312397) (lf 1080969471201927232) (lf 118757322522646) (lf 10537312397)) (node (lf 1035945575395639430) (lf 8265096193911231774748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930598572) (lf 138551351017536) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3260771) (lf 882796796832153638) (lf 3260771) (lf 3260771))) (node (node (lf 7046750217) (lf 1135024766928781398) (lf 972885282792177702) (lf 7046750217)) (node (lf 47834326425623) (lf 1080950779504328734) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549845) (lf 9298122889031309770816) (lf 16980549845) (lf 16980549845)) (node (lf 1080947480969371672) (lf 1130538759554515012) (lf 1080947480969371672) (lf 1080947480969371672)))))) (node (node (node (node (node (lf 1106053) (lf 1135014318682636312) (lf 1044943975603830854) (lf 1106053)) (node (lf 7046897701) (lf 1080987063388209219) (lf 1071971071664439334) (lf 7046897701)) (node (lf 12618104422856248672278) (lf 1008893184392675358) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461493) (lf 9298239982621621616704) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5033271307) (lf 954870333990141982) (lf 7231871349203642138632) (lf 5033271307)) (node (lf 64324987412517) (lf 810731500642664472) (lf 1071975471724216388) (lf 64324987412517)) (node (lf 1826911) (lf 1144008871808434220) (lf 1826911) (lf 1826911)) (node (lf 8389402689) (lf 698136016694919176) (lf 8389402689) (lf 8389402689))) (node (node (lf 7822230220957885309074) (lf 107214463942708) (lf 972867688995258382) (lf 7822230220957885309074)) (node (lf 12953559221) (lf 9297870667660967264284) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 8855401021365870575662) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 1130534357884059662) (lf 3391797) (lf 3391797))) (node (node (lf 8117414155484147122316) (lf 1144019869408149568) (lf 936856484699471894) (lf 8117414155484147122316)) (node (lf 57729259970569) (lf 9298122869240100470812) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574767) (lf 14362001480) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309929) (lf 138002669289510) (lf 3309929) (lf 3309929)))) (node (node (node (lf 872488965) (lf 864780749122306076) (lf 134154378502260) (lf 872488965)) (node (lf 59926672416781) (lf 6346382606463792283672) (lf 1062957271447273520) (lf 59926672416781)) (node (lf 123709622509781) (lf 95669054717996) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577896681) (lf 123151745400908) (lf 16577896681) (lf 16577896681))) (node (node (lf 25840603750411) (lf 810742501865848876) (lf 972878683709046792) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 131951596797976) (lf 1071984268622545000) (lf 9002857885867424759956)) (node (lf 17114587295) (lf 9298239971626505338924) (lf 17114587295) (lf 17114587295)) (node (lf 3178761) (lf 891797947497889800) (lf 3178761) (lf 3178761))) (node (node (lf 963853893275631750) (lf 12885426211) (lf 6789077440436839301140) (lf 963853893275631750)) (node (lf 8523341855) (lf 98966515908636) (lf 8523341855) (lf 8523341855)) (node (lf 15638257863) (lf 864790089602433076) (lf 15638257863) (lf 15638257863)) (node (lf 3227973) (lf 1071941933398343700) (lf 3227973) (lf 3227973))) (node (node (lf 15100780697) (lf 116559171977292) (lf 828752495148138532) (lf 15100780697)) (node (lf 52232104501263) (lf 8855211861385427648542) (lf 52232104501263) (lf 52232104501263)) (node (lf 1144046262788374702) (lf 17046683726) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3449251) (lf 108856349163547) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 1008892084880957468) (lf 1130538761970434152) (lf 13221666949)) (node (lf 1062952877763625100) (lf 86871619387416) (lf 1062977062656868400) (lf 1062952877763625100)) (node (lf 1810643) (lf 9297969755648862617644) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 1144046255204073548) (lf 1040507) (lf 1040507))) (node (node (lf 14026924169) (lf 1080958476085649452) (lf 1071975467697684488) (lf 14026924169)) (node (lf 516147) (lf 954846689524023320) (lf 516147) (lf 516147)) (node (lf 942115) (lf 131953073193006) (lf 942115) (lf 942115)) (node (lf 3391773) (lf 698136016963354636) (lf 3391773) (lf 3391773))) (node (node (lf 119307280507017) (lf 15033983072) (lf 882786895388868628) (lf 119307280507017)) (node (lf 614467) (lf 131951865233436) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 1135006070465986612) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 1044920335768289302) (lf 3359055) (lf 3359055))) (node (node (lf 1466531) (lf 123156241842254) (lf 8707745998485074772004) (lf 1466531)) (node (lf 8929188018558074372242) (lf 8264952079822667284510) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074449) (lf 105558217130048) (lf 132507192074449) (lf 132507192074449)) (node (lf 878287699444989976) (lf 882806692436803640) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 13355786375) (lf 810737553727979550) (lf 972858892499451912) (lf 13355786375)) (node (lf 62125695688749) (lf 8855211858086892765208) (lf 1044949475108126776) (lf 62125695688749)) (node (lf 6510321741) (lf 7896071249239915102252) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 9371909876321398472788) (lf 2089087) (lf 2089087))) (node (node (lf 15944596496403) (lf 1008901980485607470) (lf 891789696731316236) (lf 15944596496403)) (node (lf 2056371) (lf 9298122867041077215256) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 1144009971320029230) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 1062934733606715404) (lf 3162407) (lf 3162407))) (node (node (lf 1286299) (lf 105558351306816) (lf 1044953870738718740) (lf 1286299)) (node (lf 125357547602052) (lf 1144000075715379228) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104396091627) (lf 9371954894725486215220) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473755) (lf 1044925283906158628) (lf 3473755) (lf 3473755))) (node (node (lf 126455045701766) (lf 1135023665269669972) (lf 882796790993518630) (lf 126455045701766)) (node (lf 134704738771093) (lf 864777995108745246) (lf 134704738771093) (lf 134704738771093)) (node (lf 64329148440629) (lf 1008911876090347584) (lf 64329148440629) (lf 64329148440629)) (node (lf 107212584845336) (lf 138002669535300) (lf 107212584845336) (lf 107212584845336))))) (node (node (node (node (lf 1597573) (lf 734173611149213724) (lf 1130534361642156102) (lf 1597573)) (node (lf 7046832137) (lf 1144037461594194016) (lf 1098997067475222566) (lf 7046832137)) (node (lf 119311441649815) (lf 8265096195010743402526) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975260759) (lf 139646433067080) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1155085) (lf 1008893184392585246) (lf 828737101985349640) (lf 1155085)) (node (lf 64324987297813) (lf 7896017195049270280216) (lf 1044949476047650886) (lf 64324987297813)) (node (lf 6510338079) (lf 1135001672419491884) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 698140414741495816) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 963869282075697204) (lf 972868788506902542) (lf 1237015)) (node (lf 12685058221) (lf 7084324429206577840156) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 9372026949020989390894) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 85222083657748) (lf 3359035) (lf 3359035))) (node (node (lf 10551960982613777399830) (lf 10939367496) (lf 9002893895968383074326) (lf 10551960982613777399830)) (node (lf 99740291179273090748661770) (lf 9371954881531346681884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 17046683720) (lf 69826438291535) (lf 69826438291535)) (node (lf 3244397) (lf 1130531060959739942) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1409392645) (lf 107212853280796) (lf 127557845606504) (lf 1409392645)) (node (lf 90673421184014633310388236) (lf 7084252369413516525592) (lf 1044943972181000240) (lf 90673421184014633310388236)) (node (lf 15101272277) (lf 7895990184446622285868) (lf 15101272277) (lf 15101272277)) (node (lf 16577798329) (lf 963886874261880908) (lf 16577798329) (lf 16577798329))) (node (node (lf 9961448981879698046982) (lf 94568939323436) (lf 972885280778911752) (lf 9961448981879698046982)) (node (lf 1515577) (lf 864774696439644184) (lf 1108015264664830060) (lf 1515577)) (node (lf 15101321433) (lf 7084360467899201519662) (lf 15101321433) (lf 15101321433)) (node (lf 3195149) (lf 118757658787848) (lf 3195149) (lf 3195149))) (node (node (lf 31337759301653) (lf 1597512) (lf 8559964871516177481748) (lf 31337759301653)) (node (lf 12819226783) (lf 7822230220953321111580) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 8265006135112823734324) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 738675561106538518) (lf 3162439) (lf 3162439))) (node (node (lf 1581209) (lf 117660831105100) (lf 118758262046756) (lf 1581209)) (node (lf 12322920488879339945998) (lf 95668115193886) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 138552693194836) (lf 62129856946281) (lf 62129856946281)) (node (lf 3416479) (lf 16846028848) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006706695) (lf 1134996726765027356) (lf 1130538762775740532) (lf 1006706695)) (node (lf 61026184060943) (lf 7822131139562495524888) (lf 1071986461069115440) (lf 61026184060943)) (node (lf 1827027) (lf 11543347244) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 1135023662652096590) (lf 2056435) (lf 2056435))) (node (node (lf 1712269) (lf 1135014320024813612) (lf 8707502790911056789516) (lf 1712269)) (node (lf 94905178124558540946620442) (lf 1143997876692156440) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990885) (lf 864786791067549742) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 738675560435449868) (lf 3522845) (lf 3522845))) (node (node (lf 14563877013) (lf 16912769148) (lf 7231952420594004721684) (lf 14563877013)) (node (lf 1663171) (lf 864776895462899740) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 1080962874132250676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375445) (lf 1130534358420930582) (lf 3375445) (lf 3375445))) (node (node (lf 99517413499013) (lf 138549404860494) (lf 8707755005684329529380) (lf 99517413499013)) (node (lf 64327135043605) (lf 105563719991326) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124990160) (lf 1080969471201968192) (lf 132507124990160) (lf 132507124990160)) (node (lf 774708756306296856) (lf 114361558589496) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 6789077433839769534472) (lf 11208417415)) (node (lf 7583703085) (lf 95667712540696) (lf 9076861034940148318264) (lf 7583703085)) (node (lf 8389369941) (lf 9371810775139363586092) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678910) (lf 9372026969911710318676) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 46731190542357) (lf 1135014320159031342) (lf 7305793435686459179020) (lf 46731190542357)) (node (lf 9224227824150015983770) (lf 9298239960631389061144) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258181) (lf 1135002771931103278) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 1130538755796418572) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 954870336271843392) (lf 936838892513165334) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 1134992876326453276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057823917) (lf 12885491776) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408225) (lf 1071946881670430756) (lf 3408225) (lf 3408225))) (node (node (lf 2617548809) (lf 1144030862041055299) (lf 1044926379994775590) (lf 2617548809)) (node (lf 9003002018649834406084) (lf 8855301933377975222302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724904574675183108148) (lf 7896161332227578953792) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 83568118751256) (lf 1044942876092203076) (lf 83568118751256) (lf 83568118751256))))) (node (node (node (node (lf 1597575) (lf 783712100156727324) (lf 16846094544) (lf 1597575)) (node (lf 11611234443) (lf 1135039060579942512) (lf 114361557778480) (lf 11611234443)) (node (lf 135804653068487) (lf 8265105202209998159902) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783987) (lf 1144030862041055304) (lf 17114783987) (lf 17114783987))) (node (node (lf 9887652997285959254020) (lf 1134993975838007326) (lf 118756382998536) (lf 9887652997285959254020)) (node (lf 134702322573461) (lf 9371756720948718764056) (lf 1107999870830952518) (lf 134702322573461)) (node (lf 8523604047) (lf 8855392013067104190508) (lf 8523604047) (lf 8523604047)) (node (lf 3260675) (lf 747682759421771784) (lf 3260675) (lf 3260675))) (node (node (lf 10256777027746147745798) (lf 1080962877555081268) (lf 972886380693209102) (lf 10256777027746147745798)) (node (lf 16980091053) (lf 9371720694350722990108) (lf 16980091053) (lf 16980091053)) (node (lf 7047274567) (lf 12080234548) (lf 7047274567) (lf 7047274567)) (node (lf 3522875) (lf 1130512368053829652) (lf 3522875) (lf 3522875))) (node (node (lf 1302685) (lf 116559171977288) (lf 118761215672342) (lf 1302685)) (node (lf 59928551661581) (lf 6420241643651337650206) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 16107044940) (lf 140203907735783) (lf 140203907735783)) (node (lf 3482023) (lf 1098969578946330662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 107212853329948) (lf 138005085618292) (lf 9463472261)) (node (lf 95119232770189) (lf 7895909108658213191704) (lf 14497218608) (lf 95119232770189)) (node (lf 1008925627905638552) (lf 9371729710346070769708) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16443449529) (lf 1144030862041055308) (lf 16443449529) (lf 16443449529))) (node (node (lf 11745222795) (lf 107213927055404) (lf 972886380290555912) (lf 11745222795)) (node (lf 4362543129) (lf 8265006119719660945432) (lf 1071984269159415912) (lf 4362543129)) (node (lf 15101272273) (lf 9371756733043346669614) (lf 15101272273) (lf 15101272273)) (node (lf 3244303) (lf 1062934733338279944) (lf 3244303) (lf 3244303))) (node (node (lf 1261021641035644936) (lf 14228414548) (lf 6789140490831622602772) (lf 1261021641035644936)) (node (lf 1581121) (lf 9371756723147742019612) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 954862082686779444) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 137998776008726) (lf 3293511) (lf 3293511))) (node (node (lf 1008911880251736216) (lf 131954482479180) (lf 1098968476816900132) (lf 1008911880251736216)) (node (lf 1728595) (lf 8855220868584682405918) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 138552827412566) (lf 62129856913457) (lf 62129856913457)) (node (lf 3539325) (lf 138004279394352) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1543626759) (lf 1144003926019784732) (lf 6124958618387998687240) (lf 1543626759)) (node (lf 855780147877691534) (lf 6420241640352802766872) (lf 936856486981173304) (lf 855780147877691534)) (node (lf 1728715) (lf 123156845821996) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 1144031961552699470) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5570207763) (lf 11678277678) (lf 738667307924226060) (lf 5570207763)) (node (lf 1548443) (lf 1134990677303214104) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 8265006131814288850990) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 137998104920076) (lf 3473695) (lf 3473695))) (node (node (lf 12416393353) (lf 17046683715) (lf 7305793440084505690132) (lf 12416393353)) (node (lf 55531042086981) (lf 8265006121918684200988) (lf 55531042086981) (lf 55531042086981)) (node (lf 68727060930605) (lf 8265096207105371308084) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539285) (lf 1130494776941264932) (lf 3539285) (lf 3539285))) (node (node (lf 1026915284114751620) (lf 139651063988302) (lf 1098992669294493732) (lf 1026915284114751620)) (node (lf 12544308434414017740820) (lf 116558836432926) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986913395) (lf 954868679756578880) (lf 7986913395) (lf 7986913395)) (node (lf 878300893584719896) (lf 1062950677531951160) (lf 878300893584719896) (lf 878300893584719896)))) (node (node (node (lf 1122313) (lf 89620801454110) (lf 738665108900970504) (lf 1122313)) (node (lf 1466419) (lf 7822203197156533583896) (lf 118761216049220) (lf 1466419)) (node (lf 8389369885) (lf 1135001672419442732) (lf 8389369885) (lf 8389369885)) (node (lf 8523849841) (lf 9372081014206750490710) (lf 8523849841) (lf 8523849841))) (node (node (lf 46732801187861) (lf 12080144436) (lf 1062963870664851468) (lf 46732801187861)) (node (lf 4362575901) (lf 6420178592157042720796) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 1008901980485697582) (lf 7852564549) (lf 7852564549)) (node (lf 3506477) (lf 1130494775464869902) (lf 3506477) (lf 3506477))) (node (node (lf 10478164998020038606868) (lf 1008911880586788928) (lf 828744798566744086) (lf 10478164998020038606868)) (node (lf 126458200121538) (lf 1080949679992717340) (lf 126458200121538) (lf 126458200121538)) (node (lf 9298240007368016167084) (lf 117660629778496) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539297) (lf 91269867372582) (lf 3539297) (lf 3539297))) (node (node (lf 7046832167) (lf 1080981565829988419) (lf 8560118003799113007142) (lf 7046832167)) (node (lf 9003002017000365523092) (lf 954849988058906654) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662517) (lf 9371900858127027437632) (lf 16443662517) (lf 16443662517)) (node (lf 954870333587488792) (lf 1130534361507938372) (lf 954870333587488792) (lf 954870333587488792))))) (node (node (node (node (lf 1335443) (lf 878300893853155356) (lf 138004548681836) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1144052854756982908) (lf 891820483057057840) (lf 8633859947400709554314)) (node (lf 9076798002144061571222) (lf 9371954882630858309662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 1135030259721961544) (lf 16577781975) (lf 16577781975))) (node (node (lf 11610988677) (lf 1144021518340046878) (lf 1098953083654111240) (lf 11610988677)) (node (lf 134702591025301) (lf 10201186328) (lf 129756869296236) (lf 134702591025301)) (node (lf 17114603743) (lf 9298122878036193493036) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 828747552714588168) (lf 3449251) (lf 3449251))) (node (node (lf 118208171532423) (lf 1135014320561684532) (lf 1071975468100337678) (lf 118208171532423)) (node (lf 4362592287) (lf 8264925057125391384604) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 131953475846196) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 138003206012948) (lf 3522881) (lf 3522881))) (node (node (lf 12953313433) (lf 138549404860488) (lf 6789149506826970382372) (lf 12953313433)) (node (lf 12249124504285601153036) (lf 774706002426953758) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140203773452463) (lf 14362001486) (lf 140203773452463) (lf 140203773452463)) (node (lf 3309941) (lf 101165472088112) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10000375941) (lf 963859940924637212) (lf 1071984265065775208) (lf 10000375941)) (node (lf 1062952877763674276) (lf 9371648634557661675544) (lf 127557845188656) (lf 1062952877763674276)) (node (lf 680011) (lf 7822230229749414133804) (lf 680011) (lf 680011)) (node (lf 135256306548920) (lf 1144031961552699468) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 9597722761) (lf 954870334929666092) (lf 1071971069651173384) (lf 9597722761)) (node (lf 105565532881048) (lf 954846689523990552) (lf 9076861061328427384936) (lf 105565532881048)) (node (lf 942183) (lf 11677581358) (lf 942183) (lf 942183)) (node (lf 3408153) (lf 1098963530357309448) (lf 3408153) (lf 3408153))) (node (node (lf 84122774184073) (lf 14362001475) (lf 6789149498030877360148) (lf 84122774184073)) (node (lf 12953559225) (lf 10469621788) (lf 12953559225) (lf 12953559225)) (node (lf 131957033582820) (lf 954862082686812212) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375437) (lf 891797948437413910) (lf 3375437) (lf 3375437))) (node (node (lf 417827) (lf 139651063988300) (lf 8560118002699601379364) (lf 417827)) (node (lf 14430150867) (lf 7084360459103108497438) (lf 14430150867) (lf 14430150867)) (node (lf 7584194609) (lf 139653010145376) (lf 7584194609) (lf 7584194609)) (node (lf 3211649) (lf 138004682096688) (lf 3211649) (lf 3211649)))) (node (node (node (lf 4765048839) (lf 774706001822973982) (lf 8559928836122088685576) (lf 4765048839)) (node (lf 1071961176664227982) (lf 774702703892070424) (lf 936857586492817464) (lf 1071961176664227982)) (node (lf 1663131) (lf 864785691287486508) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703804) (lf 1135039055815114830) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013723795) (lf 107214061273134) (lf 8707601870102859120652) (lf 12013723795)) (node (lf 1564827) (lf 8855392002071987912728) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 95662746697774) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 114359612309516) (lf 3227941) (lf 3227941))) (node (node (lf 7969822186296669536392) (lf 105564055633984) (lf 972886381095862292) (lf 7969822186296669536392)) (node (lf 97926681115941660810297348) (lf 85767007830044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110016824881924623630630956) (lf 8855401024664405458996) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3539287) (lf 882795697320525860) (lf 3539287) (lf 3539287))) (node (node (lf 10847144907794593103878) (lf 1008922871206674499) (lf 1071975469576732708) (lf 10847144907794593103878)) (node (lf 117112149942421) (lf 138549069316126) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 1135012667535753280) (lf 16577880275) (lf 16577880275)) (node (lf 864780748853870616) (lf 891820488761327684) (lf 864780748853870616) (lf 864780748853870616)))) (node (node (node (lf 10268778631) (lf 86866653634590) (lf 8560027915313891016712) (lf 10268778631)) (node (lf 1089970077883973778) (lf 9297942723055982067736) (lf 1098992671441977412) (lf 1089970077883973778)) (node (lf 16980353237) (lf 963864884029259820) (lf 16980353237) (lf 16980353237)) (node (lf 8523751489) (lf 9372081028500401651824) (lf 8523751489) (lf 8523751489))) (node (node (lf 117110136348821) (lf 878307492533633076) (lf 7305586271203111387150) (lf 117110136348821)) (node (lf 8389107765) (lf 711654508266242076) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 8855392014166615818286) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 114359612325902) (lf 3211569) (lf 3211569))) (node (node (lf 12684861589) (lf 1080971125838446656) (lf 7305739397988488773654) (lf 12684861589)) (node (lf 1035945575395639430) (lf 8855392004271011168284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135039063399366828) (lf 139650862661696) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3309923) (lf 1130511269750145062) (lf 3309923) (lf 3309923))) (node (node (lf 3825606693) (lf 1144031964036055126) (lf 936857585284857894) (lf 3825606693)) (node (lf 65426781003799) (lf 1134993975838081054) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549813) (lf 9371909865326282195008) (lf 16980549813) (lf 16980549813)) (node (lf 1080971123154092056) (lf 114362498113606) (lf 1080971123154092056) (lf 1080971123154092056)))))))
set_option maxRecDepth 524288 in
private def p31867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18dc8eb84ed0b6a14e2059c249024a062405d910527460ea439986b701654cc62519330a75b14ac2a384e6a73701940415397a35a0da410691ba8e5f031483d46a78e5e1ea4353812d00f94c1e0e1853303c54b6e39787a90d4e01f23d0c1c3260d1d4629887a08bb71ebc3a843eba5b60cea070c5db08c203841e343df87d60f7a83dd07b23590d7e1a1835e83d301bc0e181e8a0f741ec10783688ebb100c221875d0f4e1d929bad3750ea14be62e08368a3a7152423046e5869a14d4372437b80e64be21b4d1ad2736474c1b48527069a07d41bd907a882f05449cb4413882e104a9cec6ef09921c643c0539ba3a60da4293834d273646821bdc06706f54e6e039837a87f3052c0414369a3a60da41fc91ba86d34e741b4939b20f54e9e9c7853e86d34e74003801723964e9c8e9838323a2470c31c862d0c66140499e8369237647648eb9139055210cc2148133051a07e454791a1080201bc8b7478d8f561e329d5c15701054ea627b83cf0bdd4e2e11384f3072e4e2a0a9c153272d4cf628083e526791c3e3dd870f059d4e9e8e9939d274e0fe4033807320f646840fc91baa74f474c9ce91d10c7246ec9d3939b80ca4e6a9d3d07b239647448dd93a700de07e48d053a7868a01348b7862d0c6647648eb851f0c2710049b185d70c254e9627e85470b8615e29d1c51d07520dba9d0c4dd0b491bae37580b0a73f04fc041539da3a64e741fcc63923a10fd61fa844707f14e768dd937727374e348d05399861208f29cbc03901054e561a58368a7270dbc9c8c0b10d6e1cca9c7c4cd0b494e360f991aca70f0b5412b472b86964e1a309c7370e56184a981c13d26054e2e2a08560a713136426d8022a6db4db439b538780860d9a209c41308c11e9630b84e68ef71eac3bd84c88c2b147c1a2936308021cdc30a872b8ed61e9234dc69b0e551aa6354807ca70b006405153838a8e15e29c0c343005a0d7a9bfc5470b494df62e185230b494cf61a5933ca6f71b1c3694725843a0bba354c6a90e494de60c2810aa6ef14a499553758f5e4dce3b784aca6e30d2c2808368a6df001c009814f07ca04129b6c76b0dd94d0639b93410a714dae26e85a2a6831dac3c34423869a4d02210c421089e108a9b4c07326114d9e1df841ea6cb142c1f193428dcf0d2c37353638a3e10041b85361828e4d7e0318082a6bb19c42d547a3815e1bae37586b78f461ada9adc00b000e04829acc00702450dde1a68376a6af1e5435e42ad80da0dea154c2ad05a60aa23d0c40d06ed184626486110ef61eac3d0412985f20bcc17a8c46824b04a40098124a6ab070402081d28aff0364081457b8afe13342bd46f58f2e1bd29a9c50f03b50f7e1ef8460a6a30364091534f899613342d1534d81b204229a5d23b247a16bc91c41e98a6607a29a4c32925fd1c5e16787210e2d1e661e085e28dc31eac3cc45f1838a085c011436f868a0dba27cc4f9039a17c4370879d8f2a1e729a3c1c30a5e139a0f2c52f00ca0792354c7ab0d511c063d18700a68b085412b47538f4e1d4a9a1c34b268300f41b4533f89ce193c2ef8460a67b011c1b4435d86860d7299dc7a90e5d176e32785daa673169410a82ee8bb7176c23053378c121982339c0d9020910ee25383330ce50e8e0b28323015a06421cec39d08760e8a73ec64d065a19ca73cc4071c031a7c36a46638cc6381470086771c05198e3318e7b0cf639e2331c67f0d0a39f2086c64b0cc2198c2ec850509cd041e083800b02194cd60e0803b0a1a0a740ec4693808e0d92348c0050d261a42999c54d07210dfe038837e8d83193430b8671089e178a20cc7a70d810dfe1a684190a620dfa998c3310ce94cbe2808362a65b140c29f532b8386079a994c34d0dc94c9e216864087d305fc08143dd87ba0fa4230437d869a149c1be53258032048a991c0d9024d19d6326867486f30d341bc4f078696070402480228f3f141c1b1469b8d361e7a782cf071e0a1182990c50f00920d9a207c76b0e550de62078378a63f149c98d46e5881e0df234ec69d0dc902360b6808ca63b0d341bc531b869a0dea98cc53504b14c261a69308a6030ca41a046d1a6021b4298bc3ad262b1a8436b531389464c463268672a61f151c2d0530d8d062fc2985c64d03d214bc2998674a61314d41bd53078a66079a982c1c303d14c0e06c8120a6031eec3b652ff842a097297ecaf10d062bca97dc34d06fd4be61a6853506fd4bde0e1853503d11e3e39386b18f461ac23a3c7bb0e8d1aee3ca86ba8e1b1e8c3c746a58d4a1c3297ac31325e7192c33152f18f561c92977c78f0f461c9a976c76d0eb31eec3ac474b8d8e1dba350c6a10e951bce3d786f28d3f1a7c3ae52eb86124b72337c64d0cdd4ba639287ab0f094b9e10a8258a5cb135c26e85a0a5c7132c26685a0a5c31a8c3da52df838a071c17752dd842a090a96dc71d0d8f1ebc36347078f5e1c1a96cc34f06a2118296bc3b9080d4b5614a92d0a5a70d34296807106f54b4610a830f05dd4b3e0b1847702ed1de61db84608dcf142c1b445a98f521b9a2d3c5a709aa16a238fc6a50e3d1bee35286fa8d1f1a3c3bc84c8a59b0efc1f947ad8f5e1eb2965c71b25931eec36846d98eea1b623dcc7bb0f714b1e187823e8d471a8c36652c582c611ac17b8176a5870594247831f031d4b062a782e908c1) (ReplayFast.packedGroup 6 0x854198825c813b0274011542d842a02f2a15c507272950a618b942788f61982a12c38d0731508e07e83f2a84311eca03541f8a160d9aa0ec52f03c5506e2cd833104b25066035825ca82f07bc8f754158eae1a9414954138d9e1d5a0c9c499015a064aa08c23d281f14240ec540d877e1072a05c38d075d502607282a6a80f15c49795405a62a0eba3dec53106ed1d3605684990c8e16441d787490e9a1a8438986db0f7a064c1ff866aa80703b40bb540185c608fa9ffc2dd047d4ff62a88398a7f7156c5c853f98ea60f429fbc3b908054fd617d846d012a03dc0bd53f3817609729f8d2e327df148c29f46fb8df61d3209ac6bf02694fb63a286caa7d714340ea53e9872211829f3c745073d1afe36386bea7cb0fcc1f793e3808e1e029f0c04503a5414e04a855b20a6437c10290eca7bf140c0ea53dd83aa074c265800726094f6e038931ca7b3140c9ebc03b03ad4f5606d827ea7a70ccc2538670a7a3127c33853cf80da1b329e6c5c70a7d4f2e1e791d6a7931a8439e477d80d61df2378c70f0de208c29d0c4d727414afe02292be8bbb177413f5379807e4de29e3c06f26554f16022850d054207623aec48907721d729e1c75b08054f060218364a76f143c9db53bf811646829dec14d020d4eee02080d2a77303741e340d981b20a6c08453b780924e52395c50f0e554ed625b8436a767140439543ed808e0fb296dc39f0e8a1cf295fc50325770a6c0ec52af80e24c7a937c5270a7d494e036931ea19b4b6c95f92af219a494c105926f0c724aea96dd2af219a083c929404f809e4b6c8dd53b18ea61d829d7c50d03b14e8e0ac8082a72f111420f539189964c6a9c6c30f25b9046608c80e2a71701940f053658c0a1e629b1c50303ad4abe06892aea6a7143c0ec535185ba090a99bc50f03ad46fe01d81d2a2e3019c98f40b581b202d49a8477d84aa1df211cd1bf22e1022611c854b01111c4637a8710a6671c4c3b7532f80b646ec1279390a653087427353238f0a14e210fc4d50ae90226044821ea5d34ba429c478f89e60214018822701361e3c1ae532183124c2e25581b6a58311ec32e51e388f20fc28ecc17d0792041a8ebc4f706bd47566c3811517a11bae290824b0dd51a5634a80b0a3a300f48e5c50106cd46fe20091e29ec7113c25c477f8efe46fc8cf81f7234d1a5635b86949ec3019499543ed87da1b9a3ddc06726391ebe033837c8f57129c0ca47a9893e12e23d3cf611ec611823cbc0e70d211e2629692fa8f03141c1b3477f8efe46c40f991a48eff07ec106919c8efb14bc98246eb8dd6077a070d2d901c113e60dc84f88c2b017430a477583864c2a3b5c65125811da603793228ecf16cc9c54721868a4d8a38cc64b266d05de0b18176832305940c846578c8a195a0e6c1b9039905e60b1817882f7058c0bd417582c605d21adc34306b50d861a18360832705940c9418f82ca063a0c6c1650319077e0dd81de86e30d141b8466b8c8e19aa1b9c34506e51b6e39086da8d9f1c8436746c38eea1b0a382c7190e091aae38c86aa8d331dac34c46b98ed61ae2359c76b0d651d163cb87448e771e5c39d47098f4e1c222a2c7af0a891c4e3d787128d2f1ebc34b47418f5e1d0238ac7bb0e291abe3d586ae871f1ea41c7468d8f521a322a2c7890a8913263c084c88ecb1dfc26447638efa1322221c76908851d863b284428e7b1d9c22147158ec2110a389c76308850e3e39e838e859f1c5416747118e260b3a34bc711059d001634b80048d2b1a54002468d8d1a001234cc6990009470e2968376a377016c9d142ad869a0ab28d6c1c126a507960e181e48f33193c3cc51a1869e4cca1d1c49907451a4e1a5869286f301c41bc479f86961e7a8b7c34b265d44e60389328a20b14a499640e382d6038a2f1c64f0bc5087e0e2821e8cdb193433646718c9a19c20f1c1c303c50e461a78390830f059c0c341db8382076a0ecc1c103b107560e081d483af07040eb41e1838607821b2c34b06c9153e328854e8cc3192c330465f8c96197a32ec64b0cb909fe0e3827e878f0d441e341d38382074a0cac16903291996325866486cf0d2c1b3436386960d8a3cac06f26ed10ee326843a8e5f01cc97b424786964c82059c72f239602cc02d82468e6f0efc20d472f8e6e1e52123c72f220902d605a80228483090416a8246a0f716bc29c47878a624c6a39bc53520f61cd6033931a8ddf019c366c52d26350f962a3857486d3141c39540b3a35a44e41f2812b06d2472c83d91a100ca1cd405941e78d9a0b3c3ba8714816746841b491cb0a2e02cc39b876b0f0e47441b486ef237502ce83d86bd23b201940e183e502560da48e58517068a0dc49b183fb22de079c0f0852f01664752377d07b06d213b427791d726ca470a35ec0650f41184e38c86ee87cb474435e91cb0c260da41c091c306960f9434952f980724e6a8ddc53925f246b2309d07b00724e5c8d0938d2376184c9b0916ea72f41ec0328152a27307dc1b4461386d2145c1a286310c6e476430991d68d7b1af43cad1a106d207dc8d646bda3a241ec9cb806523960da40ae86bd0e6b0e04041803d23851af69cb9139239641ec03287a123b20d149d7916f01aa10049b187350f2a1af408b53afa0f6057403281c306d2145c1a281e103ce14bc8ea80b307f60dc439b876b0f0e)) (q (ReplayFast.packedGroup 6 0xe47738ecf04063b9435986331dc51ace7658ecf1db60b5c22682e508b63bb415583f72915095612a8087041e3b9429181f526563b4a12ac08710ba1acc4528c7f041e3c0ca418255190b07d47c64c7f841e31147f7804918f708047b34c4587061c12452c6cd041e401a3c8c0e70d191dae22682d702ce116c33283f70ed630f45888c8518fa17a407b8f2a8ed70e5c45c8fc71ff23c4c2e3828d188a155462346b38d6601dca43822710ba0b5c174824302d6113422d816d1e0e0114281820b0ed651e41fb81f51efa3c347cb83970f1f0f3c63e476b83ea3dea359c6b3010d1c161cb878e8d67148c99545d58bee0a9a1e6c2e508b61e847af408790ba003400782d705d2090c22f845505be1134172845b0ed6229412c83cd0402083c10586b3010e3dbc81f85d51fb11ace172845b1d9e3b9476c85d58a0614a43d08f72810f113422f885d08aa116c3b582e905be229412c83cd0402083c1058c7b0b660974012800d001e0b5c12182270baa31fc043839724a63f7a043c529010e4da47ef4087844e05a45cf8167162216cc0b084f30ece1e443c986b3081e1c141b0808726363a0a63fcfef072e320c06485cc8bab17547f784f30ece0e5c1c1878b8f22103c1ae45d58a3a0d1411385410a5231fc7ae8fc70a0613cc3b3839709ce1e2c45985d50d1d31fe29482e508b61e543d08c7f0a063dce2738f5fa8f2178a63fc45506d6116c2128f5f1e5e3dcc1cb840118fd31ee006800f05ca116c0248f6718f63d721e6c2e905be229412c844d08aa117c22d876b10ba003400782e5291e0f341a988b5040607fc7598e9f18f714a428087a109ce18d42f143cda91e3a141138e8105ae0ba4121885d05be229412e947d0b6600940b0816702d23a8c2798767072e1e443c98b11173e1acc207870506c2021e23880a50492026c13a8c7b010e0c7c17b849903221b4c3638713079a05daa47c2e905be2294a46c0c504b9522e1e7828f187d51f60628eba916b22d4024803d1d2522d6751803b1ebd229645288b528fa3a4ca43820f260a14a47b3547d916a2294a43820104064c142948eb29eab032474348b5914a22d4767820303d63b948248ed2916b217416b82e904862294a3e8ee7007a522c7af83971856093445a8f54a91700f410181eb29160e5c7f790491ef9522e0f584f5007216cc2a0802502ce2c442b087930d3a020445a81cd14be03b4786547d9ede080c0f5947ca90303bc52f48a590ba00ec4528ebb03ea083ca3ecf93207e41262949304914b05b40b58f0710ba00ec16b82e90486229474281f51da64c142948ec7841e3b92452c16d02d2089c4528397185622d405e9484916b30ac22a82df260a14cc33a8c870b2231ea452cea303ea3df4982852910c3083c7f7485d85ae0ba41218efd10ba0b5c174824302d60b7c0b694811dce22d4430825d04b2070c011834b1d8e3dac80e80c704023ada430cee702d605b44528861209209347c881c3004613649824861914a05b40b480bd02d605b4a4281c300460d2c4304ee7a91251f477354898446089c7b55485a90a093c1258f92a90b117c22a844d08b63bd41268f04a90705b40b480bca9030b5c17482431f72520c76a485d85ae0ba4121885d1f723b54a4094839eb208a40b5816d116a0e5ca418fa2a9030b5c17482431dfb05ac0b68efca8ff07ac059485da9020b5c174824302d605b442e8225044e3b3c77ec1d703821344011485d85ae0ba4121947f2902521442e88b51d8f032445c48b582d605b445a88b7004522e676f83971fc92176174816b05be05b40b48257114a218401188b910ba3b1c45a486182d222ec45b88611d8f02b477e83971d8d521ea4381eb04023a5aa43cf5503ea3a4aa42c16d02d6520e1a5802309a60d9aa40c2d705d2090ca3f816b02da3e44a4080230382520aa40c2d705d2090ca3f8f912902520e0f58f6aa90313440eb547f82d605b40e1802309a251fc773948103ae3daaa40c4d10a5e088c80e9481279a40eaa40c34d20160d2c7f98381116151fea3f8225116e520ca4082031dc9520611288b72906520476f5483844a0d2c1cb8fe504063fbca40c5c70b7e2322a3fc4d1069651fc11388b7072e075c7af547f83ae3b3a452c16b02da22944518022a8fb0894767547b822a063238cc47f06261c62a3cc29d03a951de04a8178a8eb166498d547388ce02540bc93ed28cd51c6283850507dd51be18c848328b24bcc2f994648a9b19442a68460a8db11aca01546b823a047c0115469891a191c0b1846b0e25086e10d825ca8cf119ca1c54658ada159c27342c38bf2181c2734235891212346ff422f846a0b0c1175463891a123c5f95461a4f242ec1c1928ea70717149c1545f890217f4a2c545d84460a4aa2dc5490721516618c8660a8af0ee41ea543b890650eaa28c2f504ca5142a2ac33104bf1874251867084b7097c16e825aa8a7098ca28c2130461513e1dc8714a89b166ca24544b893e51261989310a88f11ec97946fb861a4bca1d7c447083d094e12986fb075d4dae26b936aa7ab17849ea54458bfe0a9237cc6f904a5510e28481d48df31b6437c54418a1a1424332543f8426099c118543d8ab611cc32b543b86324bcaa1cc38d073d50de2ff8660a86b14149c154338ade15a42735421862e5082a18c36b0835027604f809ca85f) (ReplayFast.packedGroup 6 0xe0c63880c91e051856043816b02da3c1c63d45439d66321404343cd815e021c02584fd0b92150c29f8ebb05d20b7c2948e9704b2093475786390799150e30a8087019202bc2a185290a4e07d47698f931f0231c477a461582da05ac16b82e90c2a08f4783804b0b9213f4765926f0e613b2e04382d705d2185411e804b0b9205b40b58f0709fa18e429f852704163f2c1c18fc68dc713f416b844d0a7e13543714c7f804e00b476d498d8402082c7ae46158096172427e857909aa14fa1e6ce9f05ae0b7c1a085b906723362057c04b0a8e1714057861507991cc680183831fd100ae01580271d9d185627e85770a460b5c22a82df089a168433086270ce10f3602580af1166021c759854703ea08041058f8d1ece3f4c0e1852f0a123bf41e6800f09cd02be02585c51166021c17482d7047a14244c68c7f1d963b940b6816b1e0e3fbc057852f1909131e99d83fb10b902be366900700aa0d0c01385c50a8e3bb482281f51f1a1df498293c71e0609247a380850e421cc439987390d6e1aac2d080af00fa199c0888615098e1a42776c1f50f423e32765c5230096171416b82e9047a142429f4c7f9166012c2e282d705d208f42848c7e931b05b40b58f070d9a263463fd3ef1d6526364c6838327de401a4c6d3ef1fdd22ce02582e902d60b5c0b6898d116631fc7658f07047a3a0a765c6cd1dc60e1c1c28eca9dc73a9c1c08ea298ff3aac4c688b3070a31fc7ff48b3810e083c45988b5010d22ce4c6808705d205ac16f816d1e0e22cc75183811d4e3b6412e81f725ee3a5a76cc2e905be05b40b480bd26320ab24c6c087041e2632765c6cd1fbd3a0e283938287c70f8c1b14c7fa79e034a4c6c08705d2115416f8eaf131a3aec63f834d1d060324743825d2622093c67386690ea23b0a741ce83131a14dc2e84e83931a3aec04385b71d56032475d82e905be3a1c12e824f19c531fe043898d1d763a147538c711d0e03247554c71810a0ea49974b5f80b64e4a4c6c04b0a8e021c75585c508aa0b7c0fb8e970a5e1e8433885a0916b080c74948b3841e021a2bfc0470afd217602a83708f23151c9a346b384123d62043c0871f6a3ec435987911f52217474d80d11f5921761048211070a07f47ac8f9f1eee01143d08f0f1f86056c02a802502d24d6c79a86a78d4e1c823c8c0871f6a1e4442e8e9a8f231acc0438fb500763d640f8879090bb07f43c8d3091eed1e3e0e7823c80a701540298fa926d23dda3b5c21104123e7c95d8f588d673eb40438fb501a23a6c35981fd26563dda396c16b02ce053c0824087810e3eb2371c6e30ae9021e04386b30a87150c02546e58b9214fa371c6330cc11b7e2fe86608d6705ac0b69388810f021c7d845438b92024627e853e810f021c74d804b01223eb2207c2590179024627e85c90c7214fc7cf852903f23dda043c087009613f401c8fb11f5a172429f85230121095626a857c81233ef47878fa305ae115416f844d05ca116c319862d0c723f041fb93111f863e7c15383cf0cd20a346ad4087809200f47ac8e9b040a01e67cf86391f61012e42e808700963e8c01e8e9b00923d6410481ef1f6a4ddc7bb404b810e3b547dc885d05ae0ba412184f3072e012c1148f591f620114787803b1d360d4c0128167089a116c03c809106ba1cb435581d50a1a3f041fb83cf1a7e2da4076825481230e1c1c1840f1f6901e601d8e9b008a0b5c1728079070e3ed431c86b3054d01e60228f0f00763a6c1a1802502ce0d74391872d0d5609544c68b5f00f202443c8425580fa015402980511f523ddc3728f348097021c76a8fb9072e217416b82e90486012c01d80451d3609542a18f9f04223ed4359c6331f61150e12a83618a1a51e212acf0f06a6113422d8fc107ee1e3a025c353010e3b547dc839709e6217416b82e90486095474d804b06c23a6c7ac82051f3d103e98f8fa886c305341cb8a5f00f631c212acf5902ce2c4401280391e1e095414480ed1f3e055c52f425585ae059c1728c3d039a0a8c3718157081e1acc1b04087810e095475b84f581a2407212ac08704aa083c81d425583ea4ddc7c8408790ba0b5c174824304aa021c2a184f48d675204588454388b6113401e803907e200ec35982270a860e5c63e8f1d02ce2c4416b82e501de03dc52f8c3d02ae0a8a2a1c03d1fd113d612a80871d5d0e3e042809a810f0b5c174824310ba021c12a876b1d56095416b82e904862174043876b1d021acc113802502c2059c0b484f5068613cc1cb88b316222e7c25b80c919023a1c247846b095a02143b6809b0d5a1ac436687271d4e0d8463f868d077a1c542a183a5071d13d616b82e90486217404382550ed61acc1138025116a3a8c0e481b9008e3a2c27a86cd1d4e0d1463f80c91d0e021436f4c7f80b63d52452c1ff04063a7c31c8eb289eb13d411381cd03fe080c1478e9f1d6618d475f46df9d160b5c17286dd0dbe1a3435880d5012e3a3c07580e701d2050c5318a5907c60aaa3b5c6b30ed622d4068803d00723c4c11388b9040631fc7f7476b807a00e401d8227072e22941cb82d705ca1b346388f1507023c8431982ab0c721daa452c03d007600e445281671622056452f80ed01de30f43028c7c98ff00f401d80390c6622960b38b1105ae1134172845b05560fdc61e80f718f91ace742803d0076))) (q (q (ReplayFast.packedGroup 6 0x34428481d903ae1e04025404f889a116ca15863907e5012e11d829b266a14240e0804b1f5a00ac03283e68097113422d83f70056019c0328061009a005c110810f08aa0b940b9862f084a178c02785ad009615a419b81b509ce10dc2898f891f5a521413a86fd0b52077a027c455089a1b8c15c83a6805b4074354804f005a40ea027c20f1f7100b60168ff302e2001c9d982e905ae3ee4121820126c63daa016c171009a001c0278fb901ae01940378eb71e96083c100820b20763dac7eb8503005a076206bcfb91f2213d406b404f89ea3adc1c1900b02e2005c0038161009d1aa60688eb687c7142c1f141bf87060dba0b8d01d02db033c015416182d605b40e180730045035e0fa8eb6809f013c7c8402d805a4afc14e8f25209a04b435493ca809f07d47dc404b8096013c17482d705be00ac121800701a6019412b8fad203a3b7c77f8f85044e092c61581eb11724cdc059404b809602e401540af89360642025c04f05d20b5c0258243015d012e030804a815f02bc3be804f005601d400381611daa035c77393631d8d058603a802b000e06fc0b0948926c605c20b0cfb9045205820dfc0750056001c06b8f7703de05867ac93630379035e03a816102e102be02781bf015e173403082d705d2090c057800701ae3eb20dfc16d02d201ac05e404f809e03240df861520291bae16f93108d733ef40fa8f928d633ed41c28fa8809f1ac40158007037e17240b3816901a20ecc03a81b70256056c3c08c7f205e0ba416f825d009e083c77c404f809e1cbc0de404f8e62013c1078fbc809f013c1078fa88d63115422683a7037e185631c85d0837f17142e1802b037e034c032845f9f5a0f9e80c81f71f090e9e25c802b02ce05a4069807f036d06fe01585c300c201ac03a81bd837a3ddc1078f8c837b07d40fe8fb4831718dc33041718056001c0fa8201041e3d9c7c68ee520764cdc035807310c23c0c622900682c301d4015800708be0ba422a82df089a116c10080d726c601ac03980d31de61e9c2e38f6f04ba093c1d48c2c81cf082c7bd40758056001c74d80751d0e01ac0b882d705d2039c0b8802b00ea3a1c036806b00d23a5c74d82e905be07cc74f81731d760964126862f02c105ce00a80170a4618520b8c02b00ea3a1c0358e9711c23a6a0b0ce8f1d4e115422d8ec3084a100466140759d3600ac03a8ea700e63a5c4708e9b005601d47538073022e3b4c74b41178c723aba073c24301af4d8ca43409987261c5203ac0751d3602641278ebb0492507204cceaf01323a6c015800705d20b5c3c08243266e229474940999d363a14757809905d2029416f825d01ae0dac07384b70769039e75185c50b8e3adc7598ee30e09035e05280d281330294069802b00ea01bc7478eaf068a3a140428e81009a058425b80d70256056c0a78e9f1d16035401780e70d1a001434886ad26ae1ad405883a7074a05c408b846b08ce026208bc4ad022e1db20b8ce9b035e0ce466b41178e2a0ff408b40e782c2059c0b481bd037e205c471886302e205cc24784ad03161c3c3b640d79d5e12dc015807500de3a3c7428085009a059c0b481b7066e035c05886b70e66039c75d851d14ea2ecc08a837281cf00ac0268e85010a02c435c870300ea3a6c29786eb26fe3a6c74282e905ae090c75b82271859035e75784b702d2059c0db8337005601d41b583451d0a021474d804d05d20b5c1d383a507523aec29780e71d160f9c2e286eb04863adc37f82271142035a1f3ce851d360ba416b937f04863adc1138c2681cf12dc00381670e5a4dbc1f383c91d463afc01884f701ce1c9c35887010dd64dfc75b8227072e0e3a375c5ad0b8a09d41138eb681cf3a8c1af8ee31d66171c1da40759d5e0dac1a28e85010a029474d802b009a001c174816705be3a5c12b807503761484125810f0286034c25b86eb074e0e941d48ebb1d56169c76c81df0dd24bc43cb836d01ae3a2c396936f07ce0f247518ebf0062475a06bc6af1d020584017869101ae025c110822704463adc74985092705035e06b817301ce1c5453d8a798eda12b23cbcb1d14f2341423584ad0ee2106409b802f0f2d3b6622a82df082219c2755c5c711c307dc75948b38c3a106a207c33912b900ae04380d10055021e0578087079b14bc9954087916600ac05781c3010e05ac0b69019079a0d34011803b040602ca1e6c8b32032408401580af0386103c7f28edf010e3ffc1c08c71079922ce01580af05d20b7c294948d26091a9e2a3937c881f05ac0b6834b007a008a057cf850056021c0b5844d08b605b405781f703d607cc80c80b31f9e0704783803b257e4cd40118fe51e32409c1fb83cf11c2092c1e6c0c51dfd02be17482df018a095a015c2e905be05b40b480af1db2103c0578eab079a3ffc01580871166406402a816b02da080410580b31f9e3c1c95f87950f423f9478c8f4120560e0c3534ed9815e3aac0258087116640642e181f504023e1488280b2805705ac0b6802b1e0e31fa769c1f31d3d103e20780d2879b4da41e64ecf8be6178a765c12b036d185627e82e508b6151c27386350c5e178a2a1c5f30cc10f3698f88b30a8502be30a88b3079a3acc04380af05d20b7c76c825d03ea4bdc7c6461591660f3430a9006990b082c7e9461591660f3475980af207e3b9404386151fde) (ReplayFast.packedGroup 6 0x112c1f8422f8d961bd41174f59894e4b627aac5330c791afe35f813a9e9b11c47a64f479e8e46c4a0b90989e8f3d1c0fe820923393d4623882f71e9b03bc0bb477d8c964f4c21d84a70a561df27a5d3ff06810a56325830f052a08fc226829d0cc93d1e83b81f121053d069ca93b7008608f279fc4d909be168279dc00f0042041279ac30f0c0e15cc32f4f318ae2172a797c20b041e07d48fb4f2b83e6421a792c305259d3c8629d86409e3b0f0c30c85f71d151ade1dc86b69e2b10b42104f13870242d2787c7b70cad3c3684f865521353c267838ea1041a3ad2783ce9d1f4208447db4f0385c6090a77ec2e3047904d61828135259d3be6216872e82bf03940af4ef58c1a19aa779d41d260e19ba778c25d04ae3bb62978f609dcf490c91f85af248139f61988e7c916b120445a472fa60e1cbc0f0806f08413b9615b8aa480d7129c199806a8acb0b8c15545638ae21aaa25dc5650976158a771c60501fa0aa276fc52b0c4939f62cf859d1cf93b6e2ff873285cb10ec2c982e49db315c4a1d477da5b2043233ac1c9054901ae035877d0ce93b5610a83310b3613d4642853325cd3b4e2a8938c9d8f194410c82ee9d870c3c0e8860305493afe0a582a89d77053c1544eb783a2180c1544eb382d609ec9684eaba8a23a9e37a86ca9d47175c11d4245861e15bc0e882448ac34bbc2b04e9f87721aca3bac31d063e2ed20f4c547047d01ae0f4877500d606fa74dc4cb271d1df63be877500de065274bc0fb00453a4e5528db3022a2f6a745c27d0bc508ee11d803294130a94153804503ad28165028a0909cd39e673c8e8b09cd3a3e13e85f70d813a2e3428a049d0f11cc23b8b6a9d0b18749984e8184f6008a73ec30f25a24b7c13e84e69cf31a1450446f987460c8c37c4cf38b361742642c259185a097263fd2df26520bba63dc31f17b5311618e8cc4985b01ac9954c2b84fa0bba430c86105552d7e17792df0432139a14ac30f052929ee0e88240931b4b2c19d48e380864e5200cc019024d177e2ef84e691c30854187805325aa08f245cc1cf04810a5611f829505dd19d625383330ce922d607f8186914b167c27348a18db61aca431c0fd07e921861718244902f085411f45958b2a166427347ab860251ca3d3c50b06c5145624492d682e714540b947a5892a51ea324c2fd2805151632485448f2f0c0438146b188661ac2355c3130d551a6e182869a806700cc9e5476b860650f23a8c50303b11c861a68750852f017439040db852e036a3b4c049266d1ce618694468e67120ca2c472d809246b2393c32d1cfa4eb4338470388ea51da380c47507d651da37ec24706d208f2371c46f01de0c140bb46b98b3610ea35bce79031d1ad624a8115031d1ace1c6846d08851ac6222844f0c0a508a355c5ff0cbd1aa6187940105491a6e23b81788bbb187431f44f58662166c33744c1893219c4336831b0b0250140c8436f8c361e92172c333094e10ec33885970f4906fe19987aa837b14143c84185827a1da201fc03f030a4e149bc40db81b617720b9c4eb20f5045e881910b03de4162073c0072635035e19c897e81630ea47ff407d875216e467c4079818200aa03ac121083d014e016804b80f2012c0de8075010e00ac039802780f2012c03a8509010e00ac00380e703b20a740de806b00de0ba422a82df08b6014c10790071e8e3c0c03e802709ea097481f8425208a093c06b407da00e142416b844d075240fc03e901880a701e402581bd00ea021c015806b0a12001c07381d9053a01bc16b844d1f523be402983a91f7a3eb403ec5470b8a19842ba407580ea1acc7da4075841e31ea025c079009601d474d8eb3010e22d2013c54700f20b9422d81bd0a5e039c9e38053041e08048038f031e8e3d9c1a280550a12021c0158ee5002e001c0138085268e076414d829d1e42178c06a9307049202c435a86b70d221ccc26081bf048e3fba029c0790d623cd47d48fb500a6082428b8f5906de1424043873900563b543558007004e01f43b5812d1e1d039e0738211041e3e7a073cc851f6901e60258079010e01d40b980e7022e44142e4862d202905ce317811780f2021c015804b00ea045c7e1820b03ea3f6c7cd81730a521a6a2d4c2bb0249045e22a82df022e148c33a807909fa021c015800703b2012c03a852901ce0a7495f85230d72149c226845b0c720fcca1587310cd2363a08bc079010e00ac003936309fa076400b81c105ca116c2d4829d022d1a6e17482df00d609740f145a989fa01e4043802b000e076400b804b00ea070417482df05ca116c073806b03c609742a384e70bee178a073c5a901ce3dda2d4c1f503f23e7a08bc5e309ce15a404840878082021a03cc04b00f23a6c749804b03fe045c74f407980f23d644c686391ec901e6102820100f113d617482df260e50643d043e7a90e3ddc7ac81ef1d3508ee34d93a8810f142411d81d68097021c02580d11f5a3f3c0f98f84810f0194043404b82ae012a027c251075232fa025c2e905be113422d804b010e001c030806500ce018c12b8f311e6a3bc479f81f703d6092c7a38f2f02e64afc99a8f4d009e3c247a883f707523cec1d3c3cf19e505c61d48b5e8097012c00380370055058608282aa810f034406580868097012c068808300ca02cc7d681eb1f09035e2008cf48097)) (q (ReplayFast.packedGroup 6 0x4724102925ca97f0fd401c8083002600e40d49495020552f664b855b1c65420627e85030c5e189c3169080a97711e47b183eea1034204855c0d1253d420684090ab243a08048e050ab841608148d95081a10242ac0ff8f0ca97303dc9a954b7a4da478410294b0a3c319548f0526d8caa49b2907c655241d491632a9244a96b477410292689f97004c7e54f4b86123d2aa59c32d060e0d02a58d0c50caa4322a57c175295b1d2c2565495860e52541a053f786da4fdaa55c30d0cbd52a6232848926ea515aa53c47d030d4b3623c84272599474ea3885750ca2474aa52cf2526f6063aa51c64926f61ad2a4dc3310cdd52362938376a8db02b4a024f6f815a3dba9e5d49b070e0e1490f41d583a6075400384cb26553e5e18c8f96a3e30bdc8f852ef862e4bba743c4691d0d483617e946c8ebb0ba4029855105ae090a3a6c3270e9902d6232875c80d301a405a470186021c0288fc20303d6481288ac321063a332a887d20d221e447c1269114a41b48349e591eca3e30c04a464ee385763b8a08cc797189503ee07d8118a3cf42540f791ea9e573cac8f881f521413cae1058f2a83f342448f381f924255286246848f0912306aa4fc31f0d69527629a84e6a14742841c090a2a93748941c1922ea4c7496c1c192628a23180c288486190c20d92288c1d10a21520ea409473a15e520c861508ba8e6430c0fb908aa93342648488381212550d6a1a83f6a92f132c97d549585b60b4415254938c0a0fda06ec0dd020952460f58201211152260e09488a91f120c3324f0983fa3de2783cf091e0d52361828c6c916b0c4445a536584fa4d92797c38724ed3c26784820b041e3f52108cf2f0421522e17b8178a90352049418383253152260e2823ea90f52048579483870242daa40c385070e49caa3ec46708ca375a674c46708ca33a21e2d219212e08148d74119878a046287bc225044643daa3dc24706c61a4c28582a8a8f342540fc91eaa8ef13fc28182a4a8e707d4107920896d311ac233846516d121860248860a8b30c8c665545188ce11944d55447860209b4380543fa35e47b40f790969e5f3cbca1f81f7041a4212a1fcf2f211a07cc854543da87a422c0f5907ca87b08040fa91a2a86b091c154542386ce0034273541989a613842be427b8a124f5a08cc27b023109562658254a813091ca04541788d211ac2338b6ea8130fc415083ee96bf0c3c5af4b8188d211ac2328b80a8074a3494e838521714ea61348f4691c7141c4714e9780723a5c0415389a7124ea2a00c6d1031d47be8f7940103e208248455401a0fa07f48d151efa3b6430c0f7920890c30c3c021804710c10846a0091e523de08448415401a80242640fd908ea80307f40fc921aa7ff11a42338dde9d034b7c74082eea41b093c125920ca797094492153ad864632e29d4cbb104c62e729c9d241271f43ac11491aea71309a41368b96a70b486484b813322954df68be9097025a452a9bcc4890805006600880188c0317d4300428588fe0a12117c0950ab208bc3cb4703812a1564381537786461ad22f0c1690bc206529b7c733286a50ea9abc5050af14d4e0e5826f226940ee226903b00a54cfe08a8f930d694cde2c0866ca6630d9c1fa45e18bc20bba997c48107e13e6e19981670c9a0c647cd53298666097c09353198b7642f2984c2bf02ae3d1a97bc1d90026133c13f45dfa5b2177c23052ef8ae64b5e2fd865ea29b0a2c144914c8bc3037c2f0827e850711fc1f7422b82c60a0c115817aa5ab061c9e2823ca0f703b483d52d1a7d6510c32f52cf80260422937c30d0dbd475e30c861f286546b6298933ea33b03c4a2b469785fe195a143c6f30d2e0a1c1164543862e150a885c31705dd440e11e854721c714242ba477d866619340b492df0efa4bca826c61d20991df62b5877c8e130bf407687090c9142d62b88fd90cbd427e1aa83d8a1371b1c7fc507b81e22df27d6cfad14151b7e23f86dea09b10a49b35045864236fa81fc115027140ee2a886faa05f0c343304ea78bf61972388c52709cd0a162fe865c84570a24142871104550a0e17d82828e0750fc75387029f2310cc1f7470f9f221b22141c6c50d961c3c37a82cd050608aa815c31f0675409e284900aa03b085496e9019847e01043a850158bea1e62805c03b03b1401e2818240a00718343204fff8a5230b27fcc2fd08e203dc0bb4ff38c3614fa7f7cd791fd336ec7f2c67f1b7d3f7e02493528e131b2438482909fb734741588d788c0318042734f0f88ee0c14787869a9fb3090c11f8fd780824eba7e9c2f5045922962ce88a49f9f14bc2d04fcb800e04127e3c2a7008a0a927e1cf890cbd3f0624d8327031d02be19380ae9f7b1814a044ee59dca35e27dccec10caa3ae27dac36d24553d5629d8f549f5b25dc33d8a0e9f5348748d3822921c51c9632887249f47423c09691769f430c1c9804c2b8c9e30aa1e6c25d079a095a7cfc313286d3e6e96f8f978906059ca1d877d0a8e10ea7c9c6d51f23106409c46758bca19d27c6c2a30a1a0a9a651cca30cf6329236cc2131edd1ade24a86b6859f1b641674f89854a14245044f8586aa3e061e8843f07313df601c81049ef73a9c1184f7788524b327b9c4a503293dbe2c486f89ed73a9c1154f67840e47ba787c6cf1e1d3d9619683409ebf165c3374f5d88b2) (ReplayFast.packedGroup 6 0x1fc0268dcf0c6e01ca130c64b0c9a195429d8e7e81f73ab41c18fe681c7008c123807f009a373c02485030c7218cc0e0864f0ca2139c16c82e10c961b941a080731d3a3a847dc8339130901fe0118247009a01242818dcf0c5a3854328864f0c9619340e0900100c2403c334807f0a52139c31986e51446404432a900c80ff008c123804d1d5238340fa8faa80e70e0c7d2820b1f91018629193cc80930184011804d009231da030c02300c20e141c080491d49018602680231d520e1c0248fe2809f03341214023809a0344800802300fe013406882471a76018c0328061002e194432781c12036140c273853b0a323d0c17082eb04ae19342d380731df63de40278fbe80e73e1c22982e1032a3c0432685a7204a092c229845907522ecc53a81f3022a3f4467a901b0c5e1092011c03b009a008c26881d901060d2c06882d905ce405c69d840d0c66406a011c03b01061174175802304c20334063808c804700ec17384590382008c07180d1202d013602680730076019c041834d05d611740e082ed019a031c046802306ea03ec3dd437585d60b640e981d90a12090a071d36102a6038a176c04d00e600ec033808304c3056480b404d809a42041308ff12102070428785531fad0986026820f03fa09849b48f7e84c3070428785531ef101ce0e0804d1d4a143c2a98e992102184c75a404980921da2026c34d0ca20bac22e864f05da114c170844b0c9a07041a190df09de0e1c0398553235a139c289852d09920134036806706ea09847448e991d8a3af412881bb198632fc66581df0b16183c9ce44c9a1be0e1c0e080730aa6132474c861383ee3a72264c1c1069a154c175845d05ce116401d81d709924d840a980e30046027404680c70a333ebc0fb8f8689933ecc0fb8f8a881b054c0ae82a680e7437c1c3850d0a12132c2778343055a4e44026807300ce3a647588eb91d823a2428c8ebf1d7a150412884c9081a3b12264c1bb0bae132430981dea26f0d34175845d05b207040668083011a090c01180fb03a5437e84090051d6a019c01d808302b240c274bc2eb08ba0b9c22c80c7019a02340118e9701c64d8481850818382140c3885005a6d23f5e7c781f51f6d1036327864d0a6210322a9c6510c9e0d34a4e40018aa600043bd40d9808a03627a5c38100651cae27783872701012602482eb05b21caa75fc65105d60b84326852d279e095c2d5472b8e561e04121440f8682103a388c6510c9e0d343884e7d99ce1614671435d872e0d72206c40d0c493856762901307063ff2706ce991f060e0c7bf4dcf9d6240141c18fec9b8f0f2421b4d3ba0020e047f3413f827e4d3263bd0091fe20e0c75a44ed89de13b47fd4c75844a4372623c50b2599310e15c9300958303bc3878f4c8db302b436c478b8c9a39f23b3c31308f650da354c32d0ce10f1614e8fd6840b0fd41df820507de1114a06420580c600e49cf41cd872e00c43c58766807f13f4281862f0c4e18b401f81cd296e52d4a5841cd839a00fc27e85030c4e14943168f61241e47740f6920a839b189c31784fd007e18b463a414ba6d2095a01fc14b007e2b046be414b807e052c62d820504e618bc316921909fa189c281862f0d5200fc1588d20806b00d40e6414b840a09cc281862d235e18b4313862f040a09cc90c81ed0a06310c15483c523da052c97c4c438c5a18bc2818d3b1a4200fe01f82051582140427e853d0a0618bc313862d28761aac14292ef0cba11ec6238273188631dc3448dc71a770ac469d4dc79a860d542ac922698ef31dc3448d5698ef0ac40e591c10ab21a247184c4398861a2464a4c4398861a246404c4398ee0ac43448c4298ef0d541da9256988f311c61d8c6518c20d54944925905164712623c26f188e34ac6eb8b53039608ba623cc470ab2349c0e583b50165311e94283551a4e072c8ee403f840a2b0427e85030c4e311c63b8dd128761aac14292ef0cbe2d346928dc918be371c07b81cb012a156489e803f21bd31de31686270c5e140c27e8205188e31dc1588689237a072c6c692ef0cba11ec6394d3b839646f269cce250d5634f263bcd8d0d56344a623c20515821a146b74b659b0e18746c742058a7a362c31686270c5e140c29e8501158213f45b28c471a7634e463b82051af60aa40a58dce840b47248e38205216131de29e8c770a0614f469d8e0d1dc636b2706c53d158234e46bd8dcf856e2a9a69dc53d1a3e14f45608d3b1af535a606682409a770ac469cc62d0c4e18bc27e85030a7a14045608b65188e31d6936926896cb50ec355828525de197c5b28ddd1a6231ac6e78df306aa072c8e24b659a762d9469c8e1518ea383415880f70396025489b803f21b134ee69d82b11a3d34ee92c8dad18ef0d546cb4c478a7a3702560c50109fa14f4281862f0c4e18b484094ab1e96311c7108c7704de52540d78d3b1582072c15a91a6988f3d2ca558d691d7e06bca4a83c504de311c534807b056a429a86ac0b3217208149324ebf81a248dc2df929e9ad33d2ca558ca721aa39b48f080d1297e02cc75f81cb1ad14786a5591e0a1ab52ac86a91e1835e2bbc03d90a720fa07fc84b50d5835e52ac57783c91e96329ca4a81a9019635a45c881071c8a03c404a90d4a103140c31786270c5a420493691e103fe4912907d1e103da483a8e4c6552166)))) (q (q (q (ReplayFast.packedGroup 6 0xc77083970ac201fa001c001203e02fc80d80d9204a16bc2a080e301ae40a42778517068a008c0e080411f5e1734107820d03ee3ab47e88f870d7a40b42eb81730f0a1e0c978877b267600cc00187c106e20a5c8dd8f1b07f63d0c780815100d10366000901f01c602fc80d84ef0a2e008c7d7820f03ee16f47568f870d7a14bc81693c7081a3d0a06bcfaf041e083475693351fa102fe00080d90002008c28180bf029240947d780871dc231c47808fff000240a428180bf029240947d780e300460bac170844b08b23e1c12c824d03e63f4495f8f1b07ee0f3c67040bf8a06038c00080230ca20bac32782e1089611640e0901f04c2409428e854101ae139c2928529205a3e1c0b88ee11f5e096412681f503e63ab47e880bf266a4afc78090291e360fdc1d483a682e306ec279834500fe1c8c34785d7202e18cc81440d78002407c13090251f5e16cc007936305d60b6412182e102e2173c7e8834101ad0986000901f0a06008c32882eb0c9e0b6417081c10a46139c00793631f5e090c0b8840f1fa105c607180010896192c22c92bf078a3c6c1fb9029079e055632a89ea8293194432585c30ae904fe1408ea281c700047f340d98c66405a03fc03106b9012614e8f5d0c150006068800100923c1a032d2ed0959000600080650c6e01fc318904e80ff019431b80010092008c07190471ffa145c27680d11d8a04fc29c878525e23d2c9c08f2d0792055406c807e827f17047e2407f8092411c28b8f5301a23b147fe86370896192c3268459096e01fc79683f7079e04b45718ae10cf22b7203fc0d11d8a18dc276802301f60a6c9f08509044243342dd90cd1ffa195429c87850f1a4bc425d938123b201fa071c63100cb000402490312072145c032862b206e3fb481884ef0046038c78f803325e21e1429c85c11f65038e81880230c9603ec28490330b7619547104065a06209847f680230896116401d933507de40dc0328f1f082e0a6c0a892ce80cb16b4277835e8003019407185ad0a3e0124011844b08b204fc31b80011fe23fec27685390bae1e143c186e126760a5c79e81711d4a21740a483c907ee17ac07d85090caa3fd20a4c3fb02924ed2000c6370b5a147c024802308a605c40a4845d09de00041e480d9098e3b04264878326760d6a264c5ad004614e21adc51f06b5131e1e484ef0b5a147c1e785390f064cec746835b90ba0fec9da400188ba13bc02485ad08a605240b886370a3e0d14011844b08b2000407d83f706b63b04746835fa5d200ca1add3810a32131c39140018046132c28493c700023b040fe8f98800313bc2eb85390f0a4bc4370872b06be0d6c2f580011d71117602485ad08a605240b886370a3e008c225845920863ad427b85d708ba1c8c394933b0f3a21741fd84c90a320fdc07d8509207a19542f54519876610da264c3c9079e0364791445d89ee008c01993811e460f2406c44538c1a0dac01184530c96193422c842508ba3d2420084b71c36387433c8e1888bb114c011860d08b20dac212851f09de14e43c2878325e24cec14b845d096e056c6e3872a88bb0344748440da6820a5a09fc0e30b5a01248188065027e0986758820f1f650196024900304c201247ea8fb71e0e07cc0328f8e84c3103407185ad0a3e012401184ef08ba16b428f8049004607ec29c878326760a5c1308f0688bb14e43c1933b1e0e0a5c0b88f3884c305c4130440d80923fc47e4820d1f4909860328f32827f00ec7f684ef0a3e008c2258459266a0fbc81b85390f0a1e0c978933b1e960a5c78f8f45053604fa071c0e30092098481890411f6e0124176903d0ca219342068fcf1f1d103602485bf0046192c0f98fd50c6e388432a904285db194432590e284c3038c328864b04c240d47fb82ed21c6412a176c4ef0a3e008c2dd85390f064cec14b8f4f02e23af41078fbe84c3147c01186510c9a169c2d0852f04c21e0c1768f7f09de14e42e08f7885db0bac17081f703fa3a74063825684c3008c99d829704c207dc0fe8e9d1f6605c479b42619f163ccc0b88e99041e3de20b8c03b26c103ee02292ba81c7038c011864d0cd216d47114065807601949d140e38092008c32686691f6e16e4711407f9ffa43341cb8eee80930324024407380e616242c88e2280e7384c2c38e108093033c281806105c20bac12e802300923b5c7758ec9049e0ea466f40498a06018417082eb04ba0124011865108ba193c16c8453089611640e0807f04864d8c007800709ce412428980731f7e3c147fb8705209501fe28180610046172437291050a2601cc7df81f51f2901ce0398f791df60214128817080e731c40fa8ef68093034402485c91d3a140c01182eb05c2192c3268061220a3af474c8259049a339c671867719c9012602780491d71013e9ec804d85d60b6402740499d4a13cc024804d1d8a18b4758404d9d823a9428180230bae013474680450ea20a043268fb91a7201843348ebc809b3b0401983cf0e521e747dc85ea809318cc7584023809a008c0248503048e373c3168e1500fe03ec03080e300e63af41738eb904c218cc76042e78ca2192c2e4857484c319a413040738046091c03f8049009a373c07d80e30a0601843168e150ca2192c1c18ff70cd201cc7fd82e70aea3fd4130c5b104c10b9e2d685c904c23fd2039c023048e) (ReplayFast.packedGroup 6 0x504c1ea472980f604ea391c25f06661c1228bc51724c642a2382c34d0042005c1a884a30c3a048421246fba93e04547c946f984ca1b9610980ad0df11b86010800f06960d4408581030bfa11fc7c8469d831e4dec7fc468f8ae21bea309c59b04b9183e2b888168c13146416d83408bd70cb412f45cd835e020a2d7d3d3036d16862fe83f68aeb12640b283b91142527a2b0c34b06a21204a49400386820b6c001455386960d4499745398906033c297c319030d147e06788b48a3b120c06781868a3317fc18982a68a2f428c1c2838724a913de1a583510c1211fc1fb44ef8c96059c24192d889db20bc4c88095116113ae4d580ef0fd913260d7895c898f4b240c644bf90fa0e8c46f445d86120c1c4548905120e11662ad87aa88ab03bca574453818e2572225c6cf0d6505b622a816d0971103e426867f10b50836063820d036a2572106c0c7081e005c0b684b5041a054432589a30cf62682207c0c7132a031c22589a3064219ec4d0847b0ece0a0c25c890313321274250899d10f2103c0d5882e881f11c4a51840e8897031c24f84b91322118c23d847d08f20e344d0882f133219140b181cd133a12441dc87150d8a1b8c207c1b10fcd103623d87a8874f0e9c4db855b11910e9e2aa8557116d0dd610181eb24110dce91891ab0452439a1b8c679130909861949344840b25841aa896e818f0984068800f002e098404180c7040a13440ec84d90576499499581f324050d7e1af922c840b09840689236818f0d34063922d069a031c8e684d9069a005c0f5932b2401031e1a580c7040a0d7e91f8381244508160638205246e134426c826106960334372824121d6488c1ba9240840b134426c80c704c248dc06686e52725031e26c84d1018e0d7c372820486bf09841a5835e818f09841a580c706bf03441af40c7818e1344030820589b2005c05981eb2656480a063c26106e2173c066824109b20d2c1b98371074e005c13080c7081a07ac102932b23f910368ef91dd21ba441c11383a9117508160f581ff040a08941e2c22321f5081626c801704c20d341a588bb116e0db41aa88c3117e0814995863523e90e9e130834b0b9a4a0c8ed92b5019a089412090f906eb0e5c45b437186960dcc13084d909a214fc1af8d6906e10dce1c0820323890dc68ed92b5256e08942d988c886bf49dc1c0929c84c30d3413084d906be005c9958371070607d49004371869607d48fe435f84c20d341a5835ba4460e0c91642ed85da25fc3408a1c85db1a2417642e7925a1a244a642978672487a130c2610ca60b9c2d6829709a20084007834b050642bc1ad85c90b8e50ec35590c5212e431c0ec810b09e6150483e9067044a157c3c9869d006a07fc14790a70c6a4322141c5fd05050986130894712a60d7c33c895886bf0d7c19682e7052e0d6c2e485c72962189c337435f869a19e4343898b039a25d485b835d86da25a21adc34d069651ca1a7c34f0cfa19e450b434f943a1a0c51142e786960d3426884d905cd0a0e1a5835105050bb633e898a85cf521c29f90c285374db41b941cd89460732130c34b069a373c1308297041b0d3c1a8820c852f42e41a6834b24ee0e0c9464261869a0d2c3988eae847722641d188ee841b12d42588460840f0e1c78941f9860e310a0e6c34d06a222ca0b9c745073105c6364875307a5055625981518c9a127c96c41498bca0fda09fcf2b03f103ee06880cb21e602cc111923681c7151c2a5825c81b3132c26a857881af4f2ca4c407f91c60fb40c3406987e2507c1f9404f840601341039216809b499c0ff92388093271c44680ad11c900ce979943b08f606da011c47b205d000e30282a68003091c00080690006154402680230066034475a4033a102013c7544023809a01a4001800100461944327844b0c9611640e0807f1fc640241a184f30a06035c95f80491e2e0fdc8088033079e1c8c06c815509cd036628985230a4a14a480790131f0615042eb81bb0d1d035e0008fcd04163eaa03fc04d21024012026c04d00d201fc06b80d1017e3af206bc00101a23aa203fc00101b24da41078f08809b01a4026807f01a2035a024c64f0c9614349e2804881af3a749b48f0880ff00047d5404d80d2000c2a8807f01ae00ec03380c7009a44dca4b81d681af01a403f820f03ee4da474c407f8002000c01184eb1fc6073476e820f019a3aa2001c001004601fc7f1900d0a123eac06b900901c63aa401d81d9050203ec80785b7041a3f3499a829b2022000c78b40fb8b8a0bb2071c0d7201203661078faa81af1424173407f83820d34840807f207a14242a98fb71f1e07d475a803b00ce3a5c0ec40bfa6d23afa03fd36900fe3de40fe80d11d3901fe0fb820f01a23a62034c001200201a49b48f8680d300048009081203607dc7d740498c6e0122001c4ef006608ec97884bf26450006011800101c602fc80d851709de035c8148069203e000c03f8ee126aa036414d8f1b1e964bc43c28faf0b7a14e203fc00101c602fc80d80d7205201a4001901f0a2e008c03f93e1053603667e8820d1f5d01fe277807f25e21e141cb90290896192c22c8f1b07ee0f3c63e8e350aae14e2034c023010e14247d7820f041a07dc7568fd11f0e00ec35e80fb06ea40b409f8f1a800708840718001017e406c2778023203e036481285410b5e)) (q (ReplayFast.packedGroup 6 0x19e44eb89bf10b6116446a485391de26e45118853119e12343f3d4ad0f2d1f7685e865521811e864d086791345169624688c88aef201c33c880c86e30dc4511868713150dc63408370874f15dc2d28f3f0fce1f741d3847b0f420b5c97945778b4a137c2688578874f193424f84b309be13442bb92d9005a0e9c50b88cf0ab226e2437c1b5128d21a624784ac9087085418480cf04851e8623d81508b4b3cfc2768f3f0fce137c26c85a5042a0cc442180c104ae127c00b87a10ce1210e24f864d002e00ac421484d814a02ba421c4b325b11c0e1808702907b1234247889e90670c341a0482f8ab21eaa3f3c20d0fbb251c1738f3e89db0b9c4a34351826644b2173c2e70666097c02682e70666129c27684df09b2008400b8127032a10ec05d85a485cf0d44173479388d623223c2c6370e651c8e17b8ac088bf250408a886e88bb3b6c0db4351865a21f4196804d03520d441a0830d08ba2134341885288bb11ac1968351068213b446f87dd11920c3422e891e86a30cb4276802104be06a40078103055e1c8c354844506a21f74412894110de24ec47c811505fa2b021a8c34b06a2117c1f84723801e13440ec84d9002e4cac318862f0e0b005c007808323dd1586a568ff889db06bc173c04d05cd0d764ba835d12b90a0e2358465107903fe1a6834b01fe51841c081cd870a42b207fc34d069649c4103928e809b013407f81cd0e460a0c2b080c710d220bc17b84ec8ac30a0c0e68723143912fe7a680ef0d7d0a0e02680ff039a08ec3c987e7050611ac07f81cd04761c8c026848b095a1db43a385610d0e27f44dc889906da0e34382843a85071a1c429423b8042003c1a5835108fe17f43c241cd847607342198282839b073407f8817069a0d2c25f8837105e210c41e883309160db41dc838d06aa12b47f08fdd266512fe0e680ff0476205c02682f709da12fc4d289c513820d5424483b9095a1dbc36385db0f2e0f4445d85e50f0512fe07f81cd0476013417b84ed102e122c256876d0ede1b1c25f89af13ba1e5c7fc88c30ac6244225fc747018e058c1b684bf13560e343cb83ab117e16043c185710c66172a25fc36d0eb24b241dc84030c1a4f4c27a84bf10eb0d341a5838d06aa3f8438a44ed902e26744cc8489095a1dbc36381791ff213b42b189028477013411d843310d3031c3f3c687134108ee0e680ff17021f9c4fe89d313d62684244836d077212b43b692c90eb2100c30693d309ea08ea3f3c687009903fe0d280fe839b10b40e647cd895a13263a2877281ff013439180ff0632132207fc04d01fe13bc264c561032e13222b0c48f0ac11e4e34389d281ff013424384a701fe269444089c50fe2119c27140ff894e121c02680ff0bca1ccc2b084c88c270db41d5456191de01342b08687100d158602684e30d0e27f2271c6d1293d03fe07f84e3135e1fb4a4f86d30bb6158476d86df120a26ac078846528ad158634389b889c7121c2228467095a0084007876d0ede4b243a0868709c63b6c36f943b021215440c3808f28cd138e403949f13f903fe44587cd01fe1326343889881ff3b6c36f8869132a221a044c3310c25013e17b84ad0e963d32026c34d0042005c00e804f016a01344b489c712c225743f1838d018e10a4271897506da03fc47f80890c624f4c27a812310ea237405e8115015a43fa07fc48b06960d4438c8605130a03fc4158305095a1db43b787470d8e0eac0bb858101ca4c4422283f681ff03fc2b0408992ea122c3f1834d0042005c464882b02ce12043c9812310ea045415a917e809b013402780b509b2005c19680d103520224063845f0192241c98282110b8e18b4337445f8042003c1a58351057218dc318810308bd0226026804f24de23bc19681a904be02d44ce87e7011220bc24482b91192240a05ac433018e1322027c04f035e2574063895d009e10b40ce88df09c60d341a58969138e25844b7897510ea0e341aa83b906da05947f080b50e2618343a4866f0e0b16041d544e3865a24b2027c04d0956013c04480c70e4610da085c33304bd022626f84d1001e25744c880d11eca06a4184830d060e033c41781db116215f482989a0809f013425584d909a2008400b800f009e031c0e6895d0fce034415c81a9024e042c0ec932b287a4df2027c631086e4f4c382404d925a0cb412f81af009a12ac02782b9086e003c26881d909b2005c9958083287a48da027c92d065a097c0d7804d0956134400b800f1eca0c2418381db086e020c86a404d925a06bc49688a1125a0084196926f0352134400784e306960d44081827f03b201340278f6506120224319862d08bf0fdc22286a881130d2c63b83f4809f0d2c31a863907e9013605984d9002e0684196932b0c9a003c00e85d10ba6117c2cd80bd009a0cfc17780890106034a026c04f009931de26f84d106960d441f884450afa19c4638c6270ba5207e48288a90f2e207a50ec4ab086d271e2338960936f1b441d1499581e252a2483c59b09ea1e8412d48ef88d2119c4dc48df8916123c44048c9895a1d2c90646d18da212b2459c32329452286183832d10f121f6183887985720d02431c0ed027121761d1838d28d9205e235846710651f06302843310c51e4e3268f588f0b1c6408183f68f070c5c2b8865e8ef70c5ca034731839609b48d3472b9ff2) (ReplayFast.packedGroup 6 0x20f400b80c7085a12b4501876d00f2275a058c19d002d01e61dc834d06960d541b68fdd10e901361b68fdc803b005c21a820c801f005c141895d018e003c21a8946801f0a0c4ae804d1056031c00b834d001e0d2c00e82e706e20bb4216843312c2081403c8563115a028c04a835d21dd01e6141895d009a0b9c00b80c7086610b4421404d834a005a010c7530e85005e00b80210346065c11d8946804300841738947041a12cc25781508043005c0108429002e0a0c1068947036e154c0bf86df06e1008600b8283009a10bc010404d85060834010c947036e12a40584017802e251c2078021009a0a0c4b4868113ad00862078017128e122ca2884ad0ede1d0417580b50d8e013401080790ac61a043eb407985d6103c00b8021128e122ca2884ad0ede1d0405a804d0d022202010c2eb00f2008400783191db6042428e40b5928e51442458283040a25841c683990fba1544a1d4079802e251c207804d05060dc400b8947081e122c1418817081e01e42228017128e51440268021001e1a047cf880d13e2042449282b301e222048a8878522c101e600b89470916103c026807908c602d422f868110b613aca5692c488bf103c00b894709160a0c40b42eb802e0a0c4a3840f009a0dc205ac017128e103c0268283016313bc1b84079881e02d426f84d100f2059c27792d901620304175860880f3103c00b8947009a0a0c0db816925b2192c1b84017881e02d426f84d1041a12cc25b84af02a2005c96c864b00f202c42e788c30af902c605a86e080f30a0c4b484ed13ad005e10684b70042003c0d58105002e01e405888370fe2117c4e044ed8cf6274a22fc0ef1e31054605a8150881f02d4207845f041a12cc25781518dd6054222fc4ed081f008400787a1041a06ac25984b7095e041422f87c7081e13ac3e980ef0cfe27923e9c67f0ffd1f1e78d8f1925b1117e010800f020a0a0c05a87e312de20ac22f80ef1e4e3ca496c47a185060bb44a34577865e4fca11dc2e7050608ec1b844eb901a03bc4f844d9893e19b222fc28312fe262c2c28968850706d44a382e7036a251c141867d12b10a0e141894c88a70cb44194283835e005c26c8283061213ac98281b5128e01342688021001e068409080830352114c1a082db0f8e07642b185770f42084403d80c70c660a9c79d842908be41ac83681f320dd1f1e141830908a60d0416e800f002e020c26c84eb260a1c1611e80cf02a9114e497800f09a20ae40ec80b5050606a400b80830042068409081b5128e013441e833708a613642759305069a0d2c06386391e62035c2bb87c7074e01ec214845f20d113de050823c89d70a0c05a84d9065208546424283835206d44a3833705060134229870509d612b43b786c70fae19e442944eb904a06d44a38283009a1c1419b8453035206bc256876f0d8e1d0427587d3116222ec45b88c9071a22a438c88bf0d560d549fe44eb86021e5c0bb87ed01ca13ac07684f7103d20960d48824850706d44a3828324de21ba141c1b5128e0b9c141434f86023d32141c1a109be13442bc81b5128e06a414181af069e1aac41e87c690df0b9c1a7477f864e1ad207fc77f01fe07fc10181eb23ed03fe07f81ed1ecd201e196866e82bb05740a284208e0b123438247f78452088c91d47d790b626fc3cb88d48dc31b8481283a91e011b861a69000816302d41a68eff01624082304c57d0b9d0556059949123cd02d605a8947035605521d3c20103d6080c846415582aa02d4437415582aa02d44a383a7076608341a6834b085610bc3704155816a251c10681550fee18243eb842b085e227c323867b113226e440389eb13fa15d44e9489f937e280c4f8880d113e288c4eb86450ae9230e10684b301820baa3fbc0b50346251a175c01700564b6416c82eb000208f23ebc0b5128e083425784b3074e005c007801d0c96508496c80a30055182605a81b1128d05561d380b5128e127c1d9820d02aa0b7c02986710aa218b42e942bda33e469c0fa907881ff47940f8921a816b03fc33c8953074e0af407f848d016a1a0440b8453061a06a49378f3b0f8e0ae430447c7895a1dbc36388c30fee1f1c7fc87d6918723e49068824902f114c0268021001e0d2c1b887e312c21f7418c8edb0dbe23fc4b7810901e208148ac47dd8fc620ac11d88c912de23fc22a8563012a22b2229c8170352271a05ac0ff057a0d341a581af0d02114c05a842d0dc308141ae9270840b08144ae40ff857a0e9c07f85d3009a005c00789a3018e18cc3708371144606bc406808300f61f72370c9bf001e0074a1d86ab050a1e0c42d80a3124a1b844f888d5012a230a07fc3a7057a170c02680fe91bb120c2fe8109030d233e4c6949e918703dc869488ba4ce495c1c0925e910f48e49108381245503fe00b800f1346031c9d180fe8e0b122c4eb42bd874e171402682bd06e250ec40b86ab050a1c140638843085a22042468681105623fc46487e29103275c42d880d124a122c46448438e0a0dc4370834d0696210c34089bf13ae216c4f8892514060d5407b836d22ad210e1a6834b105625844b788ff06ba0d5407b91568e0b257434089a2857b0e9c02684df09b216ac42183a70b8a0c34a5585c709b2134400b800f26021aac15e8637265607643824843874e01342e284df09b216ac0d4884310a6))) (q (q (ReplayFast.packedGroup 6 0x349ca84e5003e0f1c084847b0c9607040d584af096e06d40d18123105a1f2406580b3005611841c587e902c611c445b890d11f6219c1dc8f51092a04543628f0b0e2922de23882fd1ff212fc36482b305161d4ca2b89708fd3206c41f88270fd2203a416c0ef01e2206a3f8c9010fca266c07881b50346256c43b87e985661bea3e4d06522ba0e0c8ac477982da10bc21584350ef2068c441477993b224243f98495022a06ac0da883912d603b43f8416d835623d4006801f0362040c3e488c3105a05b40da896b11861fcc07682b30fd2230c3bc91528fd30c7c23d84b9093a2764a518475134d1de626d84d3001a005445b83b301a218d44f09395132e4c6c13980d682db05b423880f71ff21b243a99161116e17943f4909f0fc905b623d801502da192c270801b036a235424e84b9116e17941c887790e55235607b81c32286070489d82fd0312005400f8123225a04544b882b311a920b600f800d0362040c46187c911ea20b441c48c388f623ba416c7c3036a209c159847b09b6134c0068015079203c48a988c3097222dc0688635272a20b498d948120cd230e243849d104a045441f47c98f92068c40747c9803e00340d8810311ea068c46182fd08f61f2407688df110623be2fe83f3116e3d8a46fc7c90386070489d914311ab07bc25f48c383461f2415981b510e108e611c91cc917f0ac449448bb92be0d544ad48b788f61384269865d28520ecc2bc48b18bfa3dda404c8090cf6200a456c4a3209922a6006801f038e070415282a30c0a0412453c1c70382511447a48a5a6361082409c8a70f9e03b4409489f893e513244cc48f0936126472e48819006246c159898090eb186c30b845f050911462b388752622111422892f305aa153a43ac2d105ba4bcc224854e90df0ac419d413d827a19ca42dc85b20e24604099912a90b7216c832813122a1216e097812d2149214e12e84ef04ad205e3878f24901b1f041238ee28d53123c3c941839af61a1c6dd8d7b030636d45ee880d02fa2d1c21a842f0d522a9a406c1831b6a06c440b8aa68d53527c6d686d309531b1c7a841838856060c0d88aa68307187424f88370306061e1df872725a6107a0c1c49f0c3a1aa46bd817d168e4f4c5ee825f0662331c6d68f511b46060640686c482fb368c0be81ab1b7606a40c38d7a82fb06a46bd81ab1b7606043438dc1034a2a9c067817d03061ccc2fe8f9f1b5a347c0789148830306040d58dbb035235ec34086871b86370439986df287614146d68d97014231642bc82650a8e331c25494488b3f186c2cf949a90870d5423683d88c4711b47c246218c4618841ae4287850e1a5a3f8c2b310491f8ea2b87e30d69061e3f886811b861a1c6e083190dbe1ccc2f9943b0a0a120c3258167030e365c6d684a90af2151c2a4866d08c218749dc47f18d02370c4a486871b823e5c5ee83190dbe36b4a1d87330a0a15ac3f8836f0662365c663838d015a12a426040b1842a095c96e80b1047915fe1f9857f07dd20f62648398906f128c3364833890650ec39987a126ad12a623684871b460e342548bdd0942129c2528dbb1b8636d41dc84ad0ede51a45a38199107912a66d184a91b7612744198db48953368c0b2838d08da121c2548dc3094636d41dc84ad0eda1dbc96487150d8e0e8c32282cb198e370435a8331154e06945a387970fe23162254c4ab0312199c25484a31b8612746dd846d090e1114256876f0d8e20dc33c8dc0906f20dc5a381a9107b1a046bd48379ff23e7c68f4833893e06d40d88dc31af62a9c415c6470ae9209618f881f9f26063a40bc49f031204ac1fd8125022a12546d181b51af6527c36b86a11b2e362c1c6836d232a0eac3de9336901b4b241d147f1862e365c36f92ef04be36b43f88db50ad60ee432f943b0d5617945a3872b1a3d1ffe24f847b0ce21e4498847f18c9a25243e9825f06de17cc6da866f092a16042ca8da310ba331a3f6d46d07451cae23880f70e551ade08a86b68fc71d4c36a47dd95c22acc33d8ae28faf127c2d347d38cc21114226867125be0dba04dc22701351f1e18985ff1f851e8618b854325de4bcc2b5835c8f2314ac979854702191e2e2a3852d06b91b0636f828505a60b44360866f0b2e117a3c2c48b18191cde1dc848908091c9e24e87368dd7123ca0084ac8ccb010c47193950a161992045c54901160e42007c00f28451b860078b5e8c13003c7404601801e18022f8c00f23ad165600788a48aa7003c3c5451d801e31fa172c00f05c90dbe007836e89df003c3c841bd801e06f2276c00f286513ae007859489cf003c39344df801e51aa268c00f28dd117e00794648587003c161409d801e0272207c00f0be10dc60079346821b003c086435d801e139a1a6d31b09aa0e421a5d31f000e472a176c4a30c3a19b2175c03d06c908a661f8b2f012a34fa106c001041a3d6c76b82291f750b9e000820303ee3d5a141c20303d63e3a11dc0011d2a089475c420d800208ec1068f6c847708941118ee8841b089c768420583d6080474c417f80023de47ad81ef1d3901ce0398e7d19bd05461df842707dd031e0778174816b09b41398c828163003c284879080f3002c9ac401d8b92197a00bd29f21e60e5c93b400f803a251c173801d128e003c34080171346031c219801d128e27c423289bf0162) (ReplayFast.packedGroup 6 0x5400f8867036d1396344894289c3138426d84d309ca14bc4788976905b50ec355882d108a1a044dd885711a2248447cc2b1288d211648a82b1108923c6507867f140906ce27084db09a613940d989771cf2282a422c845118a1c044d848ef812a3aac3cb48279156209c04a895e90cf4ca40df41b390ce1a1c0d9486793021a2450947e9856e1f62185c30b1f591736197886686170c2c2e68986857b070c0e082bd10921fa23b4c769008a0fd2472d41d260e19b246fc5d10a8e174a03ac49d00e91a3606a80570d191a5602b80850d29237623f85fd050a15b42b386610c760b4c29d879906b9235e239838d0885235618c948e919713fc27e865c91870a749d748bf8016001c09348b780764e6a0b5c16b013a1d72458c6810cf22aea0bdc0e502f521d615d85188d8321d42fe86c09153454c09690a68fef1fdc87440c788e2031a36cc2670db1213e189884e84a311e4128472788fe22c227dc4270e4d054623c8150806b13ec01a48a782fa2d1a452c503201500060008f569137000474a489180023d6a115c3010455220e18a92d48e9b05943a648618f3e21823bec3170ef9220625186210ce121e60b088e4907f0c5c41f4877838a071c326832d05dd219e325910a8f872364056896489ef0c5427b410982121f0a427c1c703825112424c1c303820af40f582012109012e02581ac907f15c4a4446b78386071435b460f862e183a297c52f130e19f44bd4839917e23d2416c321063a23c2409c3c727d1203e2e2825a8fe31d9c00747e585ee11d40bb46b786621fc20b0c16108561adc0d88161129e203c1c5c015003e042c090c121071610821d7c3af09711ade0b0861d102505864a781610d0a25220b0c813093e068c3fd800f129e1914006801f038206c40b082d1061e19c435b842f020a208235bc01509b64bec30683b30362127c006801f038212e4a0c8479020a31c4154862f0106500c3f2899b10ee1adc4cb4161876606c4007849f09b6003400a801f038e07044548161097211e408282ab0c6a4bec04194030fca266c43b8993132e15d44c741619152003400f81c7038210bc31b8160904318c431482a890370ee43954813929e203e33d89549013099419d42d982d20b623fdc31f10d51fc62cd825884a3127421384b8849f094412791ea8fc7070c0e2832f0fc5173633c89808a5f1a243408a1886171a1c3408a1e85cf0c44a5342d98c9a0ccc96f423b890614ba106c00d003e23720d9c68312f506b6106823b065a255414082d10572229c4a78679128606cc0d688a88477003c11d820d065a0a0e4aa8679128508ee106832b10d6083411d832911ad08ee11d86c7129e23d493789371ff206a4410423b8da60e8c499420d8b9a0c2c325864d001e083446588d10cf22312106c30b038607041418551041a032c0bf8205047607d47ab42838616173400782d9050618bc173864b0c9a07043fd8a1f1416246c33e866903961fc450947fb8616173400782d9050618bc173864d12aa138426d84d309ca070433c86770cd2245450281cb0fe33db42e18f7085b30c2c16c83408b9b0c2c16c887885cf070c0e08fc51eea07ac7ce4283838607041418fb71eb607c47bc42838386070417382831ed10c2e185800d002a1732185c7f1060e0c2c47a47f383860704870905103de435a3f8c1c3038a071c0e083e705dd1f8e05d8256895f468c0fb91da867f470490e822321d90c2e19f830b060e003400f81af0342040c3f184ae8fd3423c0f791e4895f005400f8121095d1f8e0e181c10fc60af40f9820b20e91f8e00f800d0206070c0e581eb0402204c83044af8fb20ad47d184ae82db003400a8082809707140e383092912012c1774109821205b450f47c3930225ec33b89868ef314fc07f44af8386070415a82bd228a0fc60f5913e8717136c00a931a82db19fc50941098cf61a1450c400f836206ac0078109105a1f62084c00f036206ac0da810902da1fcc40187df08f210bc1c5849f09720ecc34287fa871720243ef416d821205b4076890911f6246c23c842f0716042448d88fb093e12ba0b6c1091072209c4278479085e19ec34288571092127c03ac3b30971003e0d887d9036206ac0da81a302da007c006810300ea20e4217800f0fd101d60d881ab036a068c0b6801f001a040c08487791252068c03a8883112a11e4217867b1136127c25c83b30d0a224203ac1a30362005400f807513ce10bc00789f902460454896400f88f2138426d84d309ca0efc00783f080eb0c7c0d181b109b6005433d847729461a1403a84b707664c6c4f08a1913ea1874393407580ea27fc4ec849f08f210bc25c4075802a007c24e842b0972111c23c89ed0c3a01d23bcc109121223ec433891b08f210bc79286c52592527c486849d095f1a1425c83b3122d05b63ec8109003e003408184db002a05b440d8827101e213c18f846f0bd21f8c33d883f10ae10ac30e8121114905b60b688f4871719ec490416d82123fe4364841902da17a44408729133d05b626984e502120f24305892905660afc8aa410989b6134c0068015003e05b421a842f085604249ca92fb0ef21fc41c587d5035612dc3e180f701061f221c5c16d086a10bc21587790fe2005426d92fb09a600349ca801f02120e2c03b81ab096e20b43e4438b8fe2005426d92fb09a6)) (q (ReplayFast.packedGroup 6 0x139c3e5478b8c421f6a3bcc5df085627dc0d881a30ffa1884449474d8b2e1362388c1ab10751c16382884a8dcb059424d87148d6f0d941b18007292d18069d883d287d30fa433d86b708561b940d186008dcb191c1a4834702c611d43cb86c503461c5424988888d6f10bc21a85df0dca1adc38294210346217a382c7fd09b6278a372c1ab09d51ade2ef86b71096066c44946b7a842217c0cd881487d3191c24d867b07d210bc35b86210856276a1f4c1650bbe0d0c1a4834708da1c54362874f07a2179421a842b0d8218841f489fa8d831ff440294210e661f443cb87c48d6f10d43fa41a7834e202a2efc1ab0bbd188624a838b1c02527a2efc5af0bbd18060d588108be3068c44e45df834621b22d7c6851262208c4a881b10b5e1d9c47b45af863e1f6c23a8343068e19242ca86cb0b7e05ca2cac2f705660fac324445f815a117a297c1b1101513b60478ed3124506ce19881b289d721444f484db1009139e26d888489cb066c42c44e1937a19fc4da44df88f612e226dc343069205c623880ef02e23d42269c3150eb610120cfc19f101513463a283a0895f125c43f445f868a0d1c24c931703210fe624c849b13a90fa61a1834907a20f4c2f280ef0e6621021ebd3f90ec10e2e1a48345022a10121bec3d708720f621bac375095d01d6215807486df0e343a6435d842a3f6219ec215011213d4060861b0c2e04841214315868e0d24389430b862a028496e42e588f618dc318866105a24f4216cc06d06f90b0e61b868118510af687b87f6853315c42e7428385060a6451880f7157d0a6607680f116c10a0e5958a8701de34da006c00d11b9083e00686c082d700340b5420d801a22020f6c00d0f15071e0068620838b00343c841c3801a1e820e0c00d106506ce00687fe835b0034388416d801a177a0b0c00d0c01055e00685f082ab00342ca414d801a0b9209fc00d06dd048600684ec822f0034275410d801a139a084c00d09bd03f600684d0813b003422f404b801a0b0a024c00d0139007e006810c803700341ae400f9532296c1328a6e801b006c00787f109ca00344a4401b801a003c00d801f0092031402587f109c1012e00d80490196003c18c87330bfe0832024c04b001a006c00f897b001e070c0e087f1009222ac1378f47021218d431787330b5d012e00d801f0fbe0124090401f801e192c446804b067a032c15e884f11ea0ad43ec401b835e003400780fd02b6006c00f40fd801e00344bd812b0036007c4788049115609bc0e588fe8093003c0e181c503820c5c382401f857a213c41c401b89b6134c0e181c102ae1de200ac5910dc9003600d800d002a020c0ac800f107e06b400f8049002a006c006808301fa134c9ca896b1156071c42288fb0396256c0e091c506aa257a07ec4d3001a17f4219933080930a6400d401f802a003400d80490106003c41f81c70f8e1fc400f81ad1072056490c40498036055c0b6801a803f09b400f401b8036003c41f81ad0fe2012407e87df0242045c13188d90fc6117415f4121835a003c0e387c7057a0ad447d40fd801e20fc00d87f10092070c0e0826d1e8e03f400781c70f8e0af415b82b10fa9045e0e081c31e8e03f631c81c3038250fa024c1ad03860704455801f0f9e3d1c15b82bd115e18e403d9096803706c40e081c300923d1c007883f035a071c42281a500361fcc08b85c70b92209c07e80c90c6a18bc12d801d105a0b4433741178382070c0aa40fd801e20fc0d688390579006e006800f107e006c0514049801e20fc0d8801f04da003c41f81ad0386071c0e0884511f6072c07e81f303ea07dc424804920fd03f60e181c120ea082c1078849234a012631c943c803f06b445588c504d21a0445186b711a1003e00781ad061252242a8805310ee007c0da800e803f0a0c4a7400f801e058418586b70365003e00781c5038224a41368269114623ac27b868710f1003e07e8117003e012430e800f08560aec1c5401f803e03f415d8900803f070c0e0801f02da3d1a00fc0fd022e053400a801f0c5e18e409040fd8a5e134c0e1800d07d20c2c1b382d9027e0af40f6800f10ae03f445d896a87d3045c0a6852f001a00541f481ed01060af21f4c01509b64c6c30e93031e2907b63f48928822f24f40f6814d022e003c29782bb055e039449487fb07d20be419d871b259221aca4f87d887d3225437d8802822f07b4024c1b3029a14bc0e180150382006c20b830b10ce1adc05e811700920fa434387c287d323ac05689ce83db136c00a92fb0386070407f81ed07d221c41fc43e989b6134c29f82d907d10fe64ad896506da25c21f4c1c303820ecc0aa42d9801a00540d880828533003400a83f8829b134c0e181c1029a03fc0d1830b08760ccc12f806110e20a620f6c1c3038246ac8f481ed24290a6626d801525f6256c4b28fb512e10536297814d03460c2a0a6c00d003e0b6414c814d07d12406007830a8a5f07040e1852f1e8e03fc98481c3038203fc15d816c82c30584494452f838214bc31c86330552003c43889288a5f070c0e091af23da07bc0f690970a5e486247fc1c1235d23c63ef82bb11f514be00680152755138629784e0911b07140e09399035921c64a18687129d219e43888950d0e22320b0c1ab02c1215e3f881a702c1042627087f10211211615d87c68a5f) (q (ReplayFast.packedGroup 6 0xe2c0d3807f037a07ec18a817313e617ac4bc417382e611a43228349068a0d1c251861d0bd61a0c4be944d05da4f4c4b388db0b0221cc24580ad02ca4f241d8431593f617ac4c141fb83f627ec25e8315142912f630e84a3034e28341a28347289a0bb49e989d111da1e442c08897091602b41d8931503210c560d38689141907ee0d386450d0e27cc0cb888f097a07ec3428a0683f7059425181a7068a0d1ca2682ed1392239c2c08499015a0c543a483b0837b0e2c0d38a11098a01fc51081a90d0e262203fc07f137a01fc4d683190dbe1ccca1d848307da06f20b9c1a912e501fe18c848306860d241a3943b0e661b7c2a885e500fe108c0fd81bd02e6276a0fdc42306860d241a3817313dd06f62f9850506860d1412f82ed066207b40de86a724e647e493a818b03f649520b9c3d102e61d52269c59705d913161c581a7108e210441a84c510521a0434488591096128ca26861d10324f4c2738810898b0e2c42084c50bd62162262c1a7108e19e4428883124de2da441d8647035e1f14262816509a5131641a81a7108e122c1a18349068e1cf41f4874501e20e6440e85510d55130e1a2834707550e2e1c58822897b069c23484731365108e0d3842313be11b44d9442388ca119c4d4438b834a0e2a1f4c34306920d1c232860087171f6c41181970716108c1f481a9022a21cc34384c3112d0fa641181a90716108c1f48823097a130e18c81970dbe221225ec4bd0d0e199a25ec197112d0fa61a28349091210143af86db02ca18840c782cb07d211a425e883b105249bc42844bd897a06a44b644bd8352517c4c14423834e211c0d38423032e223a211c1a70c4216ba1f6c3190906199411d804707da4e5428388d48717108c0d3838b111e065c42344238bbe18a4211838b0d02136a211c4650926191c1e483fb098a0d0c1a484bd098613b427583e90e9e0f4c1e880f1025a19e433e86690bda1e6c386855d09c2069c1a2843708464a6c85b86c1807a50aa211c423218e43143c480072855108e0339497084513860d38343068a10dc9439273215e019c3c444db89c2136c333c19710e518a623285df09260d0c1a386290f9a0e6226dc3370352136a314c5df0aa20e2c340867909b650ec44b81a1130517c634089828bbf0e2c2ef8859034e211c2328489071620441a4834527a61834032c06526f1177e2ef8951032e069c4478687035221ca2efc5df08ca12241a183490e6617949ba83d08bbf069c5088f9b111d0e2e0d38349068e05943108495022a0e2c3af869f0db6063c165876108ca211c2d7c1a912f100861a18349068e0082129c21304a514be2ed837c89db0d241a3864709261c52275c349068a1e82010c46d073600841e941a7834e06d449544e78646117a270c16302ca136e41484d3834220421f4c349068a134a0d3c1b1034e06ac3ed84e10346139c1f484db0f5226f226dc1a708f226a426d883087d3069c1d983e91369139e215842f09d6139a270c66709c206ac0d381a310f620c431084db135a09444d444eb8c42276c26d87c289cb17cc08b44e1834e0ecc2704431a5ca15341b843e9834e16bc43d41a78356069a173c377263a132c0038366834f0fa42ef81a7109611d40b182e7093e0d141a381b10ffa068c4e58893063e126422f88e9289216041d587490d8e0c54324864512321c6450a43e98bbe069c1f443f986ce05420d3c2e7093e0fe40d383b30972111c176861d0b2e107c20d807126350fe617383f90766069c1a2928c87f30ddc3de874c85cf069c17383f9095e177c21883b3143510c621883f905ce069c257c4790972113c2fe828529764f8c1f944318346191c1fc82e70bbe0d241a383b31126059424d86df28be0a1418b884b0aa2231c23a809525b50fe60d881a306860d241a384e508622274510880b13aa059418f83f90356191422f88d70e7a216447986cf0e8a1e5c324869b073213b44694431895e10c439f86c509ca0d0c1a383990736154404781ab09d6058c0b28810895f126c25744eb8c8e0d241a387130da613ac33d889689d702bc33d8851100a27443cb8649015a233448e938d11d910c632384e506920d1c372843089cb11d423981ab10a110c63238349068e225c43f8473092e06ac38a816310210b9e0d185df05ce06ac1f4c1b10e090b9e17383e9110a1c4424d81650c8e0d241a384750e2a1b143cb88bd284219ec4f443e985ce06ac23683490686191c1a383e902ca126c38a874f07a2179436285df036210c433d86c08863136c41143e98362139a173c9ef113a0b9c297885885cf05944f7846d034e0d0c1a4834707d2288432283f90e2a1cfc3a7839b07a20f4c04785e901ca0b9c49143e982ca0d0c1a483470e6617943d383d11fd61d3c1fc8714834f0fa421584eb140210c442c84e5113a18840d344e589d60fa4272843188560fa42758a010c5210c440586210be118a61f484eb13de14be26d852e89d710ac19b8343068e127c0d5877909d6508421a842f0346139c3c587c308ea02543cb86cb0e8a0e842a8803325820b4431486708f87210431087c48f230c7418f88648f1723043e8862110bd13ae0d881ab085610bc275864508e61e2c4ed87f909b621023c5c42f03560d241a2878b09ce4f4c30687910f8a1fbc0b184910f430c549e147919046136c49c44e79022) (ReplayFast.packedGroup 6 0x16f4953483d8ba2237c2d5483b955219e455548398d063712392d14b243204bc8be41f383e64222372c32906124d2413086e525ca4b8c39283708dcb0ca410a83cd2692004c37248358486142411e483383023fe2418c71f06750bf617f82fd16b520b623585609053377c33c8de0904f34d433c8d329047134c1eb801a89830e3405684c0903b207434486810d0e39fa40ec81d0cf219f4703481d9c121a0c70548199bee2d7470586e3157920566ba8d7106aa35ba3fec5ff0ffa1462408c53b0035202e2e885cf100b14ec09047fd9f8e19ca288c7fd0a21200e38886aa8fff00fc32147fd86c6142c43047fba172480c0fa92368acb0efc20d807126cd09162b282448ff3122c1c683ac8fef356c7a68a968feb2fa45df8ff915f91fce234846b16b51fc621483bf0946187445687ef906e1fae969841a8fd311ac2328b528237107c20d811b0d991f8e6fb8d351ff22d723f0d3b704811f7e6e48b4d1ff234922e6c2150b991f6e2b882848fb300f43c047d5a6d2480a3e1d0a523e607d490b427f8996133c266827f2671137626e87c326b9137626b84dd26b91f4603b813a8f9f1a1c72247cd891e2fd23e5c38d1079103e2239396840f0aac31582a2839b18ec14f86408213518410381cd24e1023608f8109081e02323e3caab0f8b0acc69147c384fe3b1a3d3d369279e4b9a3d0c3c30bc51e762b892dc8f3711942338e368f232fcc33c8bf08f17166c74247798ef2308c3418c248ef319e433e8c208ed34bf433c867d15dd1d9609f8597100d1d8e291825a8ec30acc68d475f862e1b7a3a7c4750b2901be03782568e9b17b45f547438e06319a1aec3170ae20d743c144518b361144a26844509ea186c30b873f013a3a9a264d2ef027d0e762338355095a13241ce473f827e526a2a1d2ef0386150c0aa861b29351cf630b81548e2315cc2b5801a8e1b1c3434486811ce91c366fd867d1bfd1c162c4940a8c4b14cc31246e5a5ca09fa353c2fd02f11a661aa839a8a9b1534644468d891e1a3234bc6910d311a362458c048bdf17bc3ce869680430084346469580421a52002c02100091a6601087648d2f00843b1469180421a62333c0210d21184601086108ccb1a1433d8e748c53174429d8c848c4303b40778d548c0311bc2f486968be303bca5245ed868e37922efc4770c9116be3438ab48abb19e4574454d8396352a298c6790d0e37fa275cdfd0d0239da268c4d11ced138624c8e5289a31a0c73a44c38cfa19e4739445f814a09821f4c55111dd0e2e30d84d8868f12641a343498ab623ba001c2b900050d1e2c4885c868b12341a1c38d024f0e8c05685912809037e15d8eb680df037c0378126862b14ac9bf86aa841b074c9f58768834f14c42ae419f8786006a0b9c4a305a20b5c988854d0419043618b83630f3e142c32f407f8c7e19042e785f300cb14ec04e40218042255c03281a70cf22542032c0650042043436486c70d9e1d4c3b7807f24de05cc4f7407f80fe069c235816306920d1c323848d08850436032926f004201fc0d3846b021a27bc33e89e313521e5c45e8563121619240d787f4821b0194010807f034e11ac1a183471ff2043449186ab0aa226f41cc87430e821d4c3b7817380fe069c23584ad0716123c077819f1139043603f8065034e058c323848d0cfa04341f481af01de1ff2086c06500fe069c2358347069212340b186470e2a1d3c1a183e907a203bc2f28783021a06bc3f5410d80fe1e5c0d787d080cb1344495402189a200842f5825f0b5e0c6c19888db08be259a010c1a709c21a0c268807f12560cb4032831524de276c2758f9f0d560ae42ff8e8f088a043428489ad25de0aa446080e5012a0082032c4d1125605cc03f81a708d60194256860d0eda201c3a38581098624d2032c07f034e11ac1a4834500c905ce0b981a68b5f17ac085887282e71224247848b02e621cc2f588888abb4bec1bf806d037d138626884e10c8a24ac03f81a708d60d1c1a481630bd624fc244871514f113864958951129649bc27044ed885a3c7435585ff0576027426dc61f0c7d13460d3868712a2069c344894b09a2069c34084db09c3139c49c84e111ed13ae4ed84e1121d139e3258f9f0d560c4c2ff8447088a15b42b387d3027e0b6c2f1866d0b2e0272270c1a700fe3fe407b86c90ea60e2a26dc9ef09c2234c26d89bc89c301fc1a487830ac61794395892289b701fc0d3846b06860d1c04a87970d961b243a2875307420e2c2a880f70d56248a268c1a70d121a04343807f08d60d0c1a384db1442286c23f82850ef615444de88d3012a13443cb44db834e1a2426d820f1295136e0d3868712a1134626886ca898b0a14214800d0ada159c25ec61f0c32006a211c55105090fb606c937e87af164c22843b181ca08ea10bc4a5021206520dec219042e4fa20d3c1a7128905ce199825f138501fe03f81730cf213140d4807f02e617c403f81730d0206f21c5c343069211941e941bd837a0e2c072807f02e6123432384c528be25b41f481650ccd0e2e262807f02e61234323834328be3b6c1f686810fc225b447e80f11e220fa20dec1a5098905ce03f84c5034e06a44bc817328be06f20fdc0cf0ba106f60d381a912f2065c447849b02ca191c1a18349068e277c33d8a0d0e66179421183d682e719ec506407f898a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc36387410bb63d445928733287617942a8862319cd0f6613c8689014e0234255825f05a21b7c67483d90a8a144c26980fd091e12b43b78b19095233022a2cbb709a6139c5d980fd175a122c4648af687b31aec53e42799972029e04680a70d021a1c13c83d91c9230944498e6287b309e434384a317be18746cc84c11b4909e6344868104f215143e382790a8a1634262879b091e12b43b6876f0eee4b24363871f07460c747288f5116f23b6c76c8d5307b232423e3c6810d121634262879b091e12b43b692c907462b622c6caf11c8e16342fe875f050a1ccc65485510e2f23bc5c9458d88ce123c18e8873090612b47cf87771ad61c7c15982f30f8d15166008a551846119c2628c150a8a1e142564545863a1dbc3bb86c70e3e3d445848edb1db22f345d583d985660bcc404427984f2097c16886df07b2151426980fd16d2123c256876d0ede4b2436383a3167e3d446ce454584be0b4436f851308ce11947194513891e12b43b788a7095236b21ecc25f05a21b7c24783d909a6139c07e8b69095a1db43b792c90d8e0e8c5688a8b1ff228d21ecc61d09462b2c2608ad484f312ac35d8bdc814f0234053888928c61e449ff84ad0eda4b241d18112838f16946bf41139bda19e46f540a7910a123c44480a710c21314a3e84ad0eda4b241d18dd4814f02344428889038e225433e888109060c64399943b1f3e1b7c2f28551068a119c3238323091e05946f489631a52378c07e8ed901e2144c63186eb095a084c17d811302221db43b787770e2e4b242ed8279015e0f641ea80a706ae10fc2c68544912b37846f6889388ce223e24789b6911b1e5c6374889910a35c430e84a3098235ca442c08d179d071e5578a49038e22c455e84a30c3a22120e3ca49155e071c55e83451561071e524930b0e6650ec28281c715720d1c55841c789460f5c0e3888589822ac2440c08d26150d6605088b486af0d641ab86968fa303943e846bb89a603f40db40058d76001243fc0d3014206da43dc48b091e2f9a27cc46709f121e63cb86491875046608c8b3888ab1e5c0778c64811b023422a810b10ef1a1c3408dc48f8f09a419d4455811a042c340868908aa33c45408cfb1a1e119c24584c51a0612b43b786c71ea2065c5924455811a1a24340810b08aa2b3c7168e470916131471b879b095a1dbc3638f51032e2dc222ac08d0216065c23386890d02212c22a831d16f22b64648826511de16542a886ab1aa511563e38423098a2d2c2458467063a013c3d58265012a15442ca84550d56356a027c04f1931108e2458467172632a421188728f8f0c7451f8a6b0f5609942a887010d561f1a425c6890d021fdc21e848b16f239843af87830ac639442f2872b1aa51fde233875f109621cc3c185630bca12b43b786c70bb621dc17b87f690ef2e0c59b8b6701e2427a3fbc6490fed21ce5c9804f1cdd212e3af8a3f15e22b8c2b18819905a2a5a30fca570f2e28a2212c87719b502360cb808d084a37ac08586791bd917be2eb85ee884b02349ff8a9910f2187c439848b094a042c21283bf0852206433c8b5d08b231ba40cc38d16b6382c63687970d8a1ee43a3884a884b122c256876f0d8e2064212867916b521e666d810b10ef19e466e461f811a2a6430f8873821620a2438c6831bb921b66e886791ba521ae6fb86791be9187e1c6848b27fe1294256876d0f721d1c085861f077e10a44258e0b16ba122c9ff84ad0ede1d0436388c9104e181434d8f25011e03941fa8353284a1544123824090970c942c8866b07561834a18461fa7fe042c24584ad0ede1b1c40c85a58cf235f2212d1f10f2e3d34632408d832e2a640468b4f1baa11ac2458425098a375c25688c90ede349c3638563069e3182212c08d1bba19f40858de0811b2a64233810b011a334458d848b076a1314669845511920254657856318510ed666e867d19b1023654c808d167213140858467076a10946f68c631bc6123427cc09508a9108e21187aa884b122c23384ad11921dbc36387410f2e30ec35587190aa23194a12835518bd0ed608584670ac60ed46f685a51a510ed6245846711923442046c10b011a2d6433e8b5c811b2a640858467076a122c04684250f561c0c04a855108aa0a146f9442598d619f463743b59bd219f46f6408d8216169c54c810b076a0c5c36f848b02c6119c25688c90eda1dbc3638741011a1f8c33e8d30811b119c3298f1d0bfe3e7c3558803088e11242a8942528ce00c4047808c876b16242c88e08811b187c3a3838d0916088423384a50956212c1d580a506d6109408e83b5011a408c95892b3039e1c542eb80b3079613e2433c0ef1a552196340868702162bca430cddd0cfa378242fcca90aaa32aa2c3c5871bd1216678e86030035076e94992a7070249f2039c5a7245648f49109239070201ca022c1db008a010411d4857a69e07b22d5d2f7079907a62e985cf0a761d440f485aa9093212405946fd848e1bf411f4851a292458c0fb9140909f078ca0e85290b95212e245940a8b47151c29185c30b45212688f91eb03e248e20f4c21903d11f0e27e900686eb0dd48d791ed03e248fa315c6190c55082e80c824283e71f0ca3c820b03e518ae30f862b0e22197a423d2af0835210610a830928224baa10fc4cb043d20fe9a5883f254a16dc956483f8b66) (ReplayFast.packedGroup 6 0x15646f687ab16b9108e70484231cc11296340848d0cfa2d6427c8df281634bfc024831725ca02c222ac1a106f90f361e68c6f0d0e32aa1e6c6810cf231b2027c37d011a065c0d0878b009e0f3456c8a3f157a122c34388c515e50f36046837d079a013c0d08681091a14bc45843cd809e0cbc05d8f73023e04740cb81a10f160f345358abd109621921e6c681116214e452e404f832e06843c5804f079a11542458da688ab1e2c4838b4a879b1a0459c8101891a241a027c32f01763dcc08f819703421e2c233810108aa1a1c1e68c9119561314245804e88ab1e2c1e68c6e82030cbc05d8f73023e065c0d084670d02123433c83cd161e31b43c984ad18761dbc3b88f1d0d561b1c20c856d022e04021e6c21507990fbe2ac8e068437122c2468dec842f192c2528169077e10a423f85fd08c215fc1f792f50a0e15242bc4101834221e41898197065e02ec7b9857704360b8c10b845502021c9a22ac10f10f211543fe82af027114e6024851286fb14e41be8a46920709bc0e591b28a730234a2a837d0a722aaa40cc81915c52316046835d120e29aa29cc37d0cfa2a9c340848f06fa023448188c511622974297c4c5156602342338907145e1ccc07e85e50b3214ec2e88aad0a720d5425680e50a5e1dba483c4670fcd23160468467091e19e40d484ad0ede1b1c0fc88c5120b1e5c51648c594d2289c52c926f1189240e481835d1161240e33c848f08ce06a446e8a3d03f22a542568329042a1db43b792c90d8e02bc35380a5011e0f34003884091fb299c3cb8a3a91eb0f0c76748c59ff2298a41cc83918de1a2465448398d0219f463547c591e21a1c5ca47858cfa20e2383cba70ab630821bec08d28aa0df423388f5118a12b21bec8fd0f0a0df4383817d8d1205f2383c17d0c4719f46bf437d8ede23f43c2837d0f22517c399943b0bca1544311868117c1188e2ed874117d2188c5f1437d8eee1c7c3b787410e0e02341be831f0d021a1c6e2835d28be3b6c399943b18ba36c469187c50bca154417a80f10676369ca2e946686fb1dbc2ed8d7f0cf235f4a2f8edb0e6635d468885e501e220541be490184b603242e848ff8142144a47ec785261523de47b86810d12308a47bcbef0cfa2fca3c8c7910d021a1c61248f196b619e45ae488d911a2d72466c79718de3d4464c404f98de013c58b478583521e1244bc55928cd1e1604683290bd621f444b88cd0f0a2c1433e8b088f0b1e14246867d0f262f22466c5eb119a229c33e8b4a91af2e5433e8b90919b0ca443e85eb119a19f4475489791e22bec478808d0bd6225c46b926f17c21234046835d173613e45eb48d7865221f42f58c2511ae2f2a478c08d065221f444b88f116920c349379301055e2c9c47b88f491f7119c25648f78ee210645a080f10e522cea478c08d065221f423388f106ba23cc47ac46710d123ce3b786c70c921e5c61c48f188ce225c046832910fa123c25688ed8ede1b1c3248d2091d7123c470c7931a3d23761869301065208543c1857111ba3f6214aceb3052a15442b9805311c230ac02480b910a523a63248797173123762b88294912f023433c85eb169619e446e889691cf19243cb8c4891bb123c0fc85eb08ce12b4315c76f0d8e1924691408d811a17ac3158cbd0c562374665867d198d23763158ccb011a2374315841b0352123423384ad0ede1b1c45748dd8c56332c3158679199118ae315808d0352232246dc55927f523662ad8e7e91ab122c6484785979a1e143c948cd891e1e4c6914003a41a1b8c7928d491c6e0394001485d8f2e02547bd462b90ba02343158896913b1b8c7928fbd1829225e0d085eb17c12176046862b10b9223e3cb80950d961bd4a29485d8bd6223c6d3479d891e2172315c62b0cfa365c315808d0f3a2a7420d848d24de12b43b786c71b22313c1a788cc8f3b02340d086790c562ffc24689b71c551a3e3628ff88c5719f4046862b03422f741a28da28c5702340d4808d0f3a49bc24681a10836228c3158a9f0686291a315c62b091a12b43b786c7112e0e342c887ed15f518ae24684ad0f261dbc36388970f2e0e342c887ed1731106e18687830ae2158c20d82dd1fb1106e3c185f30d1e111422392ef0ac60c341a090b50c5618dc10c841b113a14b400d479d8f3a19e446a8bde91af12343c948d5868a3692464c8c9282d234ea0b84c516d123463248c3c919b06a459e48c9a4de2da2463c1a118012316245848d181923063a392c902ca0e341d5836b083610841db810f0e2a0b2c0c748bd97862bfc9068a4c8f8f15bc53d424f8f8e093c889824d221922ee2aa8559175122be58c8797184d22ae064910e91470c342ff86ab0ac621f415c82db1f1122763478f31088e1114423840e912f123442b8d9d167e13e4628489594ee29b407b8a289127229c3cb8c5891132de41d18b08910b2eac3cb8b0891032e9c3cb8b0490af28d43cb8a608f9f2ddc590859117251f1e91e9207049644723cec1a101191d9634487ce8c570c5c31546bb8c8a235a331d36b10ad163626a87648a8b207433142fd85e60bf2289c3170f390d762b1835c838303f40e044e3892a138a254c31d06420c7c5dd43d9863a0c7c5db427981da5292053c79718c5023605382790d0e332413c86890d02029c04683d9177633c45408d0f091e119c2628d03095a)) (q (ReplayFast.packedGroup 6 0x2c142448467095a1e4c3b6876f17921b1c2ed871911a11c3e58080b7178a1a343c9462b88a60abc1968467091e18ac08a84ad0dd61dc41608419207e02dc3af870f164e03c45a0470f8f262b0468c462b865a02dc5a1848f0f26346a2bfd30d17dd04ee03580c72616013c2bf848908ce228409d94ad10961a0c5e5920d160d04ee2448467022a1bac256832302761a0c5a488ed03f2332209dccc7114e07e447540c780d6013c063813b09060c6439985e50c5621a40d486df1f3e1c3a434c04f00d6031c09d862b0e66179418c848308ce19f40d488f70efe1b7c7cf86d31be634c43e9c5db23391c3e6fb89951a6918ae0d4870c8277013c035813b018d130e076870e827752842338409027623dc93784c316123054256876d0ede134636385db0131130e233867d160a30441c9c39326e504ee2338115095a1bac3b68327259235fc09d81f9121d10266da867d1b71031e25585450352013c06394a1081111665c98679172110263bc81150956151423386eb063621f409dc6eb064e18aa063c4c309a101ae063813b00d63e6c0d093d30876164c233804f09ce132442e8489095a1dbc363811880d7031c0cb813b018e013c9e981a100d6043c30684670fa61164244840909592196180855b111d10263b6876f0eb21b1c20480a706da317c3cb8b4c814f029c5a8406ba7a610ec2c9813f0a7a1ae403581bf0192174c284884888b32d546f28c6708b237f23e9c7d310ba1224256876f0d8e21a242ecb551bca34b424587928a930c142ad821310b90b361848f64818f013c09d80c7035235dc0b5848908ce0b3427a860d095a1db43ac8409069f35cc1b68d6e859b06a40b58bcf08ce4eb437540c7827612ac06388a1036d08ce4388afa818f04ec25580c7036d05ae08a8bce818f013c063848908ce05ac19e84f50c1a12b43b688f30eb22cfc57d811508120db459d416b8912119c256876d0ede4b24363816b069e12241d18cad0f262c620b5c76f0d8e1db496488bd26ee32fa063c4670d1a031c19e816b0959031e23380c682eb21ec2338beb1bca26dc66a40c78d1a152406384ac827704ec0cb813b0352013c6bb8bcf046635fa09dc2cd009e05d40d0823510ca227409d86ab0e32154459c890d18de1eac6f6490d88ce4dcc36383930f2e319209dc89d009e0b340ba81a110ca08d44868b5d08ce12b43b884190ee61cec3b687590e8e2ca415a813a8b43510c9ef85d282772d345a8836d00f60e341d58389027619a41a9835501ca100c5a983b708fe1682486c467295a21e244ec04f059a05d40d08b5518ce1e5c363876f046a23ea432c23508ce0f343f388f082eb0b34985804f294205d443288a31221219602788a3039208cc57d84dd88ce23cc256423388ce045419386ea839305ac47d4175809e0724a508467046624440fc82b910fa0b6c18d84dd175630945848bbb0ab602541098f0f0bca05d226ec467022a1baa119ce7719422e242ad87cc839319e4a5089151b6d05d61808307292a0a9c0e480e502ea1b2c37a8232859b0b34233804f09ba1e0c76c875f0ac617940d08235113a12b43b786c70fc6119c4328b29072634aa432c5db0d8e4834432489d96aa1e4c69645a58bd2467226ec4dd059a06846bf44dd859a06842d242cd809e2274486846705330d742b1857128765284256876d0ede4b243638299121e0b3214cc77f069d07a63c185f306ba158c3bd844d088a0c5c2b8864b0532174c76f90b503d2148c16e800b09b924362b8943b0ac60d74a50846711f6031c2a4489d913a013c6db804f294224542338c25022a243248ac46714f24b243bf8bde913b013c33c889d035235fa44ec679294236e433c889d1afe07e4488c4670c5712b43158b4a913b19e4233889d0f22337408a83230dd5227623384ad06121db43b792c90d8e243c58482cd10fa0ae416d889c921f516435a490d8dd60c9c6e2490b976e09c45cb49098e322e82469c26b162922be35c88ae91a32c1404c8c1080df0ccc03781be918f17cc33688c58b2e006a3e9c14d0ade14f42e980cf0f8d1e3e19b930a8c4352f473646098c422cc40788b7a82d7119c4798b42818f1db43b792c90d8e031a05bc30f0c9a17fc35592ef0ad61f4a024c64d06623acc10a830f0112506c05b816b00921e3c304487181322f5a434cd11241a2ce219ec30906790d3e57d86491779031e3fe83a3069d02660b183b91e9a031c077809890cb46745a9484b960a19245e447fd96e619246a547cd8f56395a166cb090c922f32162ccb7241a2c92148c2f304da072c7e982cd052102661e982c501310e4e2ed86c708ce0ee407780c728d20e4c1e94727985e1e5c58e457f9b6e1a0c6da454999621e4c58e434f960219245e2408d868a3792027c04f011a515422a804f069e35c229cc48b0f9914be1598d14894b0c8418f8c0088ab1a046cd442390e2377a1a7c04f0bd6366c027834f06fb19f46cb434f809e2a74046804f069e06a43c581f91a922dc435488c6869f06840d4808d009e07e433c8d9924de234c1a78bd3189e2cf410b874b10d10d3e46e8d98842f19241a78d3e81632344588404f86fa013c05884550216047e08f86890cfa2af208fcaf10d022ae208ec7ab15b102c61be808d065e02ec7b9811f023a065c22a804f095651542a280b11072085c25284230d12) (ReplayFast.packedGroup 6 0x11ac107825d029a02c429e856d0d8a1d64119810f1b26145404c8d3e853301ac148806b042e35c204cc6490d92106404c8d7085231a1c6cc4229842e4c2a0bac11502e9085e001806b009e06844648d931142036c68a8b3d03330ad40bac4c30c91036e08a8bd28007000c0358d9a8007000c035837c800701ac0ba800301b611a4724945f0f3505d60ba80db08ca000c035945f1b21036e06d806b0452000c241877b190e0c6497985510cc217940278e3f042e06647cf945f1bc2352471b82b301e246743aa87570dea1a941484217800608a424183190cc21794027806b01b638fc60082171bc2527c7cf945f0da635243e98e36845301ac06d8e490d0e378410bc1a90005036e00181751db6000c0cb800302ea120c18c86610bca01ac06d945f17a61dfc68a86d30bb646746c840db8d02000c035804f01b505d6340800300d606a441440db83523762001c00300d61152001c00300d606846b8400380d605d4035821700062f9460088a30cf22ffa001c21700d6000c4518d708007085c06d806b10520c1c0fc82291c92243c36986c700062dc2114c6791b31085e0358bd300d62cf403580db0452013c6cd83270efe528c3698d270d8e0a6493780b1842e02c2114c22916e219e45b74229822a08a47248d4901da0ad440b4229864e19e4a518d4682eb11ac4648b4e81b7013c6c9806b82ea01ac06d817c82eb013c03580db02ea1a2411483330726101c26880b71126122423394ac89a31a2421fc6871b81101e20388a6887b331c4778c58880f12244704393809e01ac06d82c18d1236d2114c78f00d505d63448681066e12ac386854502ea120c18c8f9f0dbe35ac73782b301e21bec0cb88f682eb122419b84ab0a8a1a243408467172604e46b5871910e504e6244879281b701ac02780db02ea0f5c09c8ed91f3650ec39985510ada17942738451041e03f409f85970cda121c1608228858b0acc179833a8583119c27184ad0ede1d042ed82c128ce023c11d80e529522f5a160cbc3233a300a114c76111f61ddc38f8c550392330a09cc17501b601ac233804f09ce11441078139091209741608229095a1dbc3bb86c70e3e2c3459382b3039222ba114c467095a1e4c3b786c729163d4411442c188ce0b0424484e3095a2bdc57c8af50eee0c7413282b305e620c2160c48909b909761eb877b0f064bbc2648445118d04e6273820f08a20f5c19b86090ec24c2c9e9814d099214f42b6846702721ff43f2872709162c4c0e4871f0eee12b209cc6c9083204e40878233837e03242e9417582ea065c1194175809e01ac06d82c109121a0419b8467095a1dbc363874102ea0e4c12e87190d5623345c18551080e509212ec06b0d02013c06d82330582119c24484ad0ede1b1c0ba87770e3e0b141c988e7166e0acc1978467091212b43b884190ede176c3a080bb04ba2e0c1dc80f107a6101e1aa8b6684bb119c23f82850bfa1b7c2a8856d05aa519ca12825d10a6023c1a985c50782034c3e883f6858b0cdc1628719119a2d2a162c46711ce2cdc1628245162d0e4e5bc8797192105d6027806b01b60b04244817485831a045c482c11942395c24587ab09f215441428e6685831a045c486890f061fdc3ed85630bca10f4733872b1ac508ce06d806b0d02119c02794a104661ccc2f28edb28be36e425684e30ede2f343e98c14848b0acc0e44233809e528406d806b0d02119c119824509c612b43a58884848b52845c48c1b194213e473387190d52358a119c04f2942036c03581758d121a043fb40db81b6065c027806b0d0e05d20e8d2cb039105d623381751b6d072617a831d101105d62718bde81b701ac343804f10ee1e3c6db814d01b62d242448467095a1dbc363879718b5036e5a4848908ce12b43c9876f0d8e1f94a4580e5011e348430181d1061e091204cc2b310c501ae0358197018d01ae06d804f02ea07240358b3908ce0b0424484ad0eda1dbc36385db10f21e5c04c871918c901ae0e480db00d6119c0278b591bf631ac24487e6839305d406d80c700d6013c0e4867d16720c5c23383930666101c24484ad0f261db43b786c70bb6026405b8232880f02dc42e439388ce08d438684ad0dbe1db43b784d11bed07260ba831701b6031c035804f16b237ec24481c9066602dc3c98d30839312242338e090dbe0e4c6f9417581b618ac06d806b1af504ee3d58e5481b70684063c13b039206a439985e50632119c02780c717d612242568edb0dbe1dbc5df87d317d1031e03580c7027607240d4943b0e6614142a8831902ce1934233804f091e05d42bc854b0a8e35dc08a84ad0dd61db43b7831b0eb21d0433782ef0c1a101c21f839f011e036c11d4175891e031c09d81c903521ccc2f2848308ce013c3af8edb0a8605d425681150ede1bac2ed832319a6467465741c9827606a40e4862b8d0635f20e4c06b027606a46bd413b818e01ac255813b039206da160cc67105e3792119c75f1a550726027823303920b0457d84670c561224256876d0ede1b1c2ed88e90f2e0264484462b974620bc60242c1909630620e4c04f0466119c0b2848f0392045425686eb0eda1dbc16082cb0d8e49bc3158b41167e0ee41c687148c571e5c7a68c528393013c119832d10fa123c0e44233865a18ac3878467091212b43b785db0d8e1db43af82329097))) (q (q (ReplayFast.packedGroup 6 0x2d5a129c591015a094a1c5c491289d0df6236838d0d310d5e2cd84f50c363212167c491071a184a0e7c3d709924f4a039c16327ea0ee4225400f801e06d45524015859e0e8a007caa500e6003c00a8a99071619ec0e7428b85622a0a0e7c89f1555005600a8a9c815314f42b785d2802b2a94039800f05160df400a8abd14e2126c1a18ab0802b0df4a108abb035628bc18283b314e2005455881cf0aa215bc2b48121027e02a416d93d085172a94039800f0516508433d8aa8851706ac1d9828b09860d5c0e7428b83560ecc55581cf051629ba1dec6db0d75073e00a85cf0ba6164c29e813f00364f4416d82d105ba405411f820b039e17dc74580dd088e0a9c31c87a885170e2c2b78569027e0a2c26c438ba8422aa21abc56f029a291a145c2f9155615a42b785510c9a127c00a813f26ba048416d8a9f015311cc3228165071a12641d186d30f5a1c4c32b83b70bca178a007caa500e6003c44f80a9155e2b3c14580a9155e227c0d184a5076606ac519835707422b1a1abc7671512297c17a8ff90d8e1c74136886e8153068c1d9889f01522974524816506ae2aec239855b035628bc3cb80950d961b3c787874507162ac21abc89f157a068c524849b02ca191c1d9847b035628bc03a8797156a1b3c1d08ab11d3e2aca054c89f015229ac1ab867b14d10eee29c837686af02a40d58a27076611ec3b3807514b229941ab83a114c50d5e44f8a6b0346290424d81650c8e0ee47fc86cf0d662982179c79f22de174a054c1ab05e60f2c33d83210c8e068c51e880114a6058c23a8797012a126c36286cb0d9e4b243dc87451f8202bc087805707aa111c222847915c22b5c359838d01520ee41de83bb15ce10ac20f860d0cd6163c2c5835687ab02940d18a53093628f423a81630c8e0ecc44f807515ce2b5c1c6844307720ffc1fe87dd0cd610bc2c0928d06f6096a1e5c1ab05e60c840d1847b0ece01d41e58a2511f229121e5c7670642191c1d98165093628b423a87970d9e23e45458a8f071a0e8422183b915190e8621784ae85e7068c1d9889f147e29540b184750f2e025436586cf0e8a1edc1798af30ab61dac56c838b8bca0e3424c83a10d760d4c1e587dd085e52ea179c89f147e1e5c36292c90346295418f83b308f62b6424c8191014a0bcc47c8a9685e70c4c33092f30c0e17e408b809d0ba214a412d428b8cf62b3200ac5970715003e552800f03462a7453781ab002a06ac52d855b11de28b200aca5d08d22922007caa503462a940398aa9001e06ac00a8aaf14be29cc5258acf04ca1452144cff905620faa00ac767002a29245208a55144a290c52284a90426099427c40158ece00545388a57145229b418f88f8802b1d9c1448a97150a2964132801515150a26268826905e60c8c158833b0e361c7496486c70746215a007c7670356083c54e8a4714de2a0c54c800f064628b452d847505e6084c11587970e02101c22086c905160a243a983d51541145600a8ac489f3191c11544d194ba11a651787970d8a4b241d18ab086af0d5c1cd4407812a3dac3cb422b88ea02541158700862b06043cb422f88ea156404a879727da50e20c5c43b27a605a479a8553062901ce55281b508d201cc553822f031629745578a710e0606ac517418b953a296c11781ab04e2062c3818213146a3dbc0d18a248317156453a8a290316187a117c22f155e29742ac81ab145e11d43cb80950d961d14a1c8ab0845f2a740d5822f04e2296a117ca5b0346291c17a876708f60c7c203833b055e1344a2583310b3a4f4409f85fb1196190c217810705ea0c7c19d8a2d1506453411744d18ab219fc51f84750f2e0254365874528722b62203c71d0d8e24120c5c6cb08ea02541c693e680e711a40c58073157229f418e82690ece50a42fe8a9315be0ac4179833b0e3a1b1c7fc84068987068c52a407380e62a720c5caa708d20c5c0d98073155e19fc5674073835611a4261847b062e1b7c97986610a0a0d8c27c847b038615e423d81c3062e4bcc33085150a5e031403985a30a52093c268407388f60c5c33081c30a2a14bc36f8767020e4bcc03984b903161aa43318535049e225442846a9820e221c44585c10672458c0edca2f156603dc5424073893a1f5c3dd80730b72076a297c52f031618cc084853503e515e625b80d10192169c28a86a90a5215e2354d4830a6a15e2352c5b90b824ada2bcd10f09a113e60d1847b03860c5c36f876725e6198428282151e8213e428a8579018a032c11e9335116e229412d81c50a5a1904445842b024a221c2e0833925564a3c8cc8401156915e6297842b0c66042429cc52d06f6096c05c931c8a5f14bc29487fa8a5f48dc2e085b9290614b49534515955a19fc56144f9896e03440648a9b09f2520c294876289f314b426ed36904b51346538867f150102f600380bc898711a418b847b0efa06cc5378a9f068e291a234caa5036a11565548a990d0a2a9a211c5030555101e0d58a3a8727187426c437d8346292210bc0030522139c035800301320a447cd804f042e364c06d853906321b7c6b88d1517a6364429780f110490c9e29e801a852301ac10b82911ae1085e0d4809980d6085c04c8d710d12365a14ccb4f0d122db2114cdd90d1238ea058c765084502660358b3d042e000c035804f04520a6427393d30c1a) (ReplayFast.packedGroup 6 0x45c0e7837d033a073c08b821714d9073e0ce811708421a24343848308362a24549819714560c740e78a5904ca0a2c38044839a8e01ac54a4421822e000c3408a9687db1a0454083ed0d1229f21f6c4e70d0e29fa17fc68905fd045e2108483022e120c27383130bfe197c1f6843a892f1a243438aee891b09944694483833a1a1c0cb844981322aa2210c421033a0cdc34084490897000c08f444988360a52210c6810d0e06741488af2883702647cd8002874f123446a437d8d1232d21a1c6890d02343a17fc6871a190bee34086871ad90a562738edb0ac61aac5408a6b147e0fa456742938bfe1ccc04c4287863e233a11bc4770b29064e19181928457510c9ef85ca83fb0a4c8d38537237e4f7410841e983fa44020c5c2ff0c8a1eb41434181808e0d9a0bdc1cb1749049e9d08e9b0c15030e5d281cb178d02f600480bc808b49ac8b48133218d010606181a1008a030c02085631fde045e2b1818a813f027c45c40c38082011418b864b0186049c10a8fa106520a52061c045024e08540bd822a80973cd410a85710a261e0c3bd85f90892045c2a785cb0b9e012c29480c304b505ee050848311061cca093c041008a158c1be40cd8a56006a020cd1d019a010402288dd034249bc23681a91b7e2d145ed8dab1ff240ec36286e525922132066c045008206a419b8127025649bc08392ef03420df412e841b03d20494749810d019a41ec68e40cd8ae216b418b82210ca6449489891290d1613cc3df878d0abe12ec2a083972266434485a884f00c208dc06683a7224105a60038102808335e4022817b024e04ac0c088ff036e144c3078041042a05a405d832f0b5617320c0c17b008a11b47f4417b9af23474093812b008a0c5c159817b0ae23b643ed92f30cbe041c83d84630bca04341a186490d921d4c6ca8dab108636220bdc44b188a049c02282fb02f60ccc210818082f705ec5da4333862e192c19984a727a613242b582190bc20304121417b983a2c0c0bd8bfa85f70bec225c19706fb2f6c6628dbb1b2a0d1c6d0434396d62df45b1835522b618dc8a742fb831208ae76581268303049c7218d671a1639ec60f831d04d6065c3a78b8e82f711d41358594824f003c0d780450302158c6bc804503020d74007822b008a06041ae817b0936049c6a18cb306863532093c04503020d743ed800f034a049c5b58ceb095e38c2115c19d17da2fec0938bc682f701140bd825d030105ee0bd8aed035e38120c0c00f035e112a0bdc337008a112c2b1835d04ba359c0938e42808b315c0228181114636540bd804506261b7c76d8d791b562d1417d8f5082f7003c0d7817b1af1011602281af1af201140d7812b02f705ec6ca404598ae01146ca926f1b5608ac5a2879705f7025436587451b420df46c4422b8352011662b8d1d1af20bec0228181092e131410786df050a17f416982d105aa15b48228b451b6636fc6ca84930c8e1e5c11586c5017615dc3dc88530b023bd43cc4497808a2a9415f82b3020e41ec136914485f701140db409d8ace15b404e84bd11e908ae6628d9504260994115404598ae34746bc800f008a0acc15f87308463166c11884f50a4a14cc480425989360d0a0c0cdbb04b206840c0425984b206bc0c0c1811af10a4e90d93df234d096662b829305f607e417d8edb04b10bee149830d05f649bc0d492d1020e347483d935285f70c3454881a9147249bc56e810725a252e212cc2591b290a4e22e81b7030234bc17d8ab706321ccc36f85e51be203c415a81cb05261c2c36187291b9910e621c8404888304fc31e43fd863e0a221ebc49509c106066ca8dbb18ae3f941388181168a08bc6d0425987fa2d120c0c33708963b6c0cb936f18f60bb45ed818125921c6c1628d1c83031ad46d940458632120ca208044824f05ec225800f0ebe09740938181033a2f6a0c0c89904b2060467e83431c9506067fc8181198909666858e6b10663972093c25d034a2c7c5c78b75071a13e45ba8497024d06060c08da082f7112c007817b07ae315c2208515057617fc35588450ada0b6c171827d013a045c7aa82588883110422887970d8a4b246df80af014a130c7ed86ab108a15b416d84d185c609f442944c388821144822944687af315c225817b07ae114482288f887af1104007423187ae13d4a268445003d05ee6628c57001e112c261844105ee11d40b184d10a6a191c18e82650426025426d82bb0d56154411886f10dee09dc351817b0a31136e220826502de0c7426d4535994a359c0d28b8f0a5f0fa4355438b871a0e2a261cc5705020c7400782650986110228ac19d178d13e60ce8b0289a3134461884f909ce32ca27cc1a5163e311447c44d198ae31140d2826509a2139c26dc4c3166513461328281168a130e7ed870083a307441d144af9066389a225cd951af2112c210c67f1b750a2617b828883db108420781ed25e512460568704889735e422584911b75129630e82ed085a046a248c6851b79112e00784411b7e36ec007819d08962f6a234c3170d5602dc2ff82bb0ad60b6c15384c9029e18fa225c44b08d211b61988543088a5124338859d099111a66d083471989112e6dd8da1045e315a221c155289111060d28b4487ff10b478e85ff0576136c40143fd98ae1c0c66243d5888e15ac38886590992178a1e5cc69012a)) (q (ReplayFast.packedGroup 6 0xc0d481a51531163e3118d7a8a4b149458b458d8776120a2c5c0a902991626063811714890a2e195828a89530674254440786aa1f2a180c301080d161e24c87ec8aff11bc2d243d7891e0f5a10bc12b042d15e630c88f48aef132c2c6455f858632ca149c12b0525031e14080c680930a0402440b1850202c2001c12b0005026609580988abb0c5c85a4553857a02ca1e2c3c5271e089c63a43c5a3ba0f14920454f891e1a721f7c55b07dd150e1018201217514e62ab8e488a6b0b0c7fc8cd28a4b072c59b45198b3610cca26844f088a1cfc29e94710b9514565cc87971781144e1a38c6289f32bf45ce8bef17ca1c0c5d844f38b3633cc0ca84fd0e7d138617f890a889b11346328ff9187511363cb844d1bae03dc69344db8f2e2e82264c6c70f2e1a0471b4119823235c2053c0a71ba912ee6678cd919a2025444b448d891a12ea12ac85f190d019618985ff0cc2111c32f863d1d1601920aac155274a142475d8642832b166c2e7411f811213d417182d5043a3e3409f404b84aa172a024c0c7032a0a4c0fc811f0092012c231411f823e0e9405bc331016d06560ca82170502031c0fc84c908a22a643438aa889a316bc57344c9832a085c14080c703f22a643408aaa89872ba43408ab4892f29543408a4887db2a74516879714b50cbe4358687092d0a466e2878b1b6d06560ca829100de0e92103c683030501be0d48281018e01bc0fc930a832b0a0406383130bfe065432f87330aa202640df8acb14ce28ec3d58ad4837f02643448aaf14ba28bc4178ab0832b0c4c62140bb89121a32037c281018e01bc0fc80bb0d720d740ca40bb8502031c03781f9065e112c05b83ec80df01bc38c8281018e02ec35c81a1032b000c231413d90da1a1c3408e2481770684037871907d901be14080c7065e02ec0d0804f00de1ae410b846306263b6c2ff86610d5611142b6819509a204f2037c1a10176065c027832f01320e9408f83130d5606fc21d93d31d1e05540378509117e19cc10344af8f8a1a0447844978d0239c2231c8b1157a1a1c579411382261a1c3408e6288bb18cc15441d7a8ee282209ec8bf027a075c155445980764eea226c30108d605da037c2e300dd10fe773843f0b6616dc95a443fa57216f495b43bd8f46077a1a8c3bd0325031e063829306a20ffc451883a87ff2a9c33e8aaa86a32284063429385260a4219ac33517c10a561a89072818f031c1ff843f0d0e1a0414a8aa8887f2a641ffc217018f031c1f6c291074b125c1d243e98d12229a1cec3ed0d1215fa063c11709561172058c0b1035e02c41ce80c71146228410b855d15cd0cde6db86791b71031e161811701620e740d783e9066e0ffc0638ae5068e2b4a1ffc1a901322b221f4cbf9035e0ffa1dac8d70d0611621cec0b1035e013a19ac67917bd02c6161811701620cd41ce83b507d210fc3438db6887f0c4c2ff856309ce197c2a8843f0d02328221fc8ef0d022e221f4c1a500d6113451b843f062617fc2b1865f07d22992226cedb087f1a1c57343ff80d629421dac117058602c419a839d076a0f563438e3c876b139c3408e3e873b2fac6ec8467091e26dc6f2437d862617fc2b18edb0e32197c6338b551bde15441ce8dca866b02c41618117009e10b427681e710ee0df4027842d03ce13b478e8791034a0cd477c81130f3a1604455880a866b0cd4089437d809e10b40f384ed06fa1a1c3408e4886fb013c21681e709da20a219ac34507464dec44642ef8d0e2f7a0f3cf1d0c3a134c176859310b2006c29e863a81630b0c08b83d501621c346fd86871ce61aac76d82290aa22e144778c9d06fa0aec04c8ae48163013c1da81e7103a02c4176858105de1a1c3ce8e5e85df1e746f441e7809e0ed4191842d05763c7432583130bfe3e7c35583ff095e1ccc321844d08c6154406c8335107213f400d82130a960bbc13b81e70d021c5c72341e782ca37747048b59012a191c18081e702f10ed615d88f7076a0fb221ec43f1af50fb62bf868718410f5634483d517d617b411443d58d061a2402783d507da02c41a38dea87db013c15d867d0d1217fc1ff84af0e6631bc430870316b90f5615d857f11ee0ed62ff84ae868711ac2328b7e85ff0bfc1358265174d0bfe5f7826717390b0e65682c3035e0bfa161c2c30d0e32e2161c2ff05860d0c66440eb88d60c7c247876d0ede4b2436380ea86870aec2b1837d06860ed2075d2c3032203ac962437d8bfe3e7c05b86ab25de111416d856b07aa04fc31e85230cd90b0e17f880d022e0fb41be82c3199103d62c9885881d7522c07a80eb0d290b0e24786ab0aa210f427382c309921a042618b248993334c58d8ccf073a333221ec6ab0aa232e43448b21087a33b2261cc371a0633c4673839d812a0e72257c42d0bb90fb60d282fe86fb2ec45dc86811776139c3448bb685ff0bfc65642cb87720454232848f02ca12b4375876d0ede0b2c96487590e260df43d242ff94de0bfc1f688a10cf2332a1f6c29319910bfe17f83ed14e10bfe00182ff19721a1c2738cc885ff12bc14982fe89772c2c1388b20895f29c40358cce894f2a4c0358d4489070db494640ff81fe46fc1084117833a045c0d08a99032e0262210c62b1af5106e47e8aca874b2aec3418ab886fb0e9439b432b8b22161a145c5891bd9073e195887c822f) (q (ReplayFast.packedGroup 6 0x12ec36c8d72821b11ac086811388d612246b981670959043624484ad0ede1b1c3fa846909f103ae0718b1b01ae00345a8819d15fa0d1c14c40d7801a35ea055cb5109224c540c940a7801a028e05184210d123702051c6830d0e35ea037c00d033a12ac2a2806f01031a24315406f83063702032c46b116500be0e582630601003600681af00de00340d780e3091200bc0d0926f0132232403288dd0f06179451684ad0eda4b2404085891036293a026c09909120132047d2c90efd00be047802f001a06bc071883b066a0454051846b0332348c33c8d2081472d2c33c8b48811f0684006402f805e11ac03280e30132003419e81a1035e122452386d10101013602684ac80cb00bc00681af01c60192040ca9f074629ba032c099009a11ac24484ac809b1dbc36383ec805f003407181af063100769db91bf290500662c98326801b003402480e30032028c006802f003a1a042b1871916d2122415d80650c1a35bc256876d0ede1d6436380a706da100c1dc8c65120e375a00ec6ab0ada15442b185ff0e322da4189848907f6013402482bb00ca020400e84ad0ede1b1c96280e510ea0aa413e862527ae0842040c08100920aeca3d848907f61ef40478e2d090605643168108811f241c2568c99080e3242040cc791c1e1eac709404d8ac612246f0890718dd00be051800d0e32038c5b4809907f600bc3408b4f145e2d4c15d806528f62d341aa8b510f7a01342d1402f81c600645a5400d81561a04051801901c600bc3ed8285013215440068acf147e0474535400d81460034017c0ab0d0200640718489005e020404c88188103026451f402f81c6006405180ab0d0200bc235848900a212b497783170f0615c4086876f0bca17cc36380eb2916023c12082430432006c29d85cb0a5a0764040948301ae056c19c851681d7385c40d8d3c80a311ac256876f00a235244838c4880a320b42648c98805f122459b8b8310aa11941dc84ad16f22d9c5b8876d0ede1dcc1c6835506da1d1c3ac87410bb61cec1cc839b07561fe439b840307a60f441c484f10a8200bc28d808500a203542f38696815703ac07180a3015602645178aaf0fb6297414285510f560702079c1db00e6219a075c0ab01460036219800d0dbe0b5c14285670ada17f423f877b0c9600641fd93e5089e115c1e0816d0c4a14ec106837481d3046425640ab81c61fa40518019091202ac074835d0f061794256876d0ede1d1c36385db0fc61f7c29a80f31bc6164407540f387723fe41e883551a4d03ae6f182cf1bad03a624494ad089902ae07187e9003212245a78b5316ba2d34256876d0e8e1d642ce8b5081470064051804901560bec41340ab8912006407184af01461e4c23140a3803221dc00c80e3095e06743c8846b091220a4051880d095a044c2d2876c8147006407184af033a1e4441380eb065e10cc051822105fa11ac2d6848907f6081c1248113095a1dbc363817702f203a407980930466032409e83bb06da48b488b827501561bfc49386668467006408983fb0b1a04f2103c4250462044a075c46b09121582051c01901c612bc23584890fce0f32039c0ed01e22d4a00cc0eb0032038c990401981d6038c103848908a202642c48319148e139c107810704ba0fec0a6856d0a7a08cc00c88bf01462a7c54e8a5b1542025403980f71d990c6604c8a2c840f081c07180eb0d0e1122103c0e301d6026454c417d822e05f20fdc099145d03ae07580e309ce114412e820f040e07ea177cd91062a3302103cb69040e1224256876f0d8e345c59f8ff91b39081e5b48489095a1db43b792c90d8e0e8c65e82c3163233049fa8c2683f703ac071820f16d20974273848903f60674256876f0d8e2bec962851501ee136c5fb41fb81d6083c27380e303f5069e0d393d283f72da424484ad0ede1b1c0ce87f482cf1db43b792c90d8e0e8c18c40eb81c6505c24481fb05de092427a860d040e059c34385ab169212b44e680eb1c9d081e198820682cf0bbc76a816685df07ec071941706de1a1c177436f891235c465c82311ae504663b786c702310c6629a8b1a85df1224256876d259233241d18da482cf07ec07194170912059c256874b014d081e28c821d06ad07ee0ce82ef033a2f3a0becbbf0d0e2f2a071c1a903f6069422581fb02fa06940e082071f360694071848928be51f4256876d25922a64035816b17ca064c66741fb8352038c24481fb00060c640d2836f0d022a04567823115b10dbe07181a5063207ec0018abd14e22abc558846706dd0c660fd8003034a065c24b41fb840e517c07181a5042e07ec537821709122a741188a9e83f7081c7cd81a5042e1ccc2f28a4f01fa14ec2cb81fb076252a211dc61b1ebd08c623389b683832ac40358dd482cf4ffc24485a514f1038e2ca8207046250ec399850506320cc432681671db6167c23685f3038214749b7949b27aa08ec06080e284630c641184207832e06a424482070d121a1c2db839d1cbe06941d28115293e1b5434f8e2109c60db421c45b7840e06943438217155116ae24484ad0eda1d646d793f71b19081e2ca8197035216ac1038d7c8b5f34cc3418d308b5706940d48217153116960b28d7d0c8a35c41c58d748b2b16543408003034a2aaa2d1c3b9071a122432387130e921d6c2cec3b9059e0db433493788b2b) (ReplayFast.packedGroup 6 0x1a0400684c31ac638fc65081a50d562e242a887cc809b00bc032835d003a1a04024808d098a013c0d2842d050201340478081074e20b464c408f9c6e01bc716404d97062dc458b852516ce09b41aa804c811b0124017806500060d7400e8681001a130c71f8ca1034a2e24040c26d11f2072c164830080cb003400e86870d020a44017401d805e0124006808f003a0194046835d010213b469a8b291a4e040461d4081846a34b41be8dd8803b0034046802f00ca0d740478049013a131410d801d161e20b4632401d885a0a0404093df03a608ac0039475003a35ba040c8150396020204ec00d1aed023e00681a5011b013c0354081a38a1e7c9e083c4809b46bc3969222805f0134027800d01620134046802f009221dc2168080811b00bc3408049001a02c46918049005e1a046658049009a00bc0ce81a50d0202341e68bab162e131413483fd19310236024802f0d0201340d2819d222a21dc26282650562072438d92c9011a0a2460a83a31ca1023615881c90e364b24444402f809a10b400680b100ca00bc040c7830ae21dec97785f3088e11142ae8219003612f429d811b0b9500be024800d0162067401782c31a6a2efc69383451a5100be65c8c4b1ae20694109802f1671019602481c6809b0034024804d0162000c26180810d0212a46b18e3f00ca52840d28b8911f232843af882d1ccd0206024800d1bfe33546ec8065011a2faa032c00d0092000c0ce84c2809b14c42754049801a0124a2a8451009a085c268404d80920034a2a84510d7202ec76a804d0d0e327c71e8907034a2e1a026c00d1bfa37646f28c670ab61eac0d28b54809300340248065009a085c551406b956a01ac6ec40658092013c024800d09a201ac1ea8d768093003405880490586045c0d2806504ba01346208d411a962cc418a8bc480cb00340588049058605f403282ed0b0234443438d510f3a351a032cd2d0d0e3582024c00d033a0694024825d041e2da40268bd91686019436292c919860e8c6cf40659ff21a9c64980951c5d0136269825f05b60b442bc809d25ae208a024c1a5033a012402684a30c3a0bb42c087f10d0e2e042168081091e36940328b2319de3404460868e8103304c6058b0700df122c416406587461e743698b6f213638d2026c0490d0e00346db4049801a06740d28d7705da1fc42c0887b0c3a128c21687f3009235cc0268b4f199e20cc6eb404d8f3a230458d86c50a69012643d8be9105a2bf2006c04900ca038c0268329035e21f4037867d001a026454b400d80de019402681a1035e0ca4024800d01c619f45a5846b0f0a0c341a082af07fe05d45f0406f80ca0134194887d035e003425380e3001a01340d081af009201bc9378769076a029c3bc406f914e36b45ee8ff90d8a0ffc0478dc2809b0124006804d0d12163a026c00d0092163c3408dc280930134032833100921a0c037887d010249bc690408180de0194198887d035e0684024804d001a038c040846d022602645448a59045e2a2a040c68301d62f2c6ac82cb1aa101be0248689009a019400680e3010201bc0248689009a019400680e3018e16bc6948b2908da349c1178c3a810304f41d282930b5d01be07180490d120194040846d0fd21224074404980ca0134198800d009221f468f4049809a00340378048818f0cc43e08ee31d1e1ac4287844280930124253406f809a0194198800d018e11b468f8f9f0d5617fc74782bb088a0554a24404d81c6013403780d7027249bc04c811c82730034026806f02721a0c2448793155104e62448793154d035e037804d00ca003407180d7027204f623681be827312243c983a481af01bc026846b00ca00340718489018e11b404c94ad0835031e006843c80df06bc032804d018e1a24037846d1ae635c41178c4a818f0194026846b001a122403780c70ac236b2063c46d050a154462c8da30f56365a026c06501c6031c344868301ae07ec5a4926f08da2da402640d7835e031c34480e31671031e00688a680cb035c06380e300ca0b0c08b8a83177a2c9c191811508d61baa089ca2b15f22cbc1658b2c81d72a4c3418a9480cb035c07180eb00ca29bc5d78b19014f0454235819880cb03ac05380d701c61224032926f02261e4c08ec46b09121584550411389122bec5a08a2d0646045407882b5103d019606b80eb001a038c089868315522d240328bde822712245ee88a7154e3704191811504f103ae0d080a681af06bc053c0e30912035c06380eb0d1219f459c80a7157a1e4c69a40a781c6029c06b80eb0d122ce408e80c7197204e43af80990226292209cca9902722efc69486d91875047607180a701ae03ac0638333037d03ae06b800d01c6026455340d781ae03ac340800d02331a246e1410d8d122c845bb8b050f3a0a62075c0a7001a03ac23f875f0bfa0a1436f843301b20b449bf9311089e4f92075c0d70d12029c00680e309120d0c0ce83e9198e03ac234810d091204646d1410d982215845e440eb891203ac086811d1a9e32342978e28823b122408cc2311b2d04366d183a30da61b1c7fc82ef192d03ae1a18bfd295a220206bc0d70cfa03ac0068cdd033a23dc6f6834710c103ae06b80a7001a038c075846b033a043423f875f0bfa0a1436f843309f2036416882f126fe4c4422783f301ca05dc36587451896))))) (q (q (q (ReplayFast.packedGroup 6 0x60c0f680e30382035a11ac3e90cf6071a0e0c78b289a046c35881c101d507b602083d508720a440f6829302360d543f8827481c7060c22181a5046a3a1c79286c52592038c10d83a307a1038e79286cf0f6e1b1c38e82f701c620340e0c3a706aa0eea071c31f01c6069408d842d0fe2003430e82ed04be007431d843d05a20b74157833b04da3f640e0423580820fa41f587e50d8a4b241d1825c83830b041aa81c083db0d4c3e0829306aa09d20c1c443034a01040c186d30d8e07b41ea820b8fca0fa20f6c6851e4a082a0c1c041035e1514221831f034a0d4c0c187c1023622b4087818f093209743428234830701040f68685030507b61f4839b06aa07b2221c1af023910f62a885c30cae179431e815b0c7510e6154867b053110ce05b811c83af185c2fb8e8f04fa18f416881d6830701042a28189030510c6080819d001d109641b83768843125408a85f08007000c3ba441d800641ea0bdc00302f501060018040801f000c00743cb80060f2a20dc0031d2510260018ee4880f000c63d4403800631121ffc0031b650ff60018c3087db000c5da43eb800634221f4c0031c810f560018b8c87a3000c71343cd800639921e0c00319890eee0018d88876b000c60743b180062b721d3c0031b550e960018df0873b000c67e439b800639a21ccc0031cd50e260018c9a86fb000c729436f8006305a1aec0031c710d460018df8869f000c581434580062fea1a1c003178d0d060018bec867f000c55b433d8006380a19bc0031bb50cd600189128667000c6a1432f80062a42195c0031aad0c9e0018d5c8633000c697431380063592180c0031acd0bf60018aa485f7000c51c42ef80062baa16bc00318ad0b3e0018ba48597000c64542c980063202161c00318d10b060018c948553000c5ab429980062e3a149c00316c50a460018b6a8513000c599427580062df212ec0031cb508d60018e588467000c5ba42318006392a114c0031b4108860018de68437000c675421980062c7a10bc0031a09083e0018cf6841b000c66b420b80062e2a103c003180d07ee0018d4c83db000c70f41d9800638120e4c003183d071e0018e428387000c68541c1800631ca0dfd1590327458c1c0915c82e7085488192dc811f000c701849d1ba206ac0d88b5b1576023c0b98df501de377c1aa915b1f96064c33980dd083a1e1c20f41939ba237d46ef8355007201ec85741738006380c12880031c06023c0a883bf08f206ac5ad81a317e212741d980cf0192377c6f58e07068e08bc66d8c6d042a1d748e98241027a4b7428692ff04ae05cc218408f8006380c0d58b5b093a023c6fa8479077e01d47038193019e377c1238deb045e31b43ae91d30481064e001808f1bea0944701408f8006380c24e808f09720f249db80cf0f3e0f141208c6c811f000c7018479276e0d4c23e8b5b1bbe4f043cf824118da023c04a83b30325023e0018e0308fa2d6c6ef8c6d011e025487d419f89fa0f920c9d277278243ca0becbf10cee2fba0bccdfd0cee37ea0bbc64f0ca2006a0bac2f904d20adc815416d85ee0fac7a8415582aa05620b3c47b0385056619893d082ab1cf4a25413d85a24d4209dc0031b7d04e619f8225044e4362091c003023635e208ec0031af1046e00181b1008236f434280c38362030c08cc0031b75030e0d880c3022f000c68e40c3800606c40618b448227000c5a240c3800606c46d98003033a06c40718c7b01d604040898ed50006368466280c31b11044e00188f918ad03a600180e8821b000c7ed410180062f6a075c0031b2903a66628da103a2315a071c1b101af02dc063c003008236f205bc003016d030e24a83a3071a0db405693168177000c65140b78cf636fa058d0b91e5e4a72055c0030185029e15684dc8147170c105409d800636f204cc815069e49ca047ce0718da15646ef408d8d0a19ec611406f800601ba040c5570aaa3182037c1cb18ad01ae0018e5c80cb0cac66c858519a1018e07880ed1705013e2fb8810809b05941a8404980c6048a017c6410c86143409f401d8c3a4c9a006c2ed0b26134c251853d033e1292001c01d035e013c017800d081200bc00e800d035e01240d0926f000652844518adb151e06a44168a368093003419b802f805e00742f5800d03520264551402f835e0076026801d005e1a0408c402f809a1a24024801d001a5154176810b0162160401782c31792353c3ce8d44805f00bc024825f05a21b7c0268689003a515408583d905da160402781a5085a0144087810d00ca153c7198cff0f3a3932032c6df181201bc608404d803a163c0268049001a51540588d10809b00742c78049009e0124017842d00a2043c12f82d10dbe0c6c0859455003a0694026806b00ca375c2a78be480d72ec42a78cd280cb10b4028810f04be0b4436f831b0c3a128c0858bcf0a9e13046f1404d90f60a640268b1a80a3097c16d857905a2187417681ed081e17ec330404d95fa02ac5ac4049805e0074006870d009202743448d5f01623b6c35580b7170a1544114813b19390126006801d05020b0400e800d1bf61c34017822900d606945aa804919aa11b46f2822f18cd01265aa874306661d32017c0a3003b0124017801d0d0201941ae804d0102131402781a509da2cdc6a9848b00a102060268049005e0194001835d003a) (ReplayFast.packedGroup 6 0x3b41378b0c82e716b40d785eb08ca0dcc092841b035201040b9818d02f60b3c1a7826f01da45ac9f09124831b0ad41eb818d022505ce13080c102e5063623b85df04f21b1416392c90e12063422f806e86e706bc2f581a908ca106c1e081130452040424c832304f1089e09d80410cee02720b9c21506520c249758173043e3212039c12b00e5089607680ef187d088e1b9822321b6089487842238446089c8e7440f8c9203b435f43af8346119408c86b90342068c19fc433018d020e005801301050ac603d81b2845f08bc158833e8743500c0d94109821206ca1c5d48303650dc6909835586aa06ca1a3c3bf23a50cae14182fa861b15a42c985ce85f718743f7841e85e30e2c3624283888e3d8a11cc49d075d026623d864b03d602c4a4184b106ee135c26a809883d70d8c3cf84d080ff194c06381b100fd03f68b39067070e456a04cd31d0022004c409407f8ca6031c3b38239036a0afc1d981ab08f6120c0d18125284203f42e785d100fe08ac2a8856d0ace14ec1d087bd001e0d8c00f810705a20bc416a8725190a4e2498381eb056e02646bb42398ca6031c1d980fd0c2a194c06383b308f603f411c86610c66174211cc653018e0ecc07e82390ba107ae0f591d5022a01ec6bb840f1a3508e632980c70a760b4407e82d5190a078c007876728424f7c18683b3047107ae8b681eb22e508e611c82b7056a344211cd217016607ac8f940fd81fa0102117c2b7056a0c6207bc19305f60cbc07b83b083271074195828881fb064c07e847b045e0dc432d81c50ada17cc2778347047206c400781ab0972128424187670742470c1b1810707761084141860906be130c23f81f72531108624881b2877701e49af4371868e064c11c80c501fa103423d86610c760b4416a852b0d7a095c41e4239868e064c0d8800f035603f423d84b90942120c3b383a12386041ca018283024a4754896422f81fa0d1c2e940fd8b864b041178635032611ec313941d0a760d1c1d084b90e7203f424191c30ece50849ef84a10b0206c4083800f024a1c941b88609047207ac23f4371a71202cc1b88115092a35dc62a86f919850dc60ff91268327064c2e186332581064e1a38483238606cc217837125821e7c21a8347090604240d1847d086a10bc1b892c10f3e0d1c3b39421288602cc3998107001e120c1dd8887032618c424781bf0c12080c200928e881f103c5868b19167a2d04132835501e2451a207c4bf1b22314c4778cc0877746648c3838123250e5e1cb915886e30d1c2f985fb0c6e50843b388df06e203fa1a3c3b300810c569608040845f17ec27241b389be35bc0d98d8d09b60eec18a8d87093a0ecc26f8d6f045e1324228842b00ea2d946c7844709b20c7e3f5840e862b0eec0d58b3b0766137c6b7822f17a2132454d831f036636342108d8508f2114421787a91b1d08be0d183ba836736041dd84c70366362c44f8cbb284231340d18bd103562cec18a8d828367131c1dd81ab1676068c5e88d831b020d1c1178cbb189a0c5c0d944c789be35bc1dd81a317a2131c6c744df836a0eea26ec38d0b0d136e3428d8a89a317ec96044c7898e062422884c983620eea263c4c70cfe362a263c3b3077511461dd84511a261d9c263445197a22a6c1dd867b1b1a0e842418d8508a2361a263c67b1b1913161b38c4706c9130e9518401232d12ee1d18228895f504409e40df8576037a256cff925c21802255c06d0f110f2e1e58336895346cc32a91b6894f0be418182c280df01bc08b44a586860ccc0fd84c10abd125e10a80c9019e203c09e825682bb1cd40ae422d8f5a1bcc18186570cea08b20c9c193111512562a6811517a9036e06d8d9287f305dc28e4001800222440fa889a827311ec02040f382723ea2023c04707f101ce07980731651011e0a880472599119e68f80ed08cd12468af91670702456a247d29725560e04940448ba32a498409890b6889b495c92f83832149064e226819322b204bc8c341938702064c097919289131224106832503b11226190831d03850cae077832a817702ec16142b185620cba241c49d0856137a152c67f184909f633b8de083e30c3c13e85f7054907be1ec8b7683d307a482f911103de44220f4c1e920ae07c482a41e9841207a21ecc3d905ee0cec38d871d25921b1c7a88c1119fe0e8c726428b9fe61362032c28b00ca382223fd201242210048ba447d80f24d82236c08d184111ae39091c309b1101e203820d06460d02145c065051633720dec2e90379061e24f83930c3a061a234c3770f7a14b426c44679a3e03c45bf44658082027434281a102390d6e1ad909688c7425c9168385247d115e3cf87e088a70ecc6354451856603c437d444da332499c0979162889712dc14ac2952305095612a844b0ab214e2225c8d91c8d1126588855716dd10f645d8b9f0aae2ffa21cc70717f910c658a88db16d90f5608a8bdc860f0c1c0fd4293855e06d40d08f6505aa08a414980a501120b02183c343015a157a160c101015a0f02149c2af036a08a40d0845303520a4c17e8113013a04042f585df0932106c26386c485270abc7b28307036a045a08dc11b057d097628085070ba5037e06f8603029e1ffc31f420b9e4a082a0f6c21f012107060d2812283070b4c77e40e384fa0aec2ea40d788620bf40d781a50886)) (q (ReplayFast.packedGroup 6 0xc2443e81b5018e06a415c82db06360b8416f82cd039e01fc0fc8233090a086409e809f019e174c2e786330b020a9c13393bf01ca037479284610d8a121c9648101032209861608228846706bc184887d001e06d406381a905b60ae40e7860508520a9c20d80e502263c943648419056204da10cc551001e3a1c130843702ae18f42f2826b053208cc10c859104cd09ae18286570f6a1a8c37183a684cf0a441a7823309ba0862130c6330c5a14ec1538fc702420374745425f854e022c2fb812502ae3c840904253856212fa121c3a5076a0a1c1e6423f850e0ffa0f3c3ed050e085a026c3b9009a08820edc2c3066e152410641cd812a156c1cf41bf827a4bfa066c5d9019901a623c8068837b062493f41b385ba0b44257419f870e06ca0c6c383036506261c081b2824f12640934145828a0eea0c3c4530585013624c804c80e701cc0ed405f8a42017a0bbd3c108ad05be006846882d35124472416781a202ca0aec5c3033d0506280934282631d9c0204127864a094a087c33106ad03fe0bb86e080bf017c14d81de81fb45941cb90d2811f065c0d5836e80f7199473940758a020602038c01302d101860d9835b22de118a00dcdb5001b00340d5800d0856128c19585eb001a515408583b30036097c16e80cf05a201841c98e9b07ca090c08784a30c3a01c40b38d970982331a038c5eb001a515408583b30036097c16e80cf05a201841c98e9b07ca090c087807102621a141388c8e80e300341d98da280c3003412f82d1072610ac23d840d25e6509c2fd8051808a4e0a00dc00d28aa0e4c21584a3003612e402885c71d360182028c00d0856006c3f89455072601ec30e8641277a01440a080751d3601c4007405180f61fc4006842b0c3a18ec00d94550726014403a8126803700341c9842b09461874223831e801b5154063801b011e1fc40068026803b11bc23b8274801b10b403d861d09a60034176825f003a18ec16882dd02ba3f642b785c51e8202c2047c08f02160402047c3c10216006c03d84a30c3a097c3f8800f04520e8c36986c70f5a12942ef83a70226180405080fc803701ec2f5801b085a1cbc086808f02f603fc1fe855f039607f4216861d004e134c006815d0c760d847a340ff811e006c216872f0c3a009c269800d0c8218ec0ae83612751023e2f5811c803701ec2f582bf004e01ec251861d09a6078c176825f0b260b6c07f853d00360f0c3d0863305f501ee25185eb1e3a01ec04782af02de134ca2687f10216079c17686390b26006c0c380e981d204720c3c1210a2103a6074810082f709b413483fc82df01ec01340fd8aa204f207ad367077e211a047c25f05a20b6c176807b1e3a1874047863d004e134c07a408f8a4651dc00d8593004d01ee30e842b00f607341c9852303ce51549d3407b8c3a17ac215945503ce097c16d82d105ba042c1c9876701fa05bc31d86410c06023c1f292c7271201ec0d5848d02622d620b7c5230a7e180c211416782621a14138826b186904c665c82670a263182087c2ff09c22ec207ec25f05a20b6ca2a84a301fa0aac151863511ca3d1c068884880e306cc1b1835f0a5a4c6c39a807126f903f612f82d105b610ac0f383930c3a023c7c693ef0c81023e14e863b0a464cb203dc3930c3a079c0c4818702ce18ec301829f04be0c6ca2a876705760abc03d82f7011e08e4087935b001e1b9c058807701fa0f640b6833b0e361a149648d010746393a07ec27300ca37040778134811f034400781b306c603f4a4180ef0d9a01c4032937c80f717ac0988189057605bc2f581b70576003c2f581870ece023c18282af036601ec25f8d7482cf51541c98523274d04c6215811c804f009c08c40e1887a10e204cc2a9067a0cdc1108351074a191474382f10d35022e11f8131052901160bd80d100890196134827319fd011618b86df008205ec2588139062e198409c804102f60c5c1308045011606ac32592f30aa215ac0d181b100a6003c04c80650ece041a04cc0e1072200449924065847e04c42254045808205ec25b83170dbe022c0df804102f606cc0d5942102720c5c0d880c925e6003c2b5857302ce1d9c25e81070c824e14291852905160634022825b00ca0ce403d9062811704e418b8661008205ec2588139062e026432581bd04f21184979856b01160e4411e8009118509e60bd80cf0eb9026602082610362003c22d81bf036606aca10875f0ece07ac31a93bd0132520c07e8415031a4df2130c041096e05ea11fc8a90529089e22681b283ff04e418b8660837f06d402040b1816206ca0bdc0410ece06c40bd81b5057d05ee02087670ebe06ac0d88107001e04e418b92f3090650a49778167284206d40df817b0a4e18cc29481a30366089c81380b3024a1c940c681ff07e1089e3e4818d270905ee0da81ab02f606fe37388e326863d040d18009000e50b4069417b82f60dec3dd821082f704ac083817b03650636233827300e505ee0df8073110e0ce44454131825e04c4833409d870a06ca013c0c70d0a0474020809d044e22840138173835e0bf2013c027022d040e1b681b2804f16b40d785eb065a06a4326846500820dcc2cf841b024a05cc9b4932b1ec230b40098007020605ec184821525fe21040678027203a08fc7ef8108804f009c13f83e482f70754037912122d6) (ReplayFast.packedGroup 6 0x136026839a819b033433d831305660bba049c0ed04161b1c38e82c5039a09a404940cd95560acc18040c388e203bc1dc8493022a1dfc36986d50bb6106434f83d3026e0634202404d8cf60e62017c3010cf60c6200ec00d018e194c00e8019009600bc061947b2966033406b80e3023a03a402681a5019e044c078833921ca0b5c04a80ea81e306340c48339213217243198f0c81d30a5c19c80d12126067c91785c90c66056a071c00d018e194c00e804b005e030ca3d94b301c60d4411081f102064952071c0d7019a00340638653003a0064025802f018651ec064814f023e038c0bd921480970ddc8e1948d0095038e074810307120f3410b80e306b903a611882cb041e0f44071c26506e1035e01780c32966033400c947b001a047406b93db01c60ce4068806081c7034414e40d78256038c06b925881c704ac19c922301af03440af80d681bf45f419c9182819b00bc061947b2966003404c8437083604948be918323120ce40f840c3803200bc0068099057616a420d800f086e03441589072809b034400cc02f003a013406181d70b9e174c2cb8018818700bc15c801d055e02640748195009b01340d7804f0f3e007408e817b01d60e9c1aa9220809b00bc4508099001a0494026804f821e152c279404d81320074006841b023a05ec21b917c805f00bc0d2802f035208bc04c800d024a106c00e80c705fa0afc8bb804d02f6043c10e82b109e60344837404d874a0d4418c80f1058500be04c802f036e0134157802f001a05e408380f7003a031c04c841b024a4494027859b09ea08ac3179121040644ba027c41b01ee013c1a1855f07ae0c8c40f404f874e0ffc07882d6809b00bc08380f7001a026420d81250526449a017c00d0b5a030c221401d803a00bc2048099001a031c3228ed5003a0bf4017804f080e106c02683a505f209a4121404d82020f5c0c792c90e3605d4026404f809e0832026c351009a0cda027c217073a0fb410d8575041d00be00e82fd1daa026400681250836031c19681a910fa15dc1498113020e064c0f19125026a07d4891401d834a06bc00681230576037c00e804f019e00bc74780fe805f0c3c16d813d02da0a8c2b485c9005d013e186813f019a013c31f401d834a06bc006812301be0c3c0a7801d01c608ee1868121918a202a00ec0cf001a06940d781230576031c089830501d60c3c00e814f01c603fc16d813d054e15442f286570f621ecc3a98745074e0d547c040ff8f8e1d74187823b01fe0484781416d8f8e0c3c16e813d047a15a42e482a10881058e068838a8217488c173922c813301040d081970216044c0b182e102da0f2c04c416d85c206841d7819d032e044c0078403074e10240bd816c85c34f4c0ce810b029a00fc0d3858b01a210dc0bb838a85bf19ec1f442cda142495404e925a858f148c29f93f1007e0a4215bd27b254a062494842aba50a4ad40c4929a855316cc14c428d851a42fa14cc29924410a9632a8d7c853f37a40568bee853b429c92c818d24c10a6e93b90b9031a4a3214ac29524f50a36146927c82af055c9164299a12a06349154295a522063485e429189b2056474d428f8ba212ac084418183020f7c265821f00224c6a0f7c28f03de37a2147c3d9161a2c140e88b20851b0634949428b8c721172046c08d054a11b20bec17d17e50a260c6919284ff4a54860818d24fd09e60cf90c084eb067c85e4273a56a4a6c04e90c484cf431412fd285033e4ad2129cd971cbe156c6464233a18a4a140c6929a844b0adc129421f899a0e4210cc431161a156422440819afa0204635855707de365a102c2f705ea2c320f9c225161904ce3cf82eb06c6132c0f98133040a0bcc2334205a63204b404e85bb253e4a4489c919a826707cc1b1850b05d61e7c287916f217604b4099929d254a04ac07b81b500e612cc32e80b325520a3c32a8b350e4635620f9c2eb22de04ac07b82b103e612dc86141f3825603dc25b8363025603dc2658365000e0bac98d83b308ce170403041f1874a0d5419b41cf82f6083413182c2839b09a41f541cb82060eb200ac1650029070e93392570312497a0c8c4750f2e4fb40e6417f89760f020bcc1b505f90006000820502fd056e91a8655246103e613180f882af425c0c6922282870b449c340f98396001206ac4b706aa42ba01dc0370076060a02ac0551bc5024e33d81c280ab0d546ea4029808a087a002d1af02ce00147a380052362059c83b809d26d246aa002c00502ce41da002c157235606348d4933d226a00140998639234d00160078157235606348d4933d226a050c8b580d502b6469c0bc80292766435c02a916f07c60f241f083db286a46dc0d2828d066a0a2419980f9012600120abc0b3096e055a0bcc4b70165055e293862d0c6646e40138157236a170c25480c682af16043348425027503c618181cb056a03c42f494150afd01ee0ab81790cfe01ea0abce770cca37fa06ec5652635027e12e92e2810f073c0da8101057207e443e81a9035e0c2416e800f013e03740da80c706360b6c16681cf0dfa04ec089849b0322097c04380e5047a52949e2841b02ae18fa0c8c1b510fa07e41e08569013e0ae416d8ec301a203149c580cd0b86093a066c6430c8203342e84087810e033c0f8880501610376427813d0196033c0f9409f835e))) (q (q (ReplayFast.packedGroup 6 0x461c8c98189233100be25b8018804f02340be4019804e00ec060806f005e023c0db8041009e000c05e80930032022430b83590bea021c3cc403b811e00ec020806f000600bc43f408f80de0cfc04780f10131023e037800d067d021e04781828077021c020806f00060cfc00c800d061a02a409f80890bea405416982db05c600ec337808f014613dc31e811b02390226054823a810f01040378003067e006418680a9027e4d94090404180de0cfc020806f009e073c001802f0032003440680c70812003c253811d047e0402020c06f009e073c001802f0082024c00680a1045e003c043812903ce022439681d3237e11649ef828e81130104094802f000a02ac14380888143024c006809980de0702049c06f067d021e037804f0006083416183190b4203e2037c1af05fa031c02783c100de06a40438113016e0b5a037c1170142031c02785df0d8a4b240374089871203e4193404f811205cc001804f032a0cfa044c003009e065404481f9067d0226001804f032a0cfc08b80c70352044c1588477056a103a027c003009e0cfc0d7808905fa00bc20d80c70352044c23b81f90332045a044c0c70006013c19f81a9022607e40d785510132022431a85d111be166404940898132000c027833f065215440298089015a18a42e882e305aa14f429d862f202a0fe2056c099011210a4001804f067e06a40fc81af0a8e170c31d84bd04ba0fd40588071082d0226001804f067e07e40d781a901ee044c06385511e4a1b3c3db8089022d0266001804f067e06a4089832903f206bc063855126020b5431485470b32170c04986430c7a10a4390879f02120314778409388ee17940b0826b076212b4197406f805e05fc080402f83420cfc063802f08ca046404c819702260c140d08003075e0104302880d0b1600340a693d3034e00fc12e85d3021210240e7827b03b6100c19d871d0d8e082c072882107e900be037819d03420ebc23281190006162c244800f005e065c089811d008209a4049855e805f0674232811900de065c0898003018e0ebc00781a10b1612240178237023901be0ce83af0342073c08682bf00de07f2047d40f0ea2174a044c601074d01ae2c884dd17ad01361dc81708097377c33f8e48803b1a4c1b3821f07bd00561c68263024d000e1d98003022603a40578041009a00541d980e9023a0ecc0018089022602bc02683c101d60d2416b40158176005433d80d6802b071c0c8838d00d5000e1d980af009a03a42538645008206940cb80e30cf6000c18e801d017607240e3806b042609940e8855b08e60e8c00a82af019a1b4c13b8311045900760718003063a06940078197015e0ecc020804d003a003428f804b015a03cc1d182cf068a0d0c04780ff042609942ad847302061c747d3818a81e7081c9bb837c815b0ecc02686d725921a8438d80f301fe02b4165824503f502b61c680ac81ff0b3c122834281e70b241228332815b02b424c800d07660eb408183fe8007038c0d2800f032e02bc32283b3009a03cc00e8089001a120428f83fd0006083c10d83ed07ae085c2af84730ab60e340b2949f05661b4c99f87410f5a1c4c07294250ed60edc1a9814881e702bc1d980e90865038e0cb80e9015e0ecc071820d011210ca071c2210682126419b838d049202b41d180e30dae003435081cb06a1035e11080d7066d03a61d980a101d202bc1d9822901ae03aa074c3b3009a0b5a06bc38d032102de43280ea815f0ecc06340a18352044a044c59b06620ecc00e83af009a010406480d10112096c16a821d26d202842be85c90a0a141c98993110cde0e2c227844507ee053c0c2863108363d94204917f059a063483740a18766013406480cf0112166c12d82d50b3602847b288070c5e172a050c21d003a0ebc05081b7116a08bc15f81d501e60b5a050c5190039013606780c9015e0284026859b037d0136057804c81430ecc05080af01d202dc026c84f009902de1d7830b036d02be06480cf014201341d985c5067e0074a17843b02d23bcc0f0800703660d6435881b68143021c02683b3019e03240d081a901424bac2e293488143031c0d7800f283a4c1c40380af0201013606880b70352125c1d983c1016e028407f800f05620ecc087804d210609a418c88b502ee07c4843404d821e02dc0cb80a101fe003c15884970766047c0268307116a00740bb80e301ae4242026c3b301fe003c05b810f01420ac409188b5003a05dc064804c823f09a4110811f06810136026905a8247065c00782b1076607ec0648343023e4162087c0ff001e0ac41d9810e823f09a419b838d049a161a087c2b50502048a05bc0ff001e0ac41d9810f016e0a0415a811f02470afc84782690239047e24b80ff021e003c09180ff001e0ecc24b82b1034203241309056816f02dc043811e82470ac41d980eb04520e3406481a102020b042c3824d20b1047e1d98116816f0ecc08b83b301fe06dc06380cf0f8e04740a680b6821f0ecc24b83c081ff0ecc0d281af01d203c4006812281e3203400e40ed842a1e9c12b40e9876606bc19f40af822603a479286c5259208a409d82c1015d03a608980ed022d038e10681d904420cdc12c834081af0ecc00e80d70082038c1aa867b0735038e00e80d700820b7a06bc39906aa071a026c041035207c402683550469) (ReplayFast.packedGroup 6 0x1cd4017808c8067001400f8013000200bc2dc92b6802b00141b1801a802700141b18001000600542a880290026007e001805107c9005600a80d1005e099a00ac5bb0001002e2e085b5249d0016000800300164b8c00a801d09960014009c5c10b6a493c3cf9229033e062484e873524650016000800300164b8c00a801d0026001495e8505003d00ae0418f7c803f00bc31d4005899613a42dc924d248e146c334879f0a1214149128005249606e42eb801f0b0618441fd810306ee48ba00fce2d06aa394200ec5b10b7e16ec924401580160004067800309fa13fc3e18315002a0954037867f0101005603784fd0026433427f83150006033c3e185030a02002c97184e900020534025801506aa4a2c2dc9226802b00541378903000a493c92881b90a36160c2f7401598ca19fc64c40138006002c971800100261e7c01780148027004c01f801a8027000c01f800b25c6132c00087350e424c6c1bf80410026001c0568105001e1a949be400b899a132c00180ab0016043c98882d1003a04e400f401d8006002c08780cf01564c4416e82d1106a03c401f80010af600bc00a8117023100568b7843e8017028c0018e9b002a02e400891a1021e0cc4326800b26d2470c12b82e908250056366800b805e002c0018e9b01d200fc0b1400b8156193406783650012001c8d0802b0d9a002c051846080170d9400584cf00060f1c00a840b021d0056175916f0f3e000403085bf04e50006001802f0002091c00a80cf001b09041e28c58800300bc0008003001a00640b1400d8002000c00680f10b4d00360018001015a003c020804f23861bbc9b493cf06d60054006858100de033c0a1803325ba007400c8266803b365c10c825301c20e3424c83ab0e921b1c7a887e50c42039408640158002000c014937f261e0cc40748015274a15ec7418139038a0b540178163279e052a00ac003000200a49bf930f066201140ae83e50a0e005400dc02f02c500569b480ec801b006c03780031bd2365c1c680010b02013c5f7858719b200bc00a806501d6141c280850b003a0c5400640658036000400192e306c60074014930e803b006c123800300de01045ac8d971bd20e340678241050a061c0c88d7c8037000c00080d1005e005400c838a802b01bc0018de91b2e0e340008581009e2fbc2c38cd900822d640648499019e0dac9b4852d01e20eac0a1930f0e924b743638797030d0036001817705d61e7c0408272800300340018d97005e03440008247071602349b4801506aa4a0c0fb91fc802b00bc05680410002091c00a800d01a20e2c1bb931b003a03249b4825b0006013c67f80f10035007608680c7054201c2000c003015a003c064804f01a200bc00a800d00de365c0678001071602349b4837704b6007403282b107ce011412080d5023a33fa000c003015a003c06480d1013200bc00a800d00de033c0008123056241f410190c2803b4ea414f81e880034da41bb931b04b60044003836706ca1e0407f821f01ba0904032948500020072032ccd904da30ca00ac02f000600a426a84cb001a01bc067801526d214cc04c80d10146038c1c5827306c60d9c12380cd0012001c12083910056019403d82530206088c62c40658c960f7432e401b8006365c0358e4c802b00341ba824701a2422c046400d800600342938529005e034405680c9001e096c8878cf90562417486383a9216d003600a843b01c618bc316800d01e201bc00180d1015a003c092801b09160f5408180df1bd10056001806f019e021c047853f0a021f0c01f84ff062a0054017809901a202b402780410236003c10282af012a523407a81ef091a089403240959b2e02540858232802b01bc0018d97009e2fbc6f48e0919b200540c3415199b2343c67c8bb71a0e20ac67f40958f9e1234921406b80d639ba043c095010e000c6cb80cf011e14fc28087c309fe0c5401780d10082055c11983390432042e12a83210cf6511c65340958192000c037804116b2021c12d9105000601bc6f48d97019e023c29f824109fe061c18a809504460fbc87e83a9219d037691f8353212e02bc04e8fb11f66042c91680c1082603720a7c35517a505360a686850cfe398a0a6cd7d0cee37b20a4ce7318421bec6be413f8d9a174209ec28d05520a52090c12122c504ee8658279216504de9158189244104d695481bd252904a694b92ab03124a02093d1ff031247ea091d23f212e0274916408d811a48fa090d15d0312456208fc0e701120b9a073d16f06c60bac1b284cb01ce0e82025c04b0d0a09f208ec0c1023904361df810c823b02bc1a3411b89fe00fc31f4119a48616c492041178b7e0aaa089d277251a062494e4019858e0062087c2910031035606a801880d301a400c410da3c60062080c283003103fe2628018808f011c00c40f98472006207bc1eb003103ce235801881e305bc00c40eb82aa0062074c1590031038e26c801881af0b9400c40cd89f60062063c1510031008e01180188183127400c40bd884e006205dc42f003102de2158018815f11e400c40ad83620062055c49f003102a60cd8018814f12e400c40a3896a0062050c4b3003102662588018812710d400c408f80520242046d223033e425a014c02901b102261288018810f149c053406f836a0062027c1a3003101060d580188077)) (q (ReplayFast.packedGroup 6 0x1bc020804f029239b40778b90805b42ec09d90ad0b761954007cd9706aa39b2005c12d22c6067c8ac40058126003a000c00b016e00041bd8005042100ae1ea8db4801702dc0054027804e01ea005d48d0001001600080b70f7500060168005006200040059185020600ac319918f005e460401b806f007200cc18a82a5231500e63168005232218cc8c7806f00fe35f432a918b0b86038c8c686691bd9002e01780310002460401b802d00de02ec0059192806f0ce48bd402d800a00c40178001230200b4049800f00de02dc05d803700720ce46d48d9306aa45e201cc0411bb237bc5aa835501de44a201bc041012602ec0214001805e024c0078005016e02ec01b80410072013c01e800100ee2d0c01f80439f96054a01fc2f7007e04bc19c9146807f12fc6d4403d817604545eb804d15f500e602780b70072024c00780bb01b60d546d440398126003c05d8115009e053c5eb40018002089a01bc04f0126003c037816b00de02dc6bb402b805e00c4002803b000a00bc02081c30212024c00780bb025e00ac0904035812602ec0988733020d00ce27e81ed0a7e07fc06c4031812602dc02781248017040c02a400186720002002c09301760074017800f05d645bca3d86930016216c09980a90009006e00f801a804f115408a8026805b461c1449070800b02dc049807901764dc40024017a2c617048a44005805e0012005d16300164572002c02901760de400b8043272a00c41b484110009005e02780ad26b604942088016805300b40144031809e02b4092402d828e013c05b83ba80530de40844025a0e246640cf91868043470c2e8400180020a6200cc0012332446c87a9279251e48142908085049600c400c401f800216ec2df92388037000491d85c125490046039846704e207ca004c00100120a5400893b70166007c100923a8023006c05d8010803f000485e401b8002002485e92a5013a4a42004c00906a6006c133802f0036002413a92a48037523405b80028013006c00f802d0012000493d400985ce030401080ff0012001c98d834d09960d8c1ee8046803f40f47fa85010359006e00d90b10006007605b801c8037007c00d402183021a4a00fc01f048e08248ee401f805e007405e93b7041202ca00ec0bb0d6d006e29b825f005e49ea00bc015005e034c9ca942b09960ab40024015805e00f40a093432856132c39a80058ba6043c0024013800204dc91c400b813a4192002d2e3000602b4037804f0082028400780050196002c00180010a0213fc465813d052a02ec05b827f004e01ec32a8e6d1cfe030c5c8400b800a032c0008109000602ec9e04005815a003c00180a1008201bc9718001017602dc0028241001614044658013027a059c0418f7d0516012c00080fd057a07ca009c241001b0004006400b84820004005800d8aa63162002c0ad001e013c03792e30002091c28181090016031445b8d9704b6093c0a840038002000c002803d0022091c07383670fb202bc06585d3014e02ac04f8011000220fc006401180064744002c003000200140698043023e472c1d040058006000400283a122de004400080888023000400283a1015a003c0018075009e14041b3807901160d8c05781010c6a0fca002c005212e01b49b4931f2115001605682b1001d000e0018001000a031488c40058006000488c80110002494c14d4003800a07740528003000248dc12580110026149c291928d04b601f495040138022000491b8003000a4cb4a3f4011800a000491b81f72539001600087d500020a6c05692370226000c90191050a524e6c059853f012201bc01b82bd0f86005c05a8c60800700040028011002a446400187952405000e0008003019643cc00d80850025006e0018015015a00949af40138002000c065801300361484946401b800602b404180010006032c009928d21e648dc1258059002a001402780ad00920fec02f81df07521ba495086af0b8642ac00b809a802b000400180cb002648dc00880ad001e49dc8799119232e4a34018808500b60054901824b0a42006600c8111077900660dd86910dda077a00ac001019643cc042803100ee02b445b939b016603ec01c81b922c2008409786ad0dba0e3c04b8035072a103a001c0ad001e0014000829b00065232009c001000a004406980ad001e000c3d74011815a003c0028001018a0a6c00182d8800b000408980b100ce04fa001c0110002000c00980150c5e001200ac00124c9004e29382af0c7e0dfc8b88041055e04ac0458fcb263500460008627000b4abc07c400380020224a464001800a00bc04c801100020d2c98f948d018e189c2b24001802202b4007804f01a200bc000815700ea472c9ad937c80030044001802f0002004c04780148027004400180188023034401780010022006c09185bf0b8216e413992b70a0e007a008c041015a034404c802f000a02bc9b48013238602fc36683bf0022001c03491a100e21184a0483e6802702640178005015e0004001801d0016014c014931b06ee004408e83bf28b6192c230400b802600740054005800a000c00c80050006023c000802f023200562df85b9257100160178004802700fc00e9246800b004c91f80150066004c0028363000200fc00086ef0b7e099a01fc01d0b724af2019c00506c6000c01480330036) (q (ReplayFast.packedGroup 4 0x431c80092472000431c8007005e002400285d1005e000431c928f0c6204a493c8637026a042405b8093017600a4041803b00820314065840100ba3df409083cf15b63bb400c4009800200bc00386390212024c09b820303ee02cc45b8126800f00bc00086390176001400393b70166150c84a82092471001e36085d2800b02ec00380f70002001c31b8035000a00bc31c800900ee002c0848379004900260038005000218dc399803503fe035c0988023005e18e404980bb0012013c0078017001a004491c400f8062000431b8733006a04c401780b70176119c015912a801b17042da81370dde48f2004c13b215a41940398467079e19fc0318d5a800f013c00680b70f76002404980b7001a02ec003942b00de00c401780010c7200940798026800f02dc003931c801b0024006802f000218e408480bb0f3d0036004800501761b04065806f018a013c0008639002600bc31880b70126051401d802701c603a401581e50b82446c02b80188013000431880bb001a00540008639000a0024006801b005e18dc05b8135056e013c32a8145184239cc08a803a801b002405d802f000218e408493b7278205dc00d800c801302dc3dd8009000a00bc00086370c720abc05b80bb003a00b401992792552195400f800e8067067c2dd927f0caa) (ReplayFast.packedGroup 0 0xc000802f0c7202dc0028021005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31867 : (runProg 6 (evenMask 217) (s31867,get4 s31867 0) p31867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h20 h27 h40 h44 h64 h72 h80 h88 h91 h100 h102 h103 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31867 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4113,(R Z6572 u40 40),(R u1 Z6 1)⟩,⟨(R u20 Z1001 20),Z4691,(R Z7598 u44 44),(R u20 Z1001 20)⟩,⟨Z2209,(R Z5284 u102 102),Z2209,Z2209⟩,⟨(R u124 Z2986 124),Z5743,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4224 u103 103),Z6801,(R u72 Z178 72)⟩,⟨Z1307,Z4978,(R Z7746 u40 40),Z1307⟩,⟨(R u109 Z2362 109),(R Z5476 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3274 64),Z5875,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z505,(R Z4430 u100 100),Z7082,Z505⟩,⟨(R u29 Z1508 29),Z5067,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2551 113),Z5570,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,(R Z6140 u40 40),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z711 80),Z4546,(R Z7345 u40 40),(R u80 Z711 80)⟩,⟨Z1821,Z5176,Z1821,Z1821⟩,⟨Z2787,(R (R (R (R Z5663 u27 27) u91 91) u100 100) u102 102),Z2787,Z2787⟩,⟨Z3774,Z6414,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4142 u27 27) u91 91),(R Z6614 u40 40),(R u65 Z32 65)⟩,⟨Z1095,Z4731,(R (R Z7644 u40 40) u88 88),Z1095⟩,⟨Z2239,Z5308,Z2239,Z2239⟩,⟨Z3037,(R Z5784 u100 100),Z3037,Z3037⟩⟩,⟨⟨(R u72 Z287 72),Z4313,Z6829,(R u72 Z287 72)⟩,⟨Z1353,(R (R Z4995 u27 27) u91 91),(R (R Z7799 u40 40) u44 44),Z1353⟩,⟨(R u109 Z2412 109),Z5498,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3335,Z5988,Z3335,Z3335⟩⟩,⟨⟨(R Z559 u91 91),Z4466,Z7174,(R Z559 u91 91)⟩,⟨(R u29 Z1557 29),Z5111,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2591 49),(R (R Z5596 u27 27) u91 91),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,Z6210,Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4584 u100 100),(R Z7493 u40 40),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1949,Z5215,Z1949,Z1949⟩,⟨(R Z2834 u103 103),(R (R (R Z5682 u27 27) u91 91) u103 103),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3852,(R Z6452 u88 88),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4167,Z6660,(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z4922,(R (R Z7668 u44 44) u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2307 45),Z5437,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z5809 u102 102),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4347,(R Z6860 u40 40),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1468 29),(R Z5019 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2498 49),(R (R Z5525 u27 27) u91 91),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3434,Z6020,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z597 80),(R (R Z4492 u27 27) u91 91),(R Z7219 u40 40),(R u80 Z597 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5131 u27 27) u91 91),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2682 49),(R Z5619 u102 102),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3672,(R Z6262 u40 40),Z3672,Z3672⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4624 u103 103),Z7517,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z2115 109),(R Z5238 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2858 64),(R (R Z5703 u27 27) u91 91),(R u64 Z2858 64),(R u64 Z2858 64)⟩,⟨Z3958,(R Z6482 u88 88),Z3958,Z3958⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4196,Z6751,(R u65 Z115 65)⟩,⟨Z1200,(R Z4958 u103 103),(R Z7698 u44 44),Z1200⟩,⟨(R u109 Z2328 109),(R Z5455 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3207 u128 128),(R Z5834 u103 103),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4396,(R Z6959 u88 88),(R u65 Z447 65)⟩,⟨(R u93 Z1492 93),Z5040,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),(R Z5544 u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,(R Z6072 u40 40),Z3493,Z3493⟩⟩,⟨⟨Z618,(R Z4520 u102 102),(R (R Z7265 u40 40) u44 44),Z618⟩,⟨Z1737,(R Z5150 u100 100),Z1737,Z1737⟩,⟨Z2757,Z5641,Z2757,Z2757⟩,⟨Z3733,Z6366,Z3733,Z3733⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z4658,(R Z7549 u44 44),(R (R Z983 u84 84) u91 91)⟩,⟨Z2173,(R (R Z5257 u27 27) u91 91),Z2173,Z2173⟩,⟨(R u113 Z2934 113),(R Z5724 u102 102),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4079,Z6535,Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4118,Z6580,(R u65 Z20 65)⟩,⟨(R u20 Z1005 20),Z4696,(R Z7612 u44 44),(R u20 Z1005 20)⟩,⟨(R Z2214 u44 44),(R Z5288 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2991,Z5749,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z226 65),Z4231,(R Z6810 u40 40),(R u65 Z226 65)⟩,⟨Z1321,(R Z4982 u102 102),(R Z7751 u44 44),Z1321⟩,⟨(R u45 Z2383 45),(R Z5482 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3284 64),Z5960,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z509,Z4442,Z7089,Z509⟩,⟨(R u93 Z1528 93),Z5072,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),Z5579,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,Z6170,Z3566,Z3566⟩⟩,⟨⟨Z724,Z4551,(R Z7355 u44 44),Z724⟩,⟨(R (R Z1840 u40 40) u44 44),Z5182,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2797,(R (R (R Z5667 u27 27) u91 91) u100 100),Z2797,Z2797⟩,⟨Z3803,(R Z6422 u44 44),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4147,(R Z6620 u40 40),(R u1 Z37 1)⟩,⟨Z1114,Z4907,(R Z7648 u88 88),Z1114⟩,⟨(R u124 Z2271 124),Z5420,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3081 124),(R (R Z5792 u102 102) u103 103),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z315,Z4320,Z6833,Z315⟩,⟨Z1357,(R (R Z5000 u27 27) u91 91),(R Z7805 u40 40),Z1357⟩,⟨(R Z2433 u103 103),Z5505,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3352,Z5996,Z3352,Z3352⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4470 u27 27) u91 91),Z7178,(R Z563 u91 91)⟩,⟨(R u93 Z1581 93),Z5116,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2605 113),(R Z5600 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3637,Z6220,Z3637,Z3637⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4595 u102 102),(R Z7502 u88 88),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1996,Z5220,Z1996,Z1996⟩,⟨(R Z2838 u103 103),(R (R Z5687 u27 27) u91 91),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3866,(R Z6458 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4174,Z6674,(R u65 Z71 65)⟩,⟨Z1148,Z4926,(R Z7674 u88 88),Z1148⟩,⟨(R u109 Z2315 109),Z5442,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z5816 u102 102),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4356,(R Z6866 u44 44),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1474 29),(R Z5023 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2505 49),(R (R Z5530 u27 27) u91 91),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,Z6032,Z3454,Z3454⟩⟩,⟨⟨Z601,(R (R Z4498 u27 27) u91 91),(R (R Z7230 u40 40) u88 88),Z601⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5136 u27 27) u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2713 113),(R Z5624 u102 102),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3682,Z6272,Z3682,Z3682⟩⟩,⟨⟨Z883,(R Z4631 u103 103),Z7528,Z883⟩,⟨Z2136,Z5243,Z2136,Z2136⟩,⟨Z2878,(R Z5710 u100 100),Z2878,Z2878⟩,⟨Z4054,Z6496,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4204,Z6765,(R u65 Z125 65)⟩,⟨(R u20 Z1206 20),Z4964,(R Z7713 u44 44),(R u20 Z1206 20)⟩,⟨(R u45 Z2332 45),Z5459,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3216 64),Z5845,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z465,Z4407,(R (R Z6974 u40 40) u88 88),Z465⟩,⟨(R u93 Z1496 93),Z5046,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R Z5552 u102 102),Z2522,Z2522⟩,⟨Z3500,Z6084,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4524 u103 103),(R Z7274 u44 44),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1762 u100 100),(R Z5158 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2764,Z5648,Z2764,Z2764⟩,⟨Z3741,Z6380,Z3741,Z3741⟩⟩,⟨⟨(R Z988 u91 91),Z4667,(R Z7569 u88 88),(R Z988 u91 91)⟩,⟨Z2179,Z5261,Z2179,Z2179⟩,⟨Z2965,(R Z5728 u103 103),Z2965,Z2965⟩,⟨(R Z4086 u102 102),(R Z6542 u44 44),(R Z4086 u102 102),(R Z4086 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4123,Z6592,(R u65 Z24 65)⟩,⟨(R u20 Z1009 20),Z4707,(R Z7616 u44 44),(R u20 Z1009 20)⟩,⟨Z2225,Z5294,Z2225,Z2225⟩,⟨(R Z3020 u60 60),(R (R Z5764 u100 100) u103 103),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z255,Z4238,(R Z6819 u88 88),Z255⟩,⟨Z1328,Z4986,(R Z7771 u40 40),Z1328⟩,⟨(R u45 Z2393 45),(R Z5487 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3319,Z5968,Z3319,Z3319⟩⟩,⟨⟨Z513,Z4448,Z7101,Z513⟩,⟨(R u93 Z1532 93),(R Z5093 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2574,(R (R Z5587 u27 27) u91 91),Z2574,Z2574⟩,⟨Z3591,Z6193,Z3591,Z3591⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4556 u100 100) u102 102),Z7360,(R Z748 u16 16)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5188,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2807,(R (R (R Z5673 u27 27) u91 91) u102 102),Z2807,Z2807⟩,⟨Z3816,Z6430,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4155 u102 102),(R Z6632 u44 44),(R u1 Z42 1)⟩,⟨Z1119,(R Z4911 u100 100),(R Z7655 u88 88),Z1119⟩,⟨Z2281,Z5426,Z2281,Z2281⟩,⟨(R u124 Z3088 124),(R Z5797 u102 102),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4332 u100 100),Z6843,(R Z323 u8 8)⟩,⟨(R u20 Z1424 20),(R Z5004 u103 103),(R Z7812 u40 40),(R u20 Z1424 20)⟩,⟨(R u80 Z2470 80),Z5515,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3375,(R Z6004 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z573,(R (R (R Z4479 u27 27) u91 91) u102 102),Z7183,Z573⟩,⟨(R u93 Z1594 93),Z5121,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2615 113),Z5604,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3644,Z6242,Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4602 u102 102),(R Z7506 u88 88),(R u80 (R u72 Z821 72) 80)⟩,⟨Z2003,Z5224,Z2003,Z2003⟩,⟨(R u64 Z2842 64),(R (R Z5692 u27 27) u91 91),(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3876,(R (R Z6466 u44 44) u88 88),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4183,(R Z6719 u88 88),(R u1 Z90 1)⟩,⟨Z1167,Z4931,(R Z7679 u88 88),Z1167⟩,⟨(R u109 Z2319 109),(R (R (R Z5446 u27 27) u91 91) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z5822 u103 103),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4366,Z6901,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1484 93),(R Z5029 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),(R Z5534 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,Z6048,Z3460,Z3460⟩⟩,⟨⟨Z605,(R (R Z4507 u27 27) u91 91),(R Z7240 u40 40),Z605⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5140 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2734,(R Z5630 u103 103),Z2734,Z2734⟩,⟨Z3708,Z6282,Z3708,Z3708⟩⟩,⟨⟨Z927,(R Z4643 u103 103),(R (R Z7539 u40 40) u44 44),Z927⟩,⟨(R Z2157 u44 44),(R (R (R Z5248 u27 27) u91 91) u100 100),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z5715 u100 100),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,⟨Z4063,(R Z6504 u40 40),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4210,(R Z6771 u40 40),(R u65 Z129 65)⟩,⟨Z1216,Z4968,(R Z7733 u40 40),Z1216⟩,⟨(R u45 Z2336 45),(R (R Z5464 u100 100) u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3260 u128 128),Z5852,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z475,Z4418,Z7004,Z475⟩,⟨Z1500,Z5053,Z1500,Z1500⟩,⟨(R u49 Z2527 49),(R Z5558 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3527,Z6106,Z3527,Z3527⟩⟩,⟨⟨Z688,Z4530,(R Z7313 u44 44),Z688⟩,⟨Z1789,(R Z5164 u102 102),Z1789,Z1789⟩,⟨Z2775,(R (R (R Z5654 u27 27) u91 91) u102 102),Z2775,Z2775⟩,⟨Z3760,Z6388,Z3760,Z3760⟩⟩,⟨⟨(R u20 Z993 20),Z4672,Z7578,(R u20 Z993 20)⟩,⟨Z2184,Z5266,Z2184,Z2184⟩,⟨Z2971,Z5733,Z2971,Z2971⟩,⟨(R Z4092 u103 103),Z6548,(R Z4092 u103 103),(R Z4092 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4135,(R Z6606 u40 40),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4718,(R (R Z7636 u44 44) u88 88),(R u93 Z1077 93)⟩,⟨Z2235,Z5299,Z2235,Z2235⟩,⟨(R u124 Z3028 124),(R Z5774 u100 100),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z269 u8 8),Z4248,(R Z6823 u88 88),(R Z269 u8 8)⟩,⟨Z1345,(R (R Z4991 u27 27) u91 91),(R Z7776 u44 44),Z1345⟩,⟨(R u45 Z2397 45),Z5493,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3325,Z5980,Z3325,Z3325⟩⟩,⟨⟨Z542,Z4455,(R (R Z7145 u40 40) u44 44),Z542⟩,⟨(R u93 Z1536 93),(R (R Z5103 u27 27) u91 91),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2579 49),(R (R Z5591 u27 27) u91 91),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,(R Z6202 u40 40),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z806 80),(R Z4564 u100 100),(R Z7371 u40 40),(R u80 Z806 80)⟩,⟨(R Z1945 u40 40),Z5209,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2820,(R (R (R Z5678 u27 27) u91 91) u102 102),Z2820,Z2820⟩,⟨Z3843,Z6440,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4162,(R Z6648 u44 44),(R u65 Z63 65)⟩,⟨Z1131,Z4916,(R (R Z7661 u40 40) u88 88),Z1131⟩,⟨(R u45 Z2298 45),(R (R Z5431 u27 27) u91 91),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3098 124),(R Z5802 u102 102),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4338 u103 103),(R (R Z6856 u40 40) u44 44),(R u72 Z332 72)⟩,⟨(R u124 Z1452 124),Z5008,(R Z7823 u44 44),(R u124 Z1452 124)⟩,⟨(R Z2482 u128 128),(R (R Z5521 u27 27) u91 91),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3388,Z6012,Z3388,Z3388⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4487 u27 27) u91 91),(R Z7207 u40 40),(R (R Z588 u16 16) u44 44)⟩,⟨(R u64 Z1624 64),(R (R Z5127 u27 27) u91 91),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2649 u60 60),(R Z5613 u100 100),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3651,Z6252,Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4616 u102 102),(R Z7510 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z2084 45),Z5233,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2849 64),(R (R Z5697 u27 27) u91 91),(R u64 Z2849 64),(R u64 Z2849 64)⟩,⟨Z3880,(R Z6474 u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4187,(R Z6736 u88 88),(R u1 Z100 1)⟩,⟨(R Z1196 u88 88),Z4953,(R Z7690 u44 44),(R Z1196 u88 88)⟩,⟨(R u109 Z2323 109),(R (R Z5450 u27 27) u91 91),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3201,(R Z5828 u103 103),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),Z4378,Z6948,(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),(R Z5035 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),Z5538,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,Z6058,Z3465,Z3465⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4512 u27 27) u91 91),(R Z7249 u40 40),(R u80 Z609 80)⟩,⟨Z1730,Z5144,Z1730,Z1730⟩,⟨Z2750,Z5636,Z2750,Z2750⟩,⟨Z3716,(R Z6354 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R Z933 u84 84),Z4650,(R Z7544 u40 40),(R Z933 u84 84)⟩,⟨(R Z2162 u44 44),(R (R Z5252 u27 27) u91 91),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2921 113),(R Z5719 u102 102),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R (R Z4074 u27 27) u91 91),Z6518,(R (R Z4074 u27 27) u91 91),(R (R Z4074 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4216 u100 100),Z6795,(R u20 Z149 20)⟩,⟨(R u29 Z1261 29),Z4973,(R Z7742 u40 40),(R u29 Z1261 29)⟩,⟨(R u109 Z2356 109),(R Z5472 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3267 64),Z5864,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z483,(R (R Z4424 u27 27) u91 91),(R Z7016 u44 44),Z483⟩,⟨(R u29 Z1504 29),Z5060,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2531 49),(R Z5562 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3542,(R Z6122 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R Z695 u16 16),Z4535,(R Z7333 u88 88),(R Z695 u16 16)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5171 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2783 u102 102),(R (R Z5658 u27 27) u91 91),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3765,(R Z6404 u88 88),Z3765,Z3765⟩⟩,⟨⟨(R u20 Z997 20),Z4686,Z7588,(R u20 Z997 20)⟩,⟨Z2188,(R Z5279 u102 102),Z2188,Z2188⟩,⟨Z2979,Z5738,Z2979,Z2979⟩,⟨Z4099,Z6558,Z4099,Z4099⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4114,(R Z6574 u44 44),(R u1 Z10 1)⟩,⟨(R u20 Z1002 20),Z4692,(R (R Z7605 u40 40) u44 44),(R u20 Z1002 20)⟩,⟨(R Z2210 u44 44),(R Z5285 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z2987 124),Z5745,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4226,(R Z6806 u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨Z1309,(R (R Z4979 u27 27) u91 91),(R Z7748 u44 44),Z1309⟩,⟨(R u109 Z2365 109),(R Z5477 u102 102),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3278 64),Z5919,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z506,(R Z4432 u100 100),(R Z7083 u88 88),Z506⟩,⟨(R u29 Z1509 29),Z5068,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2552 113),Z5571,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3550,Z6146,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z712 80),Z4547,(R Z7346 u44 44),(R u80 Z712 80)⟩,⟨Z1822,Z5177,Z1822,Z1822⟩,⟨Z2790,(R (R (R (R Z5664 u27 27) u91 91) u100 100) u103 103),Z2790,Z2790⟩,⟨Z3793,Z6416,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4143 u27 27) u91 91),(R Z6615 u40 40),(R u65 Z34 65)⟩,⟨Z1107,Z4732,(R (R Z7645 u44 44) u88 88),Z1107⟩,⟨Z2240,Z5309,Z2240,Z2240⟩,⟨Z3042,(R Z5785 u100 100),Z3042,Z3042⟩⟩,⟨⟨(R Z298 u102 102),Z4314,Z6830,(R Z298 u102 102)⟩,⟨Z1354,(R (R Z4996 u27 27) u91 91),(R (R Z7801 u40 40) u44 44),Z1354⟩,⟨(R u109 Z2420 109),Z5501,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,Z5990,Z3337,Z3337⟩⟩,⟨⟨Z560,Z4467,Z7175,Z560⟩,⟨(R u29 Z1567 29),Z5113,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),(R (R Z5597 u27 27) u91 91),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3632,Z6212,Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4588 u100 100),(R Z7494 u44 44),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1950 u40 40),Z5216,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2835,(R (R (R Z5683 u27 27) u91 91) u103 103),Z2835,Z2835⟩,⟨Z3854,(R Z6454 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4168,Z6664,(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),Z4923,(R (R Z7669 u44 44) u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2312 45),Z5438,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z5810 u102 102),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u72 Z383 72),Z4348,(R Z6863 u44 44),(R u72 Z383 72)⟩,⟨(R u29 Z1470 29),(R Z5020 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2500 49),(R (R Z5526 u27 27) u91 91),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3437,Z6022,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z598 80),(R (R Z4494 u27 27) u91 91),(R Z7220 u44 44),(R u80 Z598 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5132 u27 27) u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2687 49),(R Z5620 u102 102),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3674,(R Z6264 u40 40),Z3674,Z3674⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4627 u103 103),(R Z7523 u40 40),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z2121 109),(R Z5239 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R (R Z5704 u27 27) u91 91),Z2867,Z2867⟩,⟨Z4050,(R Z6486 u88 88),Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4197,Z6753,(R u65 Z116 65)⟩,⟨(R u20 Z1202 20),Z4959,Z7699,(R u20 Z1202 20)⟩,⟨Z2329,(R Z5456 u103 103),Z2329,Z2329⟩,⟨(R Z3208 u128 128),(R Z5837 u103 103),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z455,Z4401,(R Z6971 u88 88),Z455⟩,⟨(R u93 Z1493 93),Z5041,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),(R Z5547 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,(R Z6074 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4521 u103 103),(R Z7266 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5152 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2758,Z5642,Z2758,Z2758⟩,⟨Z3735,Z6368,Z3735,Z3735⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z4659,(R Z7550 u44 44),(R (R Z984 u84 84) u91 91)⟩,⟨Z2176,(R Z5258 u100 100),Z2176,Z2176⟩,⟨Z2942,(R Z5725 u103 103),Z2942,Z2942⟩,⟨Z4080,Z6536,Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4119,Z6582,(R u65 Z21 65)⟩,⟨(R u20 Z1006 20),Z4702,(R Z7613 u44 44),(R u20 Z1006 20)⟩,⟨Z2218,(R Z5290 u103 103),Z2218,Z2218⟩,⟨Z2997,Z5752,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z227 65),Z4232,(R Z6811 u44 44),(R u65 Z227 65)⟩,⟨Z1322,(R Z4983 u103 103),Z7759,Z1322⟩,⟨(R u45 Z2384 45),(R Z5483 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z5962,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨Z510,Z4443,(R Z7095 u88 88),Z510⟩,⟨(R u93 Z1529 93),Z5088,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2556 113),Z5580,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3569,Z6171,Z3569,Z3569⟩⟩,⟨⟨Z741,Z4552,Z7357,Z741⟩,⟨Z1871,Z5183,Z1871,Z1871⟩,⟨Z2801,(R (R (R Z5668 u27 27) u91 91) u100 100),Z2801,Z2801⟩,⟨Z3810,(R Z6424 u44 44),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4148,(R Z6622 u40 40),(R u1 Z38 1)⟩,⟨Z1116,Z4908,(R (R Z7652 u40 40) u88 88),Z1116⟩,⟨(R u124 Z2274 124),(R Z5422 u102 102),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3082 124),(R (R Z5794 u102 102) u103 103),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z318,Z4326,Z6834,Z318⟩,⟨Z1358,(R (R Z5001 u27 27) u91 91),(R Z7806 u40 40),Z1358⟩,⟨Z2435,Z5508,Z2435,Z2435⟩,⟨Z3359,(R Z5998 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z565,(R (R Z4471 u27 27) u91 91),(R Z7180 u40 40),Z565⟩,⟨(R u93 Z1582 93),(R Z5117 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2612 113),Z5601,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3639,Z6222,Z3639,Z3639⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4596 u102 102),(R Z7503 u88 88),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1998 u40 40),Z5221,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2839 u103 103),(R (R Z5688 u27 27) u91 91),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3868,(R Z6460 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z87,Z4175,Z6676,Z87⟩,⟨Z1154,(R Z4928 u102 102),(R Z7675 u88 88),Z1154⟩,⟨(R u109 Z2316 109),(R (R Z5443 u27 27) u91 91),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z5818 u103 103),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4362,Z6871,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1476 29),(R Z5025 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2506 113),(R (R Z5531 u27 27) u91 91),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,Z6034,Z3455,Z3455⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4499 u27 27) u91 91),(R (R Z7231 u44 44) u88 88),(R u80 Z602 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5137 u27 27) u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2714 113),(R Z5626 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3684,Z6274,Z3684,Z3684⟩⟩,⟨⟨(R u20 Z894 20),(R Z4635 u103 103),(R Z7531 u40 40),(R u20 Z894 20)⟩,⟨Z2144,Z5245,Z2144,Z2144⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z5711 u100 100),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,⟨Z4055,Z6498,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4206 u27 27) u91 91),Z6766,(R u65 Z126 65)⟩,⟨Z1210,Z4965,(R Z7714 u44 44),Z1210⟩,⟨(R u45 Z2333 45),Z5460,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,Z5846,Z3237,Z3237⟩⟩,⟨⟨Z466,Z4414,(R (R Z6975 u44 44) u88 88),Z466⟩,⟨(R u93 Z1497 93),Z5049,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),(R Z5554 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,Z6088,Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4526,(R Z7308 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,(R Z5160 u102 102),Z1765,Z1765⟩,⟨Z2769,Z5649,Z2769,Z2769⟩,⟨Z3756,Z6382,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z990 20),Z4668,(R (R Z7570 u40 40) u88 88),(R u20 Z990 20)⟩,⟨Z2180,Z5262,Z2180,Z2180⟩,⟨(R Z2967 u60 60),(R Z5730 u103 103),(R Z2967 u60 60),(R Z2967 u60 60)⟩,⟨(R Z4087 u102 102),(R Z6543 u44 44),(R Z4087 u102 102),(R Z4087 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,Z6596,(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z4714,(R Z7633 u88 88),(R u29 Z1044 29)⟩,⟨Z2229,Z5296,Z2229,Z2229⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z5767 u100 100) u103 103),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z256,Z4239,(R Z6820 u88 88),Z256⟩,⟨Z1333,Z4987,(R Z7772 u40 40),Z1333⟩,⟨(R u45 Z2394 45),Z5488,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3320,Z5974,Z3320,Z3320⟩⟩,⟨⟨Z517,Z4449,(R (R Z7110 u40 40) u88 88),Z517⟩,⟨(R u93 Z1533 93),Z5096,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2575,(R (R (R Z5588 u27 27) u91 91) u100 100),Z2575,Z2575⟩,⟨Z3594,Z6194,Z3594,Z3594⟩⟩,⟨⟨Z750,(R (R Z4558 u100 100) u103 103),(R Z7362 u40 40),Z750⟩,⟨Z1931,Z5189,Z1931,Z1931⟩,⟨Z2815,(R (R (R Z5674 u27 27) u91 91) u102 102),Z2815,Z2815⟩,⟨Z3817,Z6434,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4156 u102 102),(R Z6636 u44 44),(R u1 Z44 1)⟩,⟨Z1120,(R Z4912 u102 102),(R Z7656 u88 88),Z1120⟩,⟨(R u124 Z2284 124),Z5427,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3092 124),(R Z5798 u102 102),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4333 u102 102),Z6845,(R Z325 u8 8)⟩,⟨Z1425,Z5005,(R Z7813 u40 40),Z1425⟩,⟨(R u80 Z2474 80),Z5516,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3378,Z6006,Z3378,Z3378⟩⟩,⟨⟨Z579,(R (R (R Z4482 u27 27) u91 91) u103 103),Z7184,Z579⟩,⟨(R u93 Z1595 93),Z5122,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2616 113),Z5606,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3645,Z6244,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z822 80),(R Z4603 u102 102),(R Z7507 u88 88),(R u80 Z822 80)⟩,⟨(R u72 Z2076 72),(R Z5227 u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2844,(R (R Z5693 u27 27) u91 91),Z2844,Z2844⟩,⟨Z3877,(R (R Z6468 u44 44) u88 88),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4184,Z6726,(R u1 Z91 1)⟩,⟨Z1172,Z4935,(R Z7680 u88 88),Z1172⟩,⟨(R u109 Z2320 109),(R (R Z5447 u27 27) u91 91),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R Z5823 u103 103),Z3158,Z3158⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4367,(R Z6909 u40 40),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1485 93),(R Z5030 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),Z5535,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,Z6050,Z3462,Z3462⟩⟩,⟨⟨Z606,(R (R Z4508 u27 27) u91 91),(R Z7241 u44 44),Z606⟩,⟨Z1712,Z5141,Z1712,Z1712⟩,⟨Z2742,(R Z5631 u103 103),Z2742,Z2742⟩,⟨Z3710,Z6288,Z3710,Z3710⟩⟩,⟨⟨(R Z930 u84 84),(R Z4644 u103 103),(R Z7540 u40 40),(R Z930 u84 84)⟩,⟨(R Z2158 u44 44),(R (R (R Z5249 u27 27) u91 91) u102 102),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z5716 u100 100),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,⟨Z4064,Z6510,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4211,(R Z6772 u44 44),(R u65 Z130 65)⟩,⟨(R u20 Z1219 20),(R Z4970 u102 102),(R Z7734 u44 44),(R u20 Z1219 20)⟩,⟨(R u45 Z2337 45),(R Z5468 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3261 u128 128),Z5858,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z476,Z4419,(R (R Z7009 u40 40) u44 44),Z476⟩,⟨(R u29 Z1501 29),Z5056,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2528 49),(R Z5559 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3528,Z6114,Z3528,Z3528⟩⟩,⟨⟨Z689,Z4531,Z7321,Z689⟩,⟨Z1791,(R Z5166 u103 103),Z1791,Z1791⟩,⟨Z2778,(R (R (R Z5655 u27 27) u91 91) u103 103),Z2778,Z2778⟩,⟨Z3761,Z6394,Z3761,Z3761⟩⟩,⟨⟨(R u20 Z994 20),Z4675,(R Z7580 u40 40),(R u20 Z994 20)⟩,⟨Z2185,Z5267,Z2185,Z2185⟩,⟨(R u124 Z2973 124),Z5734,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4094,Z6550,Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4138,(R Z6608 u40 40),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4719,(R Z7637 u88 88),(R u93 Z1082 93)⟩,⟨Z2236,Z5302,Z2236,Z2236⟩,⟨(R u124 Z3030 124),(R Z5777 u100 100),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4250,(R Z6824 u88 88),(R Z270 u8 8)⟩,⟨Z1347,(R (R (R Z4992 u27 27) u91 91) u100 100),(R Z7777 u44 44),Z1347⟩,⟨(R u45 Z2398 45),Z5494,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3326,(R Z5982 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z547,Z4462,(R Z7146 u40 40),Z547⟩,⟨Z1553,Z5104,Z1553,Z1553⟩,⟨(R u49 Z2586 49),(R (R Z5592 u27 27) u91 91),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3614,(R Z6204 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u80 Z807 80),(R Z4566 u100 100),(R Z7372 u40 40),(R u80 Z807 80)⟩,⟨(R Z1946 u40 40),(R (R Z5210 u27 27) u91 91),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2822,(R (R (R Z5679 u27 27) u91 91) u102 102),Z2822,Z2822⟩,⟨Z3845,Z6442,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4163,Z6654,(R u65 Z64 65)⟩,⟨Z1140,Z4917,(R (R Z7662 u40 40) u88 88),Z1140⟩,⟨(R u45 Z2299 45),Z5432,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z5803 u102 102),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4340 u103 103),(R Z6857 u40 40),(R u72 Z334 72)⟩,⟨(R u124 Z1455 124),Z5010,(R Z7825 u44 44),(R u124 Z1455 124)⟩,⟨(R u49 Z2491 49),(R (R (R Z5522 u27 27) u91 91) u100 100),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3417,Z6014,Z3417,Z3417⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4488 u27 27) u91 91),(R Z7208 u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1627 u16 16),(R (R (R Z5128 u27 27) u91 91) u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 Z2659 124),(R Z5615 u100 100),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3656,Z6254,Z3656,Z3656⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4618 u102 102),(R Z7514 u40 40),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z2089 45),Z5234,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 Z2851 64),(R (R Z5698 u27 27) u91 91),(R u64 Z2851 64),(R u64 Z2851 64)⟩,⟨Z3881,(R Z6476 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4188,Z6738,(R u1 Z101 1)⟩,⟨(R Z1197 u88 88),(R (R Z4954 u27 27) u91 91),Z7691,(R Z1197 u88 88)⟩,⟨(R u109 Z2324 109),(R (R Z5452 u27 27) u91 91),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3202,(R Z5830 u103 103),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z440 65),Z4379,Z6950,(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z5036,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),Z5540,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,Z6062,Z3467,Z3467⟩⟩,⟨⟨(R u80 Z610 80),(R Z4514 u100 100),(R Z7250 u44 44),(R u80 Z610 80)⟩,⟨Z1733,Z5146,Z1733,Z1733⟩,⟨Z2754,Z5637,Z2754,Z2754⟩,⟨Z3718,(R Z6356 u88 88),Z3718,Z3718⟩⟩,⟨⟨Z934,Z4651,(R Z7546 u44 44),Z934⟩,⟨Z2164,(R (R Z5253 u27 27) u91 91),Z2164,Z2164⟩,⟨(R u113 Z2927 113),(R Z5720 u102 102),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R (R Z4075 u27 27) u91 91),Z6526,(R (R Z4075 u27 27) u91 91),(R (R Z4075 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4219 u102 102),(R Z6798 u40 40),(R u20 Z161 20)⟩,⟨(R u93 Z1286 93),Z4974,(R Z7743 u40 40),(R u93 Z1286 93)⟩,⟨(R u109 Z2358 109),(R (R Z5473 u102 102) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3268 64),Z5865,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z488,Z4426,(R Z7017 u44 44),Z488⟩,⟨(R u29 Z1505 29),(R (R Z5061 u27 27) u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),(R Z5565 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3543,(R Z6124 u88 88),Z3543,Z3543⟩⟩,⟨⟨Z696,Z4538,(R (R Z7335 u40 40) u88 88),Z696⟩,⟨(R (R Z1814 u100 100) u103 103),Z5172,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2784 u102 102),(R (R Z5659 u27 27) u91 91),(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3767,Z6406,Z3767,Z3767⟩⟩,⟨⟨(R u20 Z998 20),Z4687,(R Z7589 u40 40),(R u20 Z998 20)⟩,⟨Z2189,(R Z5280 u102 102),Z2189,Z2189⟩,⟨(R u124 Z2983 124),Z5739,(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z4106,Z6560,Z4106,Z4106⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4115,(R Z6576 u44 44),(R u1 Z18 1)⟩,⟨(R u20 Z1003 20),Z4694,(R Z7606 u40 40),(R u20 Z1003 20)⟩,⟨(R Z2211 u44 44),(R Z5286 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z2988 124),Z5746,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4227,Z6807,(R u1 Z195 1)⟩,⟨Z1310,Z4980,(R Z7749 u44 44),Z1310⟩,⟨(R Z2381 u102 102),(R Z5479 u102 102),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u64 Z3279 64),Z5954,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z507,(R Z4436 u102 102),(R Z7087 u40 40),Z507⟩,⟨(R u29 Z1510 29),Z5069,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2553 113),Z5572,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3551,Z6154,Z3551,Z3551⟩⟩,⟨⟨Z714,Z4548,Z7353,Z714⟩,⟨Z1828,Z5179,Z1828,Z1828⟩,⟨Z2795,(R (R (R Z5665 u27 27) u91 91) u100 100),Z2795,Z2795⟩,⟨Z3794,(R Z6418 u40 40),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4144 u27 27) u91 91),(R Z6616 u40 40),Z35⟩,⟨Z1108,Z4904,(R Z7646 u88 88),Z1108⟩,⟨Z2241,Z5312,Z2241,Z2241⟩,⟨(R Z3051 u91 91),(R Z5788 u100 100),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z300,Z4316,(R Z6831 u40 40),Z300⟩,⟨Z1355,(R (R Z4997 u27 27) u91 91),(R Z7803 u40 40),Z1355⟩,⟨(R u109 Z2421 109),Z5502,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3339,Z5992,Z3339,Z3339⟩⟩,⟨⟨(R Z561 u91 91),Z4468,(R Z7176 u88 88),(R Z561 u91 91)⟩,⟨(R u29 Z1568 29),Z5114,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2603 113),(R Z5598 u100 100),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3633,Z6214,Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R Z4592 u102 102) u103 103),Z7495,(R u80 (R u72 Z814 72) 80)⟩,⟨Z1990,Z5217,Z1990,Z1990⟩,⟨(R Z2836 u103 103),(R (R (R Z5685 u27 27) u91 91) u103 103),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3856,(R Z6456 u88 88),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4170,Z6666,(R u65 Z69 65)⟩,⟨Z1146,Z4924,(R (R Z7670 u44 44) u88 88),Z1146⟩,⟨(R u109 Z2313 109),Z5439,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5812 u102 102),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4350,(R Z6864 u44 44),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1472 29),(R (R Z5021 u102 102) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2502 49),(R (R Z5527 u27 27) u91 91),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3451,Z6024,Z3451,Z3451⟩⟩,⟨⟨Z599,(R (R Z4495 u27 27) u91 91),(R Z7227 u88 88),Z599⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5133 u27 27) u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2705,(R Z5621 u102 102),Z2705,Z2705⟩,⟨Z3675,(R Z6268 u44 44),Z3675,Z3675⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4628 u103 103),(R Z7524 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z2122 109),Z5241,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,(R (R Z5707 u27 27) u91 91),Z2869,Z2869⟩,⟨Z4051,(R Z6488 u88 88),Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4199,(R Z6756 u40 40),(R u65 Z117 65)⟩,⟨Z1203,Z4960,(R (R Z7705 u40 40) u44 44),Z1203⟩,⟨(R u45 Z2330 45),Z5457,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,Z5838,Z3209,Z3209⟩⟩,⟨⟨Z459,Z4402,(R Z6972 u88 88),Z459⟩,⟨(R u93 Z1494 93),Z5043,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),(R Z5549 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,Z6078,Z3496,Z3496⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4522 u103 103),(R Z7267 u40 40),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5153 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2760,Z5645,Z2760,Z2760⟩,⟨Z3737,(R Z6374 u44 44),Z3737,Z3737⟩⟩,⟨⟨(R Z985 u84 84),Z4660,(R Z7567 u88 88),(R Z985 u84 84)⟩,⟨Z2177,(R Z5259 u102 102),Z2177,Z2177⟩,⟨Z2946,(R Z5726 u103 103),Z2946,Z2946⟩,⟨(R Z4082 u100 100),(R Z6538 u40 40),(R Z4082 u100 100),(R Z4082 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,Z6584,(R u65 Z22 65)⟩,⟨(R u20 Z1007 20),Z4703,(R Z7614 u44 44),(R u20 Z1007 20)⟩,⟨Z2223,(R Z5291 u103 103),Z2223,Z2223⟩,⟨Z2999,(R (R Z5757 u100 100) u102 102),Z2999,Z2999⟩⟩,⟨⟨Z244,Z4234,Z6812,Z244⟩,⟨Z1323,Z4984,(R (R Z7769 u40 40) u44 44),Z1323⟩,⟨(R u45 Z2385 45),(R Z5484 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3317,Z5964,Z3317,Z3317⟩⟩,⟨⟨Z511,Z4446,(R Z7099 u40 40),Z511⟩,⟨(R u93 Z1530 93),(R (R Z5090 u27 27) u91 91),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2557 113),Z5582,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3570,Z6182,Z3570,Z3570⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4553 u100 100) u102 102),Z7358,(R Z746 u16 16)⟩,⟨(R u45 Z1873 45),Z5185,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2802,(R (R (R Z5670 u27 27) u91 91) u100 100),Z2802,Z2802⟩,⟨Z3811,Z6426,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4150 u100 100),(R Z6624 u40 40),(R u1 Z39 1)⟩,⟨Z1117,(R (R Z4909 u27 27) u91 91),(R (R Z7653 u44 44) u88 88),Z1117⟩,⟨(R u124 Z2278 124),(R Z5423 u103 103),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3086 124),(R (R Z5795 u102 102) u103 103),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z320,Z4328,(R Z6840 u40 40),Z320⟩,⟨Z1359,(R Z5002 u100 100),(R Z7808 u40 40),Z1359⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z5509 u27 27) u91 91),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3372,(R Z6000 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z567,(R (R Z4472 u27 27) u91 91),(R Z7181 u44 44),Z567⟩,⟨(R u93 Z1583 93),(R Z5119 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2613 113),Z5602,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,Z6228,Z3641,Z3641⟩⟩,⟨⟨(R u80 Z819 80),(R Z4599 u102 102),(R (R Z7504 u40 40) u88 88),(R u80 Z819 80)⟩,⟨(R Z1999 u40 40),Z5222,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2840,(R (R Z5689 u27 27) u91 91),Z2840,Z2840⟩,⟨Z3874,(R (R Z6462 u40 40) u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z88,Z4176,Z6678,Z88⟩,⟨Z1155,(R Z4929 u103 103),(R Z7676 u88 88),Z1155⟩,⟨(R u109 Z2317 109),(R (R (R Z5444 u27 27) u91 91) u100 100),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5819 u103 103),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u72 Z392 72),Z4363,Z6876,(R u72 Z392 72)⟩,⟨(R u29 Z1477 29),(R Z5027 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R Z5532 u100 100),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,Z6035,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4500 u27 27) u91 91),(R Z7235 u88 88),(R u80 Z603 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5138 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2719 113),(R Z5627 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3688,Z6278,Z3688,Z3688⟩⟩,⟨⟨Z908,(R Z4641 u103 103),(R Z7532 u44 44),Z908⟩,⟨Z2145,Z5246,Z2145,Z2145⟩,⟨(R Z2889 u88 88),(R Z5712 u100 100),(R Z2889 u88 88),(R Z2889 u88 88)⟩,⟨Z4056,Z6500,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4207 u27 27) u91 91),(R Z6767 u88 88),(R u65 Z127 65)⟩,⟨(R u20 Z1212 20),Z4966,(R Z7715 u44 44),(R u20 Z1212 20)⟩,⟨(R u45 Z2334 45),Z5462,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3258 u128 128),Z5848,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z471,Z4415,Z6987,Z471⟩,⟨(R u93 Z1498 93),Z5050,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2524 49),(R Z5555 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,Z6090,Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4527,Z7309,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1770,(R Z5161 u102 102),Z1770,Z1770⟩,⟨Z2771,Z5652,Z2771,Z2771⟩,⟨Z3758,Z6384,Z3758,Z3758⟩⟩,⟨⟨(R u20 Z991 20),Z4670,(R (R Z7571 u44 44) u88 88),(R u20 Z991 20)⟩,⟨Z2182,Z5263,Z2182,Z2182⟩,⟨(R Z2968 u60 60),(R Z5731 u103 103),(R Z2968 u60 60),(R Z2968 u60 60)⟩,⟨(R Z4088 u102 102),(R Z6544 u44 44),(R Z4088 u102 102),(R Z4088 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R (R Z6602 u40 40) u44 44),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4715,(R Z7634 u88 88),(R u93 Z1070 93)⟩,⟨Z2230,Z5297,Z2230,Z2230⟩,⟨(R Z3025 u27 27),(R Z5770 u100 100),(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨Z267,Z4246,(R (R Z6821 u40 40) u88 88),Z267⟩,⟨Z1335,Z4989,(R Z7773 u40 40),Z1335⟩,⟨(R u45 Z2395 45),Z5489,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3321,Z5976,Z3321,Z3321⟩⟩,⟨⟨Z519,Z4450,(R (R Z7111 u44 44) u88 88),Z519⟩,⟨(R u93 Z1534 93),Z5098,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z5589 u27 27) u91 91) u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3595,Z6198,Z3595,Z3595⟩⟩,⟨⟨Z776,(R (R Z4560 u100 100) u103 103),(R Z7363 u44 44),Z776⟩,⟨Z1942,Z5192,Z1942,Z1942⟩,⟨Z2817,(R (R (R Z5675 u27 27) u91 91) u102 102),Z2817,Z2817⟩,⟨Z3823,Z6436,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4159 u103 103),(R Z6640 u44 44),(R u1 Z45 1)⟩,⟨Z1121,(R Z4913 u103 103),(R Z7657 u88 88),Z1121⟩,⟨(R u124 Z2287 124),Z5429,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3093 124),(R Z5800 u102 102),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4334 u102 102),(R Z6848 u40 40),(R u72 Z328 72)⟩,⟨(R u20 Z1427 20),Z5006,(R Z7818 u44 44),(R u20 Z1427 20)⟩,⟨(R u80 Z2476 80),Z5517,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3384,Z6008,Z3384,Z3384⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4483 u27 27) u91 91) u103 103),(R Z7203 u88 88),(R Z586 u16 16)⟩,⟨(R Z1604 u91 91),Z5125,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2617 113),Z5607,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3647,(R Z6246 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4607 u102 102),(R Z7508 u88 88),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z5230,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u64 Z2845 64),(R (R Z5694 u27 27) u91 91),(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z3878,(R Z6470 u88 88),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4185,Z6734,(R u1 Z92 1)⟩,⟨Z1193,Z4936,Z7688,Z1193⟩,⟨(R u109 Z2321 109),(R (R Z5448 u27 27) u91 91),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3169 64),(R Z5824 u103 103),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4368,(R Z6910 u44 44),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),(R Z5032 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),Z5536,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,(R Z6054 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z607,(R (R Z4510 u27 27) u91 91),Z7245,Z607⟩,⟨Z1723,Z5142,Z1723,Z1723⟩,⟨Z2748,Z5632,Z2748,Z2748⟩,⟨Z3712,Z6350,Z3712,Z3712⟩⟩,⟨⟨(R Z931 u84 84),(R Z4647 u103 103),(R Z7542 u40 40),(R Z931 u84 84)⟩,⟨(R Z2159 u44 44),(R (R (R Z5250 u27 27) u91 91) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2893,(R (R Z5717 u102 102) u103 103),Z2893,Z2893⟩,⟨Z4070,Z6512,Z4070,Z4070⟩⟩⟩,⟨⟨⟨Z139,Z4212,Z6793,Z139⟩,⟨(R Z1225 u8 8),(R Z4971 u103 103),Z7735,(R Z1225 u8 8)⟩,⟨(R u45 Z2338 45),(R Z5469 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,Z5859,Z3263,Z3263⟩⟩,⟨⟨Z477,(R (R Z4422 u27 27) u91 91),(R Z7010 u40 40),Z477⟩,⟨(R u29 Z1502 29),Z5058,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2529 49),(R Z5560 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,Z6118,Z3531,Z3531⟩⟩,⟨⟨(R Z693 u16 16),Z4532,(R Z7325 u44 44),(R Z693 u16 16)⟩,⟨Z1811,(R Z5167 u103 103),Z1811,Z1811⟩,⟨(R Z2781 u102 102),(R (R Z5656 u27 27) u91 91),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3763,Z6396,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z995 20),Z4678,(R Z7581 u44 44),(R u20 Z995 20)⟩,⟨Z2186,(R (R Z5277 u102 102) u103 103),Z2186,Z2186⟩,⟨(R u124 Z2975 124),Z5736,(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨Z4095,Z6552,Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4139,(R Z6610 u40 40),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4720,(R Z7638 u88 88),(R u93 Z1083 93)⟩,⟨Z2237,Z5303,Z2237,Z2237⟩,⟨(R u124 Z3031 124),(R Z5778 u100 100),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4251,(R Z6825 u88 88),(R u72 Z276 72)⟩,⟨Z1348,(R (R (R Z4993 u27 27) u91 91) u102 102),(R (R Z7797 u40 40) u44 44),Z1348⟩,⟨(R u109 Z2409 109),Z5495,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,(R Z5984 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z551,Z4463,(R Z7148 u40 40),Z551⟩,⟨(R u29 Z1555 29),Z5109,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2587 49),(R (R Z5593 u27 27) u91 91),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3615,(R Z6206 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4568 u100 100),(R Z7489 u88 88),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1947 u40 40),Z5211,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2828,(R (R (R Z5680 u27 27) u91 91) u103 103),Z2828,Z2828⟩,⟨Z3847,Z6444,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4164,Z6656,(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),Z4919,(R (R Z7663 u40 40) u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2302 45),(R Z5434 u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z5805 u102 102),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z352 u103 103),Z4343,(R Z6858 u40 40),(R Z352 u103 103)⟩,⟨(R u124 Z1458 124),Z5011,Z7833,(R u124 Z1458 124)⟩,⟨(R u49 Z2493 49),(R (R (R Z5523 u27 27) u91 91) u102 102),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3427,Z6016,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4490 u27 27) u91 91),Z7210,(R u80 Z592 80)⟩,⟨(R u80 Z1638 80),(R (R (R Z5129 u27 27) u91 91) u102 102),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u124 Z2665 124),(R Z5616 u100 100),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3661,Z6256,Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4619 u102 102),(R Z7515 u44 44),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z2090 45),(R (R Z5235 u27 27) u91 91),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2853,(R (R Z5700 u27 27) u91 91),Z2853,Z2853⟩,⟨Z3884,(R Z6478 u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4194,(R Z6741 u44 44),(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),Z4955,Z7694,(R Z1198 u88 88)⟩,⟨(R u109 Z2325 109),(R (R Z5453 u27 27) u91 91),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3205 u128 128),(R Z5831 u103 103),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4380,(R Z6952 u44 44),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),Z5037,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),Z5541,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,Z6068,Z3488,Z3488⟩⟩,⟨⟨Z611,(R Z4516 u100 100),(R Z7257 u40 40),Z611⟩,⟨Z1735,Z5147,Z1735,Z1735⟩,⟨Z2755,Z5638,Z2755,Z2755⟩,⟨Z3719,Z6358,Z3719,Z3719⟩⟩,⟨⟨Z936,Z4652,(R Z7547 u44 44),Z936⟩,⟨Z2170,(R (R Z5254 u27 27) u91 91),Z2170,Z2170⟩,⟨(R u113 Z2928 113),(R Z5721 u102 102),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R (R Z4076 u27 27) u91 91),Z6533,(R (R Z4076 u27 27) u91 91),(R (R Z4076 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4220 u102 102),(R Z6799 u44 44),(R Z163 u8 8)⟩,⟨(R u93 Z1287 93),Z4975,(R Z7744 u40 40),(R u93 Z1287 93)⟩,⟨(R u109 Z2359 109),(R Z5474 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3272 64),Z5868,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z501,Z4427,Z7027,Z501⟩,⟨(R u29 Z1506 29),Z5062,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2549 113),Z5567,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3545,Z6130,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z708 80),Z4539,(R (R Z7336 u44 44) u88 88),(R u80 Z708 80)⟩,⟨(R Z1815 u100 100),Z5173,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2785 u102 102),(R (R Z5661 u27 27) u91 91),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3771,Z6410,Z3771,Z3771⟩⟩,⟨⟨(R u20 Z999 20),Z4688,(R Z7590 u44 44),(R u20 Z999 20)⟩,⟨Z2204,(R Z5281 u102 102),Z2204,Z2204⟩,⟨(R u124 Z2984 124),Z5741,(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4107,Z6564,Z4107,Z4107⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4116,Z6578,(R u65 Z19 65)⟩,⟨(R u20 Z1004 20),Z4695,(R Z7608 u40 40),(R u20 Z1004 20)⟩,⟨(R Z2212 u44 44),(R Z5287 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2990,Z5748,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z201 1),Z4228,Z6808,(R u1 Z201 1)⟩,⟨Z1316,(R Z4981 u100 100),(R Z7750 u44 44),Z1316⟩,⟨Z2382,(R Z5480 u102 102),Z2382,Z2382⟩,⟨(R u64 Z3280 64),Z5958,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z508,(R Z4440 u103 103),(R Z7088 u44 44),Z508⟩,⟨(R u93 Z1527 93),Z5071,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),Z5573,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3564,Z6156,Z3564,Z3564⟩⟩,⟨⟨Z722,Z4550,(R Z7354 u40 40),Z722⟩,⟨Z1834,Z5181,Z1834,Z1834⟩,⟨Z2796,(R (R (R Z5666 u27 27) u91 91) u100 100),Z2796,Z2796⟩,⟨Z3799,(R Z6420 u40 40),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4146,(R Z6618 u40 40),(R u1 Z36 1)⟩,⟨Z1111,Z4906,(R Z7647 u88 88),Z1111⟩,⟨Z2269,(R (R Z5419 u27 27) u91 91),Z2269,Z2269⟩,⟨(R u124 Z3080 124),(R (R Z5791 u102 102) u103 103),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z314,Z4318,(R Z6832 u44 44),Z314⟩,⟨Z1356,(R (R Z4998 u27 27) u91 91),(R Z7804 u40 40),Z1356⟩,⟨(R u109 Z2424 109),Z5504,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3351,Z5994,Z3351,Z3351⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4469 u27 27) u91 91),Z7177,(R Z562 u91 91)⟩,⟨(R u29 Z1569 29),(R (R Z5115 u27 27) u91 91),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2604 113),(R Z5599 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3635,Z6218,Z3635,Z3635⟩⟩,⟨⟨(R u80 Z816 80),(R Z4594 u102 102),(R Z7501 u88 88),(R u80 Z816 80)⟩,⟨Z1995,Z5218,Z1995,Z1995⟩,⟨(R Z2837 u103 103),(R (R (R Z5686 u27 27) u91 91) u103 103),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3861,(R Z6457 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4171,Z6668,(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),(R (R Z4925 u27 27) u91 91),(R Z7673 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2314 109),Z5441,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5813 u102 102),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z386 72),Z4355,(R Z6865 u44 44),(R u72 Z386 72)⟩,⟨(R u29 Z1473 29),(R Z5022 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2503 49),(R (R Z5528 u27 27) u91 91),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3452,Z6030,Z3452,Z3452⟩⟩,⟨⟨Z600,(R (R Z4496 u27 27) u91 91),(R Z7228 u88 88),Z600⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5134 u27 27) u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2708 113),(R Z5623 u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3680,Z6270,Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4630 u103 103),Z7526,(R u113 (R u65 Z876 65) 113)⟩,⟨Z2133,Z5242,Z2133,Z2133⟩,⟨Z2872,(R (R Z5708 u100 100) u102 102),Z2872,Z2872⟩,⟨Z4052,Z6494,Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4202,(R Z6757 u44 44),(R u65 Z118 65)⟩,⟨Z1205,Z4962,(R Z7706 u40 40),Z1205⟩,⟨(R u45 Z2331 45),Z5458,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,Z5842,Z3211,Z3211⟩⟩,⟨⟨Z460,Z4403,(R Z6973 u88 88),Z460⟩,⟨(R u93 Z1495 93),Z5045,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),(R Z5550 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,Z6082,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4523 u103 103),(R Z7272 u44 44),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5156 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2762,Z5646,Z2762,Z2762⟩,⟨Z3738,Z6378,Z3738,Z3738⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4666,(R Z7568 u88 88),(R (R Z986 u84 84) u91 91)⟩,⟨Z2178,(R Z5260 u103 103),Z2178,Z2178⟩,⟨Z2956,(R Z5727 u103 103),Z2956,Z2956⟩,⟨(R Z4084 u100 100),(R Z6540 u40 40),(R Z4084 u100 100),(R Z4084 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4122,Z6588,(R u65 Z23 65)⟩,⟨(R u20 Z1008 20),Z4706,(R Z7615 u44 44),(R u20 Z1008 20)⟩,⟨Z2224,Z5293,Z2224,Z2224⟩,⟨Z3011,(R (R Z5760 u100 100) u102 102),Z3011,Z3011⟩⟩,⟨⟨Z247,Z4235,(R Z6818 u88 88),Z247⟩,⟨Z1327,Z4985,(R Z7770 u40 40),Z1327⟩,⟨(R u45 Z2386 45),(R Z5486 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,Z5966,Z3318,Z3318⟩⟩,⟨⟨Z512,Z4447,(R Z7100 u44 44),Z512⟩,⟨(R u93 Z1531 93),Z5091,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),Z5583,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3589,(R Z6186 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4554 u100 100) u102 102),Z7359,(R Z747 u16 16)⟩,⟨Z1894,Z5186,Z1894,Z1894⟩,⟨Z2804,(R (R (R Z5671 u27 27) u91 91) u100 100),Z2804,Z2804⟩,⟨Z3813,Z6428,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4152 u100 100),(R Z6630 u44 44),(R u1 Z40 1)⟩,⟨Z1118,Z4910,(R Z7654 u88 88),Z1118⟩,⟨(R u124 Z2280 124),Z5425,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3087 124),(R Z5796 u102 102),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4330 u100 100),(R Z6841 u44 44),(R Z321 u8 8)⟩,⟨Z1413,(R Z5003 u102 102),(R Z7810 u40 40),Z1413⟩,⟨(R u80 Z2468 80),Z5510,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3373,(R Z6002 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z568,(R (R (R Z4476 u27 27) u91 91) u100 100),Z7182,Z568⟩,⟨(R u93 Z1593 93),Z5120,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2614 113),Z5603,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3642,Z6238,Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4600 u102 102),(R (R Z7505 u44 44) u88 88),(R u80 (R u72 Z820 72) 80)⟩,⟨(R Z2001 u40 40),(R (R Z5223 u27 27) u91 91),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2841,(R (R Z5691 u27 27) u91 91),Z2841,Z2841⟩,⟨Z3875,(R (R Z6464 u40 40) u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4182,Z6704,(R u1 Z89 1)⟩,⟨Z1158,Z4930,(R Z7678 u88 88),Z1158⟩,⟨(R u109 Z2318 109),(R (R (R Z5445 u27 27) u91 91) u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5821 u103 103),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4364,Z6896,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1483 29),(R Z5028 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2508 113),(R Z5533 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,Z6046,Z3458,Z3458⟩⟩,⟨⟨(R u80 Z604 80),(R (R Z4506 u27 27) u91 91),Z7238,(R u80 Z604 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5139 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2731,(R Z5628 u103 103),Z2731,Z2731⟩,⟨Z3707,Z6280,Z3707,Z3707⟩⟩,⟨⟨Z926,(R Z4642 u103 103),Z7534,Z926⟩,⟨Z2156,(R (R Z5247 u27 27) u91 91),Z2156,Z2156⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z5713 u100 100),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,⟨Z4062,(R Z6502 u40 40),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4208 u27 27) u91 91),Z6768,(R u65 Z128 65)⟩,⟨(R u20 Z1214 20),(R (R Z4967 u27 27) u91 91),Z7725,(R u20 Z1214 20)⟩,⟨(R u45 Z2335 45),Z5463,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3259 u128 128),Z5849,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z472,Z4416,Z6992,Z472⟩,⟨(R u93 Z1499 93),Z5052,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2525 49),(R Z5557 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,Z6096,Z3506,Z3506⟩⟩,⟨⟨Z671,Z4528,(R Z7312 u40 40),Z671⟩,⟨Z1788,(R Z5163 u102 102),Z1788,Z1788⟩,⟨Z2773,(R (R (R Z5653 u27 27) u91 91) u100 100),Z2773,Z2773⟩,⟨Z3759,Z6386,Z3759,Z3759⟩⟩,⟨⟨(R u20 Z992 20),Z4671,(R Z7572 u88 88),(R u20 Z992 20)⟩,⟨Z2183,Z5264,Z2183,Z2183⟩,⟨(R Z2970 u60 60),Z5732,(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨(R Z4091 u103 103),Z6546,(R Z4091 u103 103),(R Z4091 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4133,(R (R Z6604 u40 40) u44 44),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4716,(R (R Z7635 u40 40) u88 88),(R u93 Z1076 93)⟩,⟨Z2232,Z5298,Z2232,Z2232⟩,⟨(R u124 Z3026 124),(R Z5773 u100 100),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4247,(R (R Z6822 u44 44) u88 88),(R Z268 u8 8)⟩,⟨Z1343,Z4990,(R Z7774 u40 40),Z1343⟩,⟨(R u45 Z2396 45),Z5490,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3323,Z5978,Z3323,Z3323⟩⟩,⟨⟨(R Z536 u27 27),Z4454,(R Z7138 u44 44),(R Z536 u27 27)⟩,⟨(R u93 Z1535 93),Z5101,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z5590 u27 27) u91 91) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3596,Z6200,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4562 u100 100),(R (R Z7370 u40 40) u44 44),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1943,Z5208,Z1943,Z1943⟩,⟨Z2818,(R (R (R Z5676 u27 27) u91 91) u102 102),Z2818,Z2818⟩,⟨Z3830,Z6438,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4160 u103 103),(R Z6644 u44 44),(R u65 Z62 65)⟩,⟨Z1127,Z4915,(R (R (R Z7660 u40 40) u44 44) u88 88),Z1127⟩,⟨(R Z2290 u100 100),Z5430,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 Z3094 124),(R Z5801 u102 102),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4336 u102 102),(R Z6849 u44 44),(R u72 Z329 72)⟩,⟨(R u20 Z1430 20),Z5007,(R Z7819 u44 44),(R u20 Z1430 20)⟩,⟨(R u80 Z2479 80),Z5520,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3385,Z6010,Z3385,Z3385⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4486 u27 27) u91 91),Z7204,(R (R Z587 u16 16) u44 44)⟩,⟨Z1606,Z5126,Z1606,Z1606⟩,⟨Z2628,(R Z5610 u100 100),Z2628,Z2628⟩,⟨Z3649,(R Z6248 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u80 Z826 80),(R Z4608 u102 102),(R Z7509 u88 88),(R u80 Z826 80)⟩,⟨Z2083,Z5231,Z2083,Z2083⟩,⟨Z2847,(R (R Z5696 u27 27) u91 91),Z2847,Z2847⟩,⟨Z3879,(R Z6472 u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4186,Z6735,(R u1 Z99 1)⟩,⟨(R Z1195 u88 88),Z4952,(R Z7689 u40 40),(R Z1195 u88 88)⟩,⟨(R u109 Z2322 109),(R (R Z5449 u27 27) u91 91),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R Z5827 u103 103),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4374 u27 27) u91 91),(R Z6947 u88 88),(R u1 Z415 1)⟩,⟨(R u93 Z1487 93),(R Z5034 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),Z5537,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,(R Z6056 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4511 u27 27) u91 91),Z7248,(R u80 Z608 80)⟩,⟨Z1729,Z5143,Z1729,Z1729⟩,⟨Z2749,Z5633,Z2749,Z2749⟩,⟨Z3715,Z6352,Z3715,Z3715⟩⟩,⟨⟨(R Z932 u84 84),(R Z4648 u103 103),(R Z7543 u40 40),(R Z932 u84 84)⟩,⟨(R Z2160 u44 44),(R (R Z5251 u27 27) u91 91),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u49 Z2895 49),(R Z5718 u102 102),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4072,Z6514,Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z141,(R Z4214 u100 100),(R Z6794 u88 88),Z141⟩,⟨Z1254,Z4972,(R (R Z7741 u40 40) u44 44),Z1254⟩,⟨(R u45 Z2339 45),(R Z5471 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3266 64),Z5862,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z478,(R (R Z4423 u27 27) u91 91),(R Z7011 u40 40),Z478⟩,⟨(R u29 Z1503 29),Z5059,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2530 49),(R Z5561 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3533,Z6120,Z3533,Z3533⟩⟩,⟨⟨(R Z694 u16 16),Z4534,(R Z7332 u88 88),(R Z694 u16 16)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5168 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2782,(R (R Z5657 u27 27) u91 91),Z2782,Z2782⟩,⟨Z3764,(R Z6402 u88 88),Z3764,Z3764⟩⟩,⟨⟨(R u20 Z996 20),Z4679,Z7582,(R u20 Z996 20)⟩,⟨Z2187,(R Z5278 u102 102),Z2187,Z2187⟩,⟨(R u124 Z2976 124),Z5737,(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z4096,Z6556,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R Z6612 u40 40),(R u65 Z31 65)⟩,⟨Z1091,Z4730,(R Z7643 u88 88),Z1091⟩,⟨Z2238,Z5306,Z2238,Z2238⟩,⟨(R u124 Z3033 124),(R Z5781 u100 100),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4252,(R Z6826 u88 88),(R u72 Z285 72)⟩,⟨Z1349,(R (R (R Z4994 u27 27) u91 91) u103 103),(R (R Z7798 u40 40) u44 44),Z1349⟩,⟨(R u109 Z2411 109),Z5497,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3333,Z5986,Z3333,Z3333⟩⟩,⟨⟨Z556,Z4464,(R Z7154 u44 44),Z556⟩,⟨(R u29 Z1556 29),Z5110,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),(R (R Z5594 u27 27) u91 91),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3619,(R Z6208 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z809 80),(R Z4582 u100 100),Z7490,(R u80 Z809 80)⟩,⟨(R Z1948 u40 40),(R Z5213 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2831,(R (R (R Z5681 u27 27) u91 91) u103 103),Z2831,Z2831⟩,⟨Z3848,(R Z6450 u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4166,Z6658,(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z4920,(R (R Z7667 u44 44) u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2306 45),Z5436,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z5806 u102 102),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u72 Z380 72),Z4344,(R Z6859 u40 40),(R u72 Z380 72)⟩,⟨(R (R Z1460 u84 84) u91 91),(R Z5014 u100 100),Z7835,(R (R Z1460 u84 84) u91 91)⟩,⟨(R u49 Z2496 49),(R (R (R Z5524 u27 27) u91 91) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3433,Z6018,Z3433,Z3433⟩⟩,⟨⟨Z593,(R (R Z4491 u27 27) u91 91),Z7216,Z593⟩,⟨(R u80 Z1644 80),(R (R (R Z5130 u27 27) u91 91) u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z5618 u102 102),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3671,Z6258,Z3671,Z3671⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4620 u102 102),Z7516,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z2110 109),Z5236,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2855 64),(R (R Z5701 u27 27) u91 91),(R u64 Z2855 64),(R u64 Z2855 64)⟩,⟨Z3888,(R Z6480 u88 88),Z3888,Z3888⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4195,Z6742,(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),(R Z4957 u102 102),(R Z7697 u40 40),(R Z1199 u88 88)⟩,⟨(R u109 Z2326 109),(R Z5454 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3206 u128 128),(R Z5833 u103 103),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4388 u102 102),Z6954,(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),Z5038,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),(R (R Z5543 u100 100) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,(R Z6070 u40 40),Z3491,Z3491⟩⟩,⟨⟨Z615,(R Z4518 u102 102),(R Z7258 u44 44),Z615⟩,⟨Z1736,(R (R Z5148 u100 100) u102 102),Z1736,Z1736⟩,⟨Z2756,Z5639,Z2756,Z2756⟩,⟨Z3724,Z6362,Z3724,Z3724⟩⟩,⟨⟨(R Z962 u27 27),Z4655,(R Z7548 u44 44),(R Z962 u27 27)⟩,⟨Z2171,(R (R Z5256 u27 27) u91 91),Z2171,Z2171⟩,⟨(R u113 Z2933 113),(R Z5723 u102 102),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4078,Z6534,Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4223 u103 103),Z6800,(R u72 Z172 72)⟩,⟨(R Z1304 u91 91),Z4977,(R Z7745 u40 40),(R Z1304 u91 91)⟩,⟨(R u109 Z2361 109),(R Z5475 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3273 64),Z5871,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z504,Z4428,Z7059,Z504⟩,⟨(R u29 Z1507 29),(R Z5065 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2550 113),Z5568,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3546,(R Z6138 u40 40),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z709 80),Z4540,Z7344,(R u80 Z709 80)⟩,⟨(R Z1817 u103 103),Z5174,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2786 u102 102),(R (R Z5662 u27 27) u91 91),(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3773,Z6412,Z3773,Z3773⟩⟩,⟨⟨(R u20 Z1000 20),Z4690,(R Z7597 u40 40),(R u20 Z1000 20)⟩,⟨Z2205,(R Z5283 u102 102),Z2205,Z2205⟩,⟨(R u124 Z2985 124),Z5742,(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4108,(R Z6570 u40 40),Z4108,Z4108⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31867 ok31867)
