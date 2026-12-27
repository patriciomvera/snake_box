import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s17953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159665016876) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 7674674288259443916838) (lf 131403384938639) (lf 131403384938639)) (lf 2056395) (lf 3391835)) (node (node (lf 1006739467) (lf 1144052857240010876) (lf 1006739467) (lf 1006739467)) (lf 135801968320663) (lf 7986798631) (lf 810740302842593320)) (node (node (lf 188437) (lf 1130534359360454692) (lf 188437) (lf 188437)) (lf 16980091053) (lf 16443662515) (lf 123158993854540)) (node (node (lf 2751782949) (lf 6789068426640514777096) (lf 2751782949) (lf 2751782949)) (lf 59928551661581) (lf 141304359002337) (lf 963864888726618140))) (node (node (node (lf 7158066364012550996100) (lf 963882482120884270) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362412049) (lf 9076861041537218084932) (lf 4362412049) (lf 4362412049)) (lf 15101305041) (lf 3187075)) (node (node (lf 112711552966797) (lf 1130533257969762312) (lf 112711552966797) (lf 112711552966797)) (lf 4362543157) (lf 1049465172316979368) (lf 123156845396003)) (node (node (lf 14832345237) (lf 1130531062167699512) (lf 14832345237) (lf 14832345237)) (lf 17114325167) (lf 140204310421687) (lf 1144052852273938499)) (node (node (lf 101716168335525) (lf 7674485122781442850828) (lf 101716168335525) (lf 101716168335525)) (lf 13960298638) (lf 3326217) (lf 1008918477186629660))) (node (node (node (lf 13221601413) (lf 123159665082420) (lf 13221601413) (lf 13221601413)) (lf 101716973740181) (lf 1925283) (lf 94568939094032)) (node (node (lf 1140973581) (lf 1130537656284774412) (lf 1140973581) (lf 1140973581)) (lf 417835) (lf 15906480301) (lf 864790095440904244)) (node (node (lf 1466531) (lf 138004682096710) (lf 1466531) (lf 1466531)) (lf 11953940561512599404548) (lf 974905) (lf 864786790262095888)) (node (node (lf 3154485291) (lf 1153056753933271052) (lf 3154485291) (lf 3154485291)) (lf 1522279351784587282) (lf 3178801) (lf 900819992306958376))) (node (node (node (lf 11208302727) (lf 117661167517760) (lf 11208302727) (lf 11208302727)) (lf 1499191) (lf 15638241445) (lf 139646432993296)) (node (node (lf 10537312403) (lf 137998641971220) (lf 10537312403) (lf 10537312403)) (lf 4362575901) (lf 17248936173) (lf 117660630409280)) (node (node (lf 88859811084653856798556166) (lf 1130537662727225452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 128106595131529) (lf 141304224719085) (lf 138551887888400)) (node (node (lf 846771849111306380) (lf 8560036937906308562980) (lf 846771849111306380) (lf 846771849111306380)) (lf 134155184144532) (lf 3408193) (lf 963865989312004140)))) (node (node (node (node (lf 1204357) (lf 1144037462198173740) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 1153049059096592422) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6241755165) (lf 3260771)) (node (node (lf 13624500363) (lf 138553499238524) (lf 13624500363) (lf 13624500363)) (lf 9076626847213796245654) (lf 15638257831) (lf 123156577935400)) (node (node (lf 3825377289) (lf 1130511269750145062) (lf 3825377289) (lf 3825377289)) (lf 4362592303) (lf 8389566517) (lf 1135019264605519939)) (node (node (lf 3825541159) (lf 6789140484234552836104) (lf 3825541159) (lf 3825541159)) (lf 130306155323589) (lf 17249050849) (lf 7084333436405832597532))) (node (node (node (lf 2483101701) (lf 1144031964774252590) (lf 2483101701) (lf 2483101701)) (node (lf 12282405043) (lf 9076870070726705397868) (lf 12282405043) (lf 12282405043)) (lf 843877) (lf 3416479)) (node (node (lf 918828892453707914) (lf 140754333794312) (lf 918828892453707914) (lf 918828892453707914)) (lf 4362543145) (lf 68726792478797) (lf 1135001675037114412)) (node (node (lf 1237135) (lf 1130538758749208632) (lf 1237135) (lf 1237135)) (lf 12953575609) (lf 140204310192311) (lf 123155771523088)) (node (node (lf 128105521160359) (lf 6789068428839538032652) (lf 128105521160359) (lf 128105521160359)) (lf 1712209) (lf 3391773) (lf 1144037461124431900))) (node (node (node (lf 1105927) (lf 1008911881861595190) (lf 1105927) (lf 1105927)) (lf 103916265447573) (lf 1876069) (lf 13423370256)) (node (node (lf 5435957263) (lf 1130494775464869902) (lf 5435957263) (lf 5435957263)) (lf 1548459) (lf 69826438324271) (lf 123158390014004)) (node (node (lf 88255274414891845003001860) (lf 1130531063778312272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15369576645) (lf 1693418338862825528) (lf 109963242799120)) (node (node (lf 11745452171) (lf 1153035863346249742) (lf 11745452171) (lf 11745452171)) (lf 16309215443) (lf 3424565) (lf 963875884648366120))) (node (node (node (lf 1122313) (lf 963882483328843840) (lf 1122313) (lf 1122313)) (lf 30239992635415) (lf 16443547845) (lf 819740898585133084)) (node (node (lf 12147990677) (lf 1130538756333289492) (lf 12147990677) (lf 12147990677)) (lf 8389107765) (lf 17248936145) (lf 123158390112320)) (node (node (lf 96218610196615) (lf 140754334629998) (lf 96218610196615) (lf 96218610196615)) (lf 1044949476249731208) (lf 9445872513899808129212) (lf 15034138640)) (node (node (lf 8707709974640019669132) (lf 9076626836764408348708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 135254360342678) (lf 3178821) (lf 900819992575393836)))) (node (node (node (node (lf 1204359) (lf 1008906383766503470) (lf 1204359) (lf 1204359)) (node (lf 4362461229) (lf 140749836959800) (lf 4362461229) (lf 4362461229)) (lf 16980386013) (lf 3228009)) (node (node (lf 42333143965709) (lf 1130480481410842632) (lf 42333143965709) (lf 42333143965709)) (lf 35737953558581) (lf 1108016365787996326) (lf 783720904101576748)) (node (node (lf 1261038683465875464) (lf 1130533259983028262) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 12953575607) (lf 16980549813) (lf 139652339359870)) (node (node (lf 57727112241161) (lf 1153012773199069192) (lf 57727112241161) (lf 57727112241161)) (lf 8117504253868195217548) (lf 3187075) (lf 1008905283046899740))) (node (node (node (lf 4630683653) (lf 900825490670485556) (lf 4630683653) (lf 4630683653)) (lf 8929043885775664726162) (lf 1990885) (lf 3359103)) (node (node (lf 9961448974183116652550) (lf 1130494775330652172) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 101717107974313) (lf 15906726093) (lf 864786796906020910)) (node (node (lf 1843357) (lf 1130531062973005892) (lf 1843357) (lf 1843357)) (lf 1153027620231151800) (lf 1144050111280234678) (lf 109962437394448)) (node (node (lf 128104447385737) (lf 1153011673955860492) (lf 128104447385737) (lf 128104447385737)) (lf 15101206733) (lf 3178789) (lf 963864889531924520))) (node (node (node (lf 1543626759) (lf 1135017069474971702) (lf 1543626759) (lf 1543626759)) (lf 134702591025301) (lf 7047258149) (lf 14362632208)) (node (node (lf 5435957257) (lf 1130531059349127182) (lf 5435957257) (lf 5435957257)) (lf 2056383) (lf 1958119) (lf 123158390030390)) (node (node (lf 99517413499013) (lf 1130538760359821392) (lf 99517413499013) (lf 99517413499013)) (lf 13758931077) (lf 2089211) (lf 117659958427664)) (node (node (lf 3020201997) (lf 9002749779680795328532) (lf 3020201997) (lf 3020201997)) (lf 16443482309) (lf 3424567) (lf 1135017068535447592))) (node (node (node (lf 110512261111941) (lf 1135030264285593664) (lf 110512261111941) (lf 110512261111941)) (lf 93696104730989123407855638) (lf 1892455) (lf 117658684194844)) (node (node (lf 12282159251) (lf 1130531059885998102) (lf 12282159251) (lf 12282159251)) (lf 12953559221) (lf 17248886993) (lf 14362935459)) (node (node (lf 100617059360903) (lf 6789032397843495747592) (lf 100617059360903) (lf 100617059360903)) (lf 13758980235) (lf 14093884496544902398014) (lf 139653010145296)) (node (node (lf 3154436111) (lf 8707800041680603316260) (lf 3154436111) (lf 3154436111)) (lf 1007709) (lf 3162439) (lf 963875884916801580)))) (node (node (node (node (lf 1335435) (lf 918844286823923758) (lf 1335435) (lf 1335435)) (node (lf 4362461201) (lf 9076870042139403075640) (lf 4362461201) (lf 4362461201)) (lf 1810589) (lf 3285391)) (node (node (lf 112710479093899) (lf 1130504670667014152) (lf 112710479093899) (lf 112710479093899)) (lf 4362543159) (lf 15638257833) (lf 109962706051116)) (node (node (lf 10478164998020038606868) (lf 140754334040102) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12819292335) (lf 8523800691) (lf 139653010448510)) (node (node (lf 57727112224777) (lf 1153022668803866632) (lf 57727112224777) (lf 57727112224777)) (lf 14027415695) (lf 3547567) (lf 963875883843059740))) (node (node (node (lf 11074084997) (lf 123158725558324) (lf 11074084997) (lf 11074084997)) (lf 93089501971846011145191444) (lf 1990887) (lf 3539327)) (node (node (lf 11745222791) (lf 1130517865075179532) (lf 11745222791) (lf 11745222791)) (lf 101717040857256) (lf 15906676941) (lf 123158389964846)) (node (node (lf 319523) (lf 1130538759554515012) (lf 319523) (lf 319523)) (lf 1614019) (lf 7986913385) (lf 864785690750451728)) (node (node (lf 1044928033423917192) (lf 1153022669072302092) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1843409) (lf 3162407) (lf 1008901985317273640))) (node (node (node (lf 4764917767) (lf 1144031965311123510) (lf 4764917767) (lf 4764917767)) (lf 9002857885867424759956) (lf 7852564517) (lf 15033982992)) (node (node (lf 1220629) (lf 738671711003901972) (lf 1220629) (lf 1220629)) (lf 1126004373065187498) (lf 1958063) (lf 109964049014848)) (node (node (lf 8412526037914533249156) (lf 1130537662458789992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1468229558381068294) (lf 14020088513050675347548) (lf 123158187737104)) (node (node (lf 130303739125925) (lf 7674584207470803320854) (lf 130303739125925) (lf 130303739125925)) (lf 120960373522580) (lf 3440955) (lf 1135030262674980904))) (node (node (node (lf 900812293645844612) (lf 1144026468960944204) (lf 900812293645844612) (lf 900812293645844612)) (lf 105015777091751) (lf 7047274535) (lf 123158389817372)) (node (node (lf 14429642887) (lf 1130511269615927332) (lf 14429642887) (lf 14429642887)) (lf 12685058221) (lf 140753462198480) (lf 138551888470140)) (node (node (lf 8486285992611741450374) (lf 7674485120582419595272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 59928551710733) (lf 1153061709118619838) (lf 6715389547731715719196)) (node (node (lf 61026049777679) (lf 1153035864822644772) (lf 61026049777679) (lf 61026049777679)) (lf 1810635) (lf 3342663) (lf 1135017068803883052))))) (node (node (node (node (node (lf 90117) (lf 1135024765385277484) (lf 90117) (lf 90117)) (node (lf 855780147877691534) (lf 8560118003799113007142) (lf 855780147877691534) (lf 855780147877691534)) (lf 137453719142602) (lf 3318163)) (node (node (lf 9597722763) (lf 1135024767532761164) (lf 9597722763) (lf 9597722763)) (lf 7010591510958326464662) (lf 6912794663) (lf 819747502097350696)) (node (node (lf 3825393673) (lf 1130538757407031332) (lf 3825393673) (lf 3825393673)) (lf 16980091037) (lf 2007157) (lf 123158993141827)) (node (node (lf 31338833174565) (lf 1153002877594271752) (lf 31338833174565) (lf 31338833174565)) (lf 130305886871749) (lf 141304359002305) (lf 1008900885000323100))) (node (node (node (lf 1089541) (lf 1008918478394589230) (lf 1089541) (lf 1089541)) (node (lf 1369119578441187344) (lf 1108015258624950342) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 17248821469) (lf 3219847)) (node (node (lf 774704907278172292) (lf 1130534357481406472) (lf 774704907278172292) (lf 774704907278172292)) (lf 3825639465) (lf 16040960235) (lf 123156846370860)) (node (node (lf 14832345229) (lf 1130533261190987832) (lf 14832345229) (lf 14832345229)) (lf 2089151) (lf 135805995245751) (lf 774704900767711248)) (node (node (lf 92919941079177) (lf 9076437672385918910476) (lf 92919941079177) (lf 92919941079177)) (lf 130855844003982) (lf 3244303) (lf 123159664885788))) (node (node (node (lf 11074183301) (lf 1135030263480287284) (lf 11074183301) (lf 11074183301)) (lf 99517816152213) (lf 1990851) (lf 95668450738192)) (node (node (lf 44531361898509) (lf 1130538755796418572) (lf 44531361898509) (lf 44531361898509)) (lf 94905178124558540946620442) (lf 139104127393965) (lf 117659825102900)) (node (node (lf 29140078370853) (lf 138005084799046) (lf 29140078370853) (lf 29140078370853)) (lf 1459221259480481796) (lf 958569) (lf 109962840096784)) (node (node (lf 11745468587) (lf 7674584203072756809742) (lf 11745468587) (lf 11745468587)) (lf 1761491) (lf 3244337) (lf 963870387090145320))) (node (node (node (lf 10134610055) (lf 123158725656640) (lf 10134610055) (lf 10134610055)) (lf 31339772698647) (lf 16443613413) (lf 756694358065217564)) (node (node (lf 12147925139) (lf 1130531059751780372) (lf 12147925139) (lf 12147925139)) (lf 8389140541) (lf 16040960209) (lf 117660629622848)) (node (node (lf 88859811120682653817520134) (lf 1130538762238869612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 128107132035209) (lf 141304224653533) (lf 139651399532560)) (node (node (lf 1062952877763674276) (lf 1153012775078117412) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 135804116164759) (lf 3440961) (lf 1008901985585709100)))) (node (node (node (node (lf 1335429) (lf 900818893197967406) (lf 1335429) (lf 1335429)) (node (lf 1071961176664227982) (lf 9076861025044543668262) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8389369885) (lf 3342691)) (node (node (lf 909820592747806859) (lf 139653010866302) (lf 909820592747806859) (lf 909820592747806859)) (lf 9076653869361651826838) (lf 16577847527) (lf 123158389915688)) (node (node (lf 172041) (lf 137999849930790) (lf 172041) (lf 172041)) (lf 8523358271) (lf 16980549875) (lf 15034138691)) (node (node (lf 2751782921) (lf 7674584199774221926408) (lf 2751782921) (lf 2751782921)) (lf 114912724033677) (lf 17249050817) (lf 900815593455075356))) (node (node (node (lf 4630585349) (lf 1135030263077634094) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 9076897092324469669996) (lf 12148170899) (lf 12148170899)) (lf 106994141370981130044981282) (lf 3441021)) (node (node (lf 7527046286980775231620) (lf 639588121155059724) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 532537) (lf 68726792233005) (lf 1144008874291871788)) (node (node (lf 1564823) (lf 140754334187576) (lf 1564823) (lf 1564823)) (lf 12953559225) (lf 135805189939383) (lf 774711497837576208)) (node (node (lf 128104447402121) (lf 1153003977374351372) (lf 128104447402121) (lf 128104447402121)) (lf 184723389906960) (lf 3440925) (lf 6420241649148895789096))) (node (node (node (lf 1006706695) (lf 918844287360794678) (lf 1006706695) (lf 1006706695)) (lf 134702859493557) (lf 7315726437) (lf 112161125400592)) (node (node (lf 1140957193) (lf 1130504671069667342) (lf 1140957193) (lf 1140957193)) (lf 2056381) (lf 69826438291503) (lf 1144013272338382900)) (node (node (lf 99517413531813) (lf 1130533262801600592) (lf 99517413531813) (lf 99517413531813)) (lf 13490495621) (lf 1024123) (lf 117659824193552)) (node (node (lf 15772016811) (lf 9076861011850404134926) (lf 15772016811) (lf 15772016811)) (lf 14430134419) (lf 3506485) (lf 1008911880922071080))) (node (node (node (lf 2751602697) (lf 1008918479602548800) (lf 2751602697) (lf 2751602697)) (lf 65424633159703) (lf 16443547813) (lf 864780749122306076)) (node (node (lf 12147925125) (lf 140754333892628) (lf 12147925125) (lf 12147925125)) (lf 4094009373) (lf 17248919785) (lf 1135012670153392192)) (node (node (lf 127005338443943) (lf 140754334679156) (lf 127005338443943) (lf 127005338443943)) (lf 127557309112456) (lf 9335178535360133824700) (lf 138552827412496)) (node (node (lf 1062952877763625100) (lf 7674728330355460833316) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 16510541974) (lf 3195205) (lf 963870387358580780)))) (node (node (node (node (lf 1335431) (lf 900825490267832366) (lf 1335431) (lf 1335431)) (node (lf 3154485265) (lf 1153035866164822072) (lf 3154485265) (lf 3154485265)) (lf 15101304989) (lf 3309929)) (node (node (lf 42334217707533) (lf 1130484879457419272) (lf 42334217707533) (lf 42334217707533)) (lf 3825655861) (lf 1908841) (lf 810742501865848876)) (node (node (lf 237595) (lf 1130534359494672422) (lf 237595) (lf 237595)) (lf 12953575599) (lf 16443547829) (lf 138553498820732)) (node (node (lf 3825541157) (lf 7674674271766769500168) (lf 3825541157) (lf 3825541157)) (lf 8707854109071898132620) (lf 3350935) (lf 900819991501651996))) (node (node (node (lf 4630814725) (lf 963875885453672500) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 1876163) (lf 3383707)) (node (node (lf 1215997189231337478) (lf 1130504670935449612) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 106115288719529) (lf 15906726061) (lf 109964250431534)) (node (node (lf 1843393) (lf 1130533261996294212) (lf 1843393) (lf 1843393)) (lf 565315) (lf 1112522164304265398) (lf 117659018788880)) (node (node (lf 128105521160329) (lf 1153012773467504652) (lf 128105521160329) (lf 128105521160329)) (lf 1712333) (lf 3195173) (lf 1008900885805629480))) (node (node (node (lf 2617368583) (lf 1144024268729729078) (lf 2617368583) (lf 2617368583)) (lf 134702322458773) (lf 7315693637) (lf 14361845776)) (node (node (lf 10134659219) (lf 1130534357884059662) (lf 10134659219) (lf 10134659219)) (lf 1466539) (lf 16040911023) (lf 1135007172595253302)) (node (node (lf 125906229502117) (lf 140754334384208) (lf 125906229502117) (lf 125906229502117)) (lf 15369543813) (lf 2056435) (lf 123157516566544)) (node (node (lf 7315234853) (lf 9002758786880050085908) (lf 7315234853) (lf 7315234853)) (lf 14832672917) (lf 3522871) (lf 1144024267790204968))) (node (node (node (lf 92368171745412) (lf 1144037463540351040) (lf 92368171745412) (lf 92368171745412)) (lf 93696104703966975552176150) (lf 7449944167) (lf 117658213703708)) (node (node (lf 14429642899) (lf 140754333909014) (lf 14429642899) (lf 14429642899)) (lf 12953559213) (lf 1153052362330144976) (lf 14362935363)) (node (node (lf 127005875364007) (lf 7674476113383164837896) (lf 127005875364007) (lf 127005875364007)) (lf 1925323) (lf 14093884496544365527102) (lf 1008898685977034780)) (node (node (lf 7449468967) (lf 8781587017975575740452) (lf 7449468967) (lf 7449468967)) (lf 778267) (lf 3211591) (lf 1008911881190506540)))) (node (node (node (node (lf 1597579) (lf 123158725509166) (lf 1597579) (lf 1597579)) (node (lf 4362444841) (lf 1153055657374416952) (lf 4362444841) (lf 4362444841)) (lf 16980353229) (lf 3252619)) (node (node (lf 95118293049477) (lf 1130511267736879112) (lf 95118293049477) (lf 95118293049477)) (lf 3825655849) (lf 15638241481) (lf 109964250415148)) (node (node (lf 10478164998020038606860) (lf 1130511270958104632) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1564855) (lf 8523800679) (lf 139653010145347)) (node (node (lf 3825541129) (lf 9076861008551869251592) (lf 3825541129) (lf 3825541129)) (lf 16040730767) (lf 3178761) (lf 1008911880116764700))) (node (node (node (lf 13221568645) (lf 1135017069340753972) (lf 13221568645) (lf 13221568645)) (lf 93091568025198314593337364) (lf 1892547) (lf 89620666875920)) (node (node (lf 1171591) (lf 1130531059214909452) (lf 1171591) (lf 1171591)) (lf 105565532897448) (lf 15906676909) (lf 1135002774548742190)) (node (node (lf 1351843) (lf 140754334285892) (lf 1351843) (lf 1351843)) (lf 1663171) (lf 974965) (lf 109962705862672)) (node (node (lf 1044936279962468488) (lf 9076734909961325903884) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14027432137) (lf 3227943) (lf 900818892795314216))) (node (node (node (lf 4765048839) (lf 1135030263614505014) (lf 4765048839) (lf 4765048839)) (lf 9002839869819446395028) (lf 6778560549) (lf 138549404860432)) (node (node (lf 1946329107) (lf 1130493676355878932) (lf 1946329107) (lf 1946329107)) (lf 1548349) (lf 16040911023) (lf 109964048228416)) (node (node (lf 8412526040113556504708) (lf 1130538761970434152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1468229558381068294) (lf 14020088513050675216444) (lf 112163608428560)) (node (node (lf 130303739125901) (lf 9076861016248450646038) (lf 130303739125901) (lf 130303739125901)) (lf 134155184259220) (lf 3506491) (lf 1144037461929738280))) (node (node (node (lf 109962438189190) (lf 15034138824) (lf 109962438189190) (lf 109962438189190)) (lf 101717107859607) (lf 7449927751) (lf 1134992876326379548)) (node (node (lf 14429905047) (lf 137999715713060) (lf 14429905047) (lf 14429905047)) (lf 12685058205) (lf 140753462165712) (lf 139651399532611)) (node (node (lf 8486322021408760414342) (lf 1152999579059339272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 59928820162629) (lf 1153061709118554302) (lf 7084324429206577840156)) (node (node (lf 131403384971431) (lf 1153049058962374692) (lf 131403384971431) (lf 131403384971431)) (lf 2056413) (lf 3178833) (lf 1144024268058640428))))) (node (node (node (node (node (lf 1106053) (lf 1144031964640034860) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260774) (lf 9076626837863919976486) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1810525) (lf 3514795)) (node (node (lf 11476770955) (lf 1135030265090900044) (lf 11476770955) (lf 11476770955)) (lf 9076653869361651925158) (lf 16040927463) (lf 864783498371137576)) (node (node (lf 188425) (lf 140754334023716) (lf 188425) (lf 188425)) (lf 1564735) (lf 8389566579) (lf 123158994116684)) (node (node (lf 22542605918217) (lf 6789077433839769534472) (lf 22542605918217) (lf 22542605918217)) (lf 112713566560397) (lf 17249067233) (lf 9297933718055750565916))) (node (node (node (lf 872488965) (lf 123159665033262) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 9076861048134287851600) (lf 1466419) (lf 1466419)) (lf 17248821457) (lf 3375485)) (node (node (lf 918820095354028164) (lf 1130537656016338952) (lf 918820095354028164) (lf 918820095354028164)) (lf 466997) (lf 9224444023324234301610) (lf 123156845584428)) (node (node (lf 121506572181645) (lf 1130534360702631992) (lf 121506572181645) (lf 121506572181645)) (lf 1581121) (lf 140204310323415) (lf 109961631989776)) (node (node (lf 128104447402149) (lf 1152999579327774732) (lf 128104447402149) (lf 128104447402149)) (lf 15973613710) (lf 3424537) (lf 1135024764311535644))) (node (node (node (lf 13221666949) (lf 1144037462735044660) (lf 13221666949) (lf 13221666949)) (lf 134702322573477) (lf 1990819) (lf 98966985670672)) (node (node (lf 1140973577) (lf 140754333827084) (lf 1140973577) (lf 1140973577)) (lf 1564861) (lf 9298226494919463764140) (lf 123157383241780)) (node (node (lf 88255274414894044227608610) (lf 138005219033158) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 13758963909) (lf 7852597305) (lf 117659421491216)) (node (node (lf 11611234443) (lf 7674674275065304383502) (lf 11611234443) (lf 11611234443)) (lf 1990867) (lf 3375413) (lf 1008906383363850280))) (node (node (node (lf 11208351879) (lf 1135017070146060352) (lf 11208351879) (lf 11208351879)) (lf 65424767508519) (lf 15906676933) (lf 774708756574732316)) (node (node (lf 99516339626117) (lf 1130533258775068692) (lf 99516339626117) (lf 99516339626117)) (lf 4094074925) (lf 17248936169) (lf 123158188548160)) (node (node (lf 88859811120685952352403462) (lf 1130537662861443182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 127557309112516) (lf 9445872513900345131196) (lf 117661435002896)) (node (node (lf 1062944631225090188) (lf 7674674287159932289060) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16510542034) (lf 3522881) (lf 900818893063749676)))) (node (node (node (node (lf 1597573) (lf 1008905284254859310) (lf 1597573) (lf 1597573)) (node (lf 8781505959233624260750) (lf 1153056755678101542) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1843421) (lf 3178857)) (node (node (lf 1155085) (lf 1144052858179534972) (lf 1155085) (lf 1155085)) (lf 9076653868811560468630) (lf 16040911015) (lf 1134999476013858856)) (node (node (lf 466965) (lf 1130517866820010022) (lf 466965) (lf 466965)) (lf 4228309039) (lf 16443662517) (lf 138552827732092)) (node (node (lf 7046766631) (lf 1153011673687425032) (lf 7046766631) (lf 7046766631)) (lf 130305886822541) (lf 17248821441) (lf 963865988238262300))) (node (node (node (lf 2483134469) (lf 1144037462332391470) (lf 2483134469) (lf 2483134469)) (node (lf 16308936883) (lf 1153056760375722092) (lf 16308936883) (lf 16308936883)) (lf 1892581) (lf 3506557)) (node (node (lf 918828892453707908) (lf 1130484879725854732) (lf 918828892453707908) (lf 918828892453707908)) (lf 466985) (lf 13429720636300764741676) (lf 1144008871808360492)) (node (node (lf 12751913102) (lf 138001863196740) (lf 12751913102) (lf 12751913102)) (lf 17248559293) (lf 1144050111280365782) (lf 783718697226534928)) (node (node (lf 101716168319113) (lf 7674584201973245181964) (lf 101716168319113) (lf 101716168319113)) (lf 22549241872) (lf 3490077) (lf 7084324435803647606824))) (node (node (node (lf 2617319431) (lf 117661167435830) (lf 2617319431) (lf 2617319431)) (lf 101716973625493) (lf 7852597349) (lf 112155286855696)) (node (node (lf 44531361882121) (lf 1130511268139532302) (lf 44531361882121) (lf 44531361882121)) (lf 1564851) (lf 1958123) (lf 918834390481076278)) (node (node (lf 99517145063557) (lf 1130534362313244752) (lf 99517145063557) (lf 99517145063557)) (lf 125907571875973) (lf 1040507) (lf 123157382332432)) (node (node (lf 8633859947400709554314) (lf 1153056754067488782) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16443400389) (lf 3359031) (lf 117661167321128))) (node (node (node (lf 9740061023700435124228) (lf 123159665180736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 93694038668630720082395158) (lf 15369543845) (lf 109961632309276)) (node (node (lf 810733704834072708) (lf 1130494776001740822) (lf 810733704834072708) (lf 810733704834072708)) (lf 8389107757) (lf 15906709713) (lf 112163608428611)) (node (node (lf 100616656707719) (lf 140754334695542) (lf 100616656707719) (lf 100616656707719)) (lf 1679563) (lf 2089087) (lf 139652339056656)) (node (node (lf 1433647) (lf 936838887815823396) (lf 1433647) (lf 1433647)) (lf 135254360342678) (lf 3293509) (lf 1008906383632285740)))) (node (node (node (node (lf 1597575) (lf 963875885051019310) (lf 1597575) (lf 1597575)) (node (lf 4362461225) (lf 9076843020541638803512) (lf 4362461225) (lf 4362461225)) (lf 1810637) (lf 3342697)) (node (node (lf 42334217805837) (lf 1130493675550572552) (lf 42334217805837) (lf 42334217805837)) (lf 3825655861) (lf 1621353597059760168) (lf 819749701120606252)) (node (node (lf 1286173) (lf 1130537658029604902) (lf 1286173) (lf 1286173)) (lf 1581247) (lf 1135041812513980596) (lf 138553498501187)) (node (node (lf 2751766537) (lf 8560117987306438590472) (lf 2751766537) (lf 2751766537)) (lf 8707854107422429315212) (lf 3449251) (lf 1008906382558543900))) (node (node (node (lf 9463472261) (lf 1008911881727377460) (lf 9463472261) (lf 9463472261)) (lf 31339638464533) (lf 1876131) (lf 3408255)) (node (node (lf 1171595) (lf 1130511268005314572) (lf 1171595) (lf 1171595)) (lf 106115288703145) (lf 139104127639725) (lf 918829992434565166)) (node (node (lf 15033958556) (lf 1130534361507938372) (lf 15033958556) (lf 15033958556)) (lf 581699) (lf 1144050110474928310) (lf 123156576927760)) (node (node (lf 828755251310133384) (lf 7674674273965792755724) (lf 828755251310133384) (lf 828755251310133384)) (lf 15101206729) (lf 3309861) (lf 7084333443002902364200))) (node (node (node (lf 4764852231) (lf 1008918478931460150) (lf 4764852231) (lf 4764852231)) (lf 6936804533563976614036) (lf 7315693605) (lf 14362894352)) (node (node (lf 14161191059) (lf 1130537656418992142) (lf 14161191059) (lf 14161191059)) (lf 2056371) (lf 2089199) (lf 1135007169977540662)) (node (node (lf 6641602578041397330052) (lf 1130533264412213352) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412634141899923931268) (lf 2056427) (lf 109964048203792)) (node (node (lf 7315234829) (lf 9076861015148939018260) (lf 7315234829) (lf 7315234829)) (lf 16443285653) (lf 3359035) (lf 1008918477991936040))) (node (node (node (lf 109960357789828) (lf 123158994157644) (lf 109960357789828) (lf 109960357789828)) (lf 93696104730989123407757334) (lf 7986815079) (lf 123156242333724)) (node (node (lf 118209782145171) (lf 1130494776941264932) (lf 118209782145171) (lf 118209782145171)) (lf 12953559197) (lf 140753462198504) (lf 15034024003)) (node (node (lf 6715398561535624495238) (lf 1152998479547695112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1663115) (lf 141304358953199) (lf 6420241642551826022428)) (node (node (lf 7449468943) (lf 9002947946860493013028) (lf 7449468943) (lf 7449468943)) (lf 104576584825608356753915930) (lf 3227975) (lf 918844286689706028)))) (node (node (node (node (lf 1335443) (lf 1135017068938100782) (lf 1335443) (lf 1335443)) (node (lf 3020234769) (lf 1153056756886061112) (lf 3020234769) (lf 3020234769)) (lf 14832738461) (lf 3424633)) (node (node (lf 112710479093893) (lf 137997836664840) (lf 112710479093893) (lf 112710479093893)) (lf 466999) (lf 15638241449) (lf 918828892922937388)) (node (node (lf 85837127663780156267462668) (lf 138001057890360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 17114325175) (lf 8523800631) (lf 139653010710654)) (node (node (lf 7046897705) (lf 1153056753664835592) (lf 7046897705) (lf 7046897705)) (lf 16040681615) (lf 3211529) (lf 918844285615964188))) (node (node (node (lf 10000375941) (lf 1144024268595511348) (lf 10000375941) (lf 10000375941)) (lf 93091568025198314593222676) (lf 1892515) (lf 85766403489808)) (node (node (lf 1433743) (lf 1130533258238197772) (lf 1433743) (lf 1433743)) (lf 105565532881064) (lf 16980484301) (lf 1144009973803499566)) (node (node (lf 1368227) (lf 138004279394374) (lf 1368227) (lf 1368227)) (lf 1728707) (lf 974953) (lf 117659287257104)) (node (node (lf 1044936279962452104) (lf 1153035863212032012) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 15101206733) (lf 3309863) (lf 1008905283852206120))) (node (node (node (lf 9597689991) (lf 1144037462869262390) (lf 9597689991) (lf 9597689991)) (lf 9002857884217955877012) (lf 16443580645) (lf 138546787147792)) (node (node (lf 3557007381) (lf 1130494775867523092) (lf 3557007381) (lf 3557007381)) (lf 4362575925) (lf 17114718383) (lf 109964250579008)) (node (node (lf 1368103) (lf 140754334580840) (lf 1368103) (lf 1368103)) (lf 128107132035269) (lf 14020088513050138345532) (lf 14362935312)) (node (node (lf 103915460010125) (lf 6789149506826970382372) (lf 103915460010125) (lf 103915460010125)) (lf 134154513055892) (lf 3350935) (lf 7084333445201925619756))) (node (node (node (lf 109962438189188) (lf 138553499123836) (lf 109962438189188) (lf 109962438189188)) (lf 135802102669479) (lf 7449927719) (lf 774711505823563816)) (node (node (lf 963870385950048390) (lf 1130531060825522212) (lf 963870385950048390) (lf 963870385950048390)) (lf 16980091061) (lf 140753327947984) (lf 117661435715660)) (node (node (lf 8486322024707295297670) (lf 6051198663690790535176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 44535388872717) (lf 1148555360443678910) (lf 900814493943431196)) (node (node (lf 131403384971407) (lf 9076861023945032040484) (lf 131403384971407) (lf 131403384971407)) (lf 1728715) (lf 3244369) (lf 963882481986666540))))) (node (node (node (node (node (lf 1138821) (lf 1135030262943416364) (lf 1138821) (lf 1138821)) (node (lf 1071952929991475342) (lf 1153022670817132582) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8389369933) (lf 3162467)) (node (node (lf 13624254603) (lf 1144037464345657420) (lf 13624254603) (lf 13624254603)) (lf 9076653869361651925142) (lf 16577798375) (lf 109962438402088)) (node (node (lf 466967) (lf 1130504672680280102) (lf 466967) (lf 466967)) (lf 4362592311) (lf 8389566565) (lf 1135019267223158860)) (node (node (lf 57727112241189) (lf 1153003977105915912) (lf 57727112241189) (lf 57727112241189)) (lf 130305886871693) (lf 17249067201) (lf 9371720694350722990108))) (node (node (node (lf 1409359877) (lf 1135024765519495214) (lf 1409359877) (lf 1409359877)) (node (lf 3691421747) (lf 9076861061328427384936) (lf 3691421747) (lf 3691421747)) (lf 140752589652176) (lf 3391869)) (node (node (lf 918828891447050372) (lf 1130538755527983112) (lf 918828891447050372) (lf 918828891447050372)) (lf 4362543145) (lf 1941613) (lf 123158389948460)) (node (node (lf 990895282651824268) (lf 1130537659237564472) (lf 990895282651824268) (lf 990895282651824268)) (lf 1441187619047702584) (lf 140204310323383) (lf 117658213384208)) (node (node (lf 101716168335497) (lf 6051198665889813790732) (lf 101716168335497) (lf 101716168335497)) (lf 15973564558) (lf 3375389) (lf 1135030261869674524))) (node (node (node (lf 13221798021) (lf 900825490804703286) (lf 13221798021) (lf 13221798021)) (lf 103916265447589) (lf 8929278100447367282850) (lf 105564055535632)) (node (node (lf 44531361898505) (lf 1130484879860072462) (lf 44531361898505) (lf 44531361898505)) (lf 1548467) (lf 1957999) (lf 123157382455348)) (node (node (lf 88255274378863047984037892) (lf 17181925446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907840344261) (lf 860217) (lf 123156979630096)) (node (node (lf 15772000427) (lf 1153022669206519822) (lf 15772000427) (lf 15772000427)) (lf 1728659) (lf 3391797) (lf 900825489865179176))) (node (node (node (lf 11208417415) (lf 1144024269400817728) (lf 11208417415) (lf 11208417415)) (lf 65424767508503) (lf 15906676901) (lf 810733699330375708)) (node (node (lf 10537312389) (lf 1130534358286712852) (lf 10537312389) (lf 10537312389)) (lf 4094074909) (lf 16040927441) (lf 123158187761728)) (node (node (lf 100617059377319) (lf 1130538762373087342) (lf 100617059377319) (lf 100617059377319)) (lf 114362699776136) (lf 9445872513900345000124) (lf 123158993141776)) (node (node (lf 1062952877763674252) (lf 8560118002699601379364) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14430126230) (lf 3547567) (lf 1008905284120641580)))) (node (node (node (node (lf 1138823) (lf 900819992709611566) (lf 1138823) (lf 1138823)) (node (lf 3154485289) (lf 1107986671322316856) (lf 3154485289) (lf 3154485289)) (lf 15101305037) (lf 3211625)) (node (node (lf 24740957921293) (lf 1144052858850623612) (lf 24740957921293) (lf 24740957921293)) (lf 1515577) (lf 16577781927) (lf 1144006675268616232)) (node (node (lf 466953) (lf 1130531060959739942) (lf 466953) (lf 466953)) (lf 8523341879) (lf 16980549861) (lf 138552827412547)) (node (node (lf 31338833174537) (lf 6789149491433807593480) (lf 31338833174537) (lf 31338833174537)) (lf 8707854109071898132676) (lf 1157564759124213952) (lf 1008901984511967260))) (node (node (node (lf 4630618117) (lf 1008906384169156660) (lf 4630618117) (lf 4630618117)) (lf 12282388627) (lf 1925349) (lf 3539325)) (node (node (lf 9961448974183116652550) (lf 1130493675819008012) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 106115288719541) (lf 16980484331) (lf 819750800632234030)) (node (node (lf 1581213) (lf 1130517868833275972) (lf 1581213) (lf 1581213)) (lf 17248559289) (lf 1144050111280365750) (lf 864783491727163408)) (node (node (lf 128105521160357) (lf 9076536751577721241612) (lf 128105521160357) (lf 128105521160357)) (lf 14027432137) (lf 3522845) (lf 900814494748737576))) (node (node (node (lf 4764803079) (lf 123158725574710) (lf 4764803079) (lf 4764803079)) (lf 134702591025317) (lf 7047258181) (lf 14361583632)) (node (node (lf 5435957261) (lf 137998239318030) (lf 5435957261) (lf 5435957261)) (lf 1564843) (lf 16040943791) (lf 123157516673078)) (node (node (lf 125906229469349) (lf 1130537660848177232) (lf 125906229469349) (lf 125906229469349)) (lf 15369609413) (lf 2072827) (lf 109963377033232)) (node (node (lf 1417261) (lf 7674584206371291693076) (lf 1417261) (lf 1417261)) (lf 14161584277) (lf 3408183) (lf 123158725460008))) (node (node (node (lf 110512261111943) (lf 1135024766727454784) (lf 110512261111943) (lf 110512261111943)) (lf 93696104730989123407855654) (lf 9003074085041038983332) (lf 109964250284060)) (node (node (lf 1237015) (lf 137998776188950) (lf 1237015) (lf 1237015)) (lf 8389107741) (lf 17248919761) (lf 112163609403468)) (node (node (lf 127005875314855) (lf 5239505895649074839560) (lf 127005875314855) (lf 127005875314855)) (lf 15772262603) (lf 14093884496544902529086) (lf 138553498501136)) (node (node (lf 3154468903) (lf 8560226089090658467876) (lf 3154468903) (lf 3154468903)) (lf 778333) (lf 3342661) (lf 900825490133614636)))) (node (node (node (node (lf 1204363) (lf 1008911881324724270) (lf 1204363) (lf 1204363)) (node (lf 3154452497) (lf 9076861034940148318264) (lf 3154452497) (lf 3154452497)) (lf 2072797) (lf 3178861)) (node (node (lf 95118293049483) (lf 1130494775062216712) (lf 95118293049483) (lf 95118293049483)) (lf 4362543159) (lf 15638257865) (lf 864785697394393132)) (node (node (lf 10478020865789331144716) (lf 1130538757541249062) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 17114341567) (lf 2023543) (lf 138553499082876)) (node (node (lf 7046766629) (lf 9076626821371245559816) (lf 7046766629) (lf 7046766629)) (lf 8707854109071898083468) (lf 3514795) (lf 900825489059872796))) (node (node (node (lf 10000343173) (lf 918844287226576948) (lf 10000343173) (lf 10000343173)) (lf 64325255864357) (lf 1925351) (lf 3441023)) (node (node (lf 11745222795) (lf 137998105100300) (lf 11745222795) (lf 11745222795)) (lf 105565532897460) (lf 16980484325) (lf 123156980588590)) (node (node (lf 303139) (lf 1130537660042870852) (lf 303139) (lf 303139)) (lf 680003) (lf 9372058511608756486326) (lf 783720896249823248)) (node (node (lf 1044936279962468516) (lf 9076626823570268815372) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1712329) (lf 3326245) (lf 900815594260381736))) (node (node (node (lf 2617434119) (lf 123159665098806) (lf 2617434119) (lf 2617434119)) (lf 9002857885867424759972) (lf 7852564549) (lf 15032934416)) (node (node (lf 945853788350218387) (lf 140754333843470) (lf 945853788350218387) (lf 945853788350218387)) (lf 2056363) (lf 17114718383) (lf 1144014371850010678)) (node (node (lf 8412490009117514285188) (lf 1130534363923857512) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 179225160597510) (lf 2072701) (lf 117660629598224)) (node (node (lf 95119232770189) (lf 1153055654958497812) (lf 95119232770189) (lf 95119232770189)) (lf 134155184259268) (lf 3391803) (lf 123159664984104))) (node (node (node (lf 900812293645844612) (lf 1135019269706186828) (lf 900812293645844612) (lf 900812293645844612)) (lf 101717107957927) (lf 7047274567) (lf 123155771842588)) (node (node (lf 12282159239) (lf 1130504672546062372) (lf 12282159239) (lf 12282159239)) (lf 16980123837) (lf 130857723298000) (lf 138551887888451)) (node (node (lf 8486322024707362447522) (lf 6789041405042750504968) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1679437) (lf 1153061709118619886) (lf 6641602571436743295004)) (node (node (lf 61026049810471) (lf 9076734923155465437220) (lf 61026049810471) (lf 61026049810471)) (lf 1810643) (lf 3293511) (lf 123158725492780)))) (node (node (node (node (lf 1597587) (lf 1144024268192858158) (lf 1597587) (lf 1597587)) (node (lf 4362444817) (lf 1153035866970128452) (lf 4362444817) (lf 4362444817)) (lf 16980353181) (lf 3449251)) (node (node (lf 112711552835717) (lf 1130531058946473992) (lf 112711552835717) (lf 112711552835717)) (lf 4362543157) (lf 15638012073) (lf 117659288231980)) (node (node (lf 10537312397) (lf 1130517868027969592) (lf 10537312397) (lf 10537312397)) (lf 1564847) (lf 140204310421719) (lf 1144052854756982908)) (node (node (lf 7046766601) (lf 6789041407241773760524) (lf 7046766601) (lf 7046766601)) (lf 15973613770) (lf 3293449) (lf 123158725361692))) (node (node (node (lf 11074117765) (lf 1008918478797242420) (lf 11074117765) (lf 11074117765)) (lf 101716973740197) (lf 1925315) (lf 92369915805712)) (node (node (lf 9346855575561) (lf 1130534357749841932) (lf 9346855575561) (lf 9346855575561)) (lf 516147) (lf 16980484269) (lf 1144009971319988270)) (node (node (lf 1400995) (lf 138004547862598) (lf 1400995) (lf 1400995)) (lf 1459221259950268482) (lf 7986815033) (lf 123156845395984)) (node (node (lf 1400875) (lf 9076861010750892507148) (lf 1400875) (lf 1400875)) (lf 15101206729) (lf 3326247) (lf 7084369471799921393704))) (node (node (node (lf 10134560903) (lf 918844288031883328) (lf 10134560903) (lf 10134560903)) (lf 9002857885867424645268) (lf 15638241477) (lf 139648916504592)) (node (node (lf 99516339626131) (lf 1130504671472320532) (lf 99516339626131) (lf 99516339626131)) (lf 4362575917) (lf 16040960233) (lf 918839888039215168)) (node (node (lf 30239724216359) (lf 1130534364192292972) (lf 30239724216359) (lf 30239724216359)) (lf 114912455598217) (lf 114852565098911132447113276) (lf 15034023952)) (node (node (lf 130303739076749) (lf 7674593222366639472676) (lf 130303739076749) (lf 130303739076749)) (lf 1098999269451923604) (lf 3375425) (lf 900815594528817196))) (node (node (node (lf 1138699) (lf 139653010751614) (lf 1138699) (lf 1138699)) (lf 135802102669463) (lf 7986798663) (lf 783718705078321192)) (node (node (lf 1543675913) (lf 1130533259848810532) (lf 1543675913) (lf 1543675913)) (lf 12684992669) (lf 16577896691) (lf 117661435002947)) (node (node (lf 1384489) (lf 6124985639985762959368) (lf 1384489) (lf 1384489)) (lf 59928820162573) (lf 17249067261) (lf 7527046286976412385308)) (node (node (lf 131404458746023) (lf 1153055656032239652) (lf 131404458746023) (lf 131404458746023)) (lf 2056403) (lf 3277139) (lf 1008918478260371500))))))
set_option maxRecDepth 524288 in
private def p17953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7cc58a816096370db41c94b1780ba01d22bac48b0ae92a7e09c81f3153d2a7654e849495ff11dc56d4a75827a0a0453a4afd95c61252575c3fd07d92b5609e827d091e05da4f5c36d073d17ae09e85ea86870ccc227834287a72bac4f543cf87a60f3a4d6c2fb0269058e09c8162931711dc56e45758aea14b20bec067027a0a040be462188ee0d622f8c98b13da000c0cf833508ee013c1ad85f10c42043c082810b0b3627944ec89cf01a6150c4fa825115aa032c4d6803d023e03b2575c3d513e92b8605b802095bf10342134a7d82722b824f8c9f7000614e44fa89f904a20cbc15e49ef889e11cc24a4623819601b230ac47715c517ae2478afc8bab0ccc0158a7c8b83168430a84948b7318542d0445789ba2a221cbc5c1044502c601b807880ff01fc05842b9807601d20b2c6330baa0b0a024c415072d000e4f889ef13da2c5c001806113be01744e181f10092017c4ec8483027206cc19a8005001e0d6c2f985f70c46180c2f585bd02ca098413582b913ee121c57f89eb0202273c12889f515be115c017833f135a0ddc583400393e227b458d89df0906262c5758063138601240c580c515de16e4310859b000601b2577c13903162bba575caeb13152c6e4c5806715d52c5e58d8b16963b05fc03d4b1b93ca017c08389d8962f2794087898a87c300dc03a43dd87ba0fdc1f0447f80b611fa576c2f303c127c64f6833515da262c4f78b1703662c6c4ec8a8713be016c2418b1d06c227ac039802306b617cc31185eb13e20d0a58dc1b302022c6a58ec1b300f52c5e4f689e5162e043458dc9cf163300dc0394b1793ca05fc0d589df0906016c19a829d15e62c56573835a962702c412f85f4962300d403945c18b8216e2587c03500e92bfe1b08afe96070ce40208b02961b2b6c5794b0b8492090416c447f88fe2b9c1324b0986da0e8a132c13904c92c1e08f80a4960b00841e3840295cf2b9c2fb4b03871a0d52580c33306852be623d835895b72b6c2df49f188a62be44f84af1809e11fa56ac06d021e0414085802315aa27944ec89cf023e09445674aed93de2bb4578417b827a05ea57fc45f09412bb60cd89e515da062c4ef42658902099257ec27d02f52bee2418aaa95f313ac4fc4af7866600ac1a14af583960b62578caf113dd2bce09c848302c52a1e2448a8695e3043c4f28af113be2bb62448aec95e327b457584830272013c19a835b0bee04a430189c30b7a2bbe0f8816095db2a1c575c10513b111fe19a847e95d3047c09a4ae78c0616f2572ca970bd12b8e1ac8a950c19000e03389df13da120c03189c3000600040574ae183e6058256fc33308ae0d0a56ec5a115b717742fc835886af0cd41ab4ad987860fa256bc03d023e2aba56ac029004a26b223fc47f06b5167e301859e8517017c03c428985120b341454ad3806a2afa2d1c45d094102be09c81f102c202bc2dd825f8c36168a12dc25f058e096a2bbc4d50aed29a61908a6895a30db41d04acf81a603b21e7c3cf08052b3604180a2959713fc28a4ac989fe11a428a4ac786320a0a562c0930f4118562ee8614952f188454b4ac389fe2ada560c0e904b12afe04180a6957b020c01045358aa2153c2c745318a6210e429a4abb827a05f6247817c95730c4c53645d18c3e174255bc48b0aea14ba55ac55105b12ace0f181eb038a0292558c52f0a5a0a041f34aaf81060292556c13f038a0082555c04f1535099613281629553004c2234aa789060d6619a8358954b04f42468446954717942cd4aa1834e123403081788b6701b42d986230b39170e30d85c2953f12540b08a9d8bca18322e0c6210b8117ee54a85fa95370cd41ac8a9980da17c4310859a952f0cd42f8835a8c3b0a7415588468b2b165430e434186660d0254ac6210be11f0613287c0828f04dc0a34a93836e06f40b480748ab3152c2ac4a918666113c1a040ad8a22159a054c3230af5001e054800701590e4620a834507212a3e287850b088d2a3617684ab0ab92a2e18b857a8ad3106c2b443e38a9e159c2b484ff08c6111a03ec13b007211ac12781ad02b101ee03e800500f5021e00b808701fa0f8c20145a58c3e1692544c3210af92a1e09e827b035205ea1e8c451028d0f361e683d1080515f62a8857c950b0ce409d804700412a0e1e18402950310542014a7f88da011c1aa45b78c4616ca2c9c5930b6d29f6530834294f7103c1b683b1072129e6205880694ef15440be848d091e15f253ac48f02f529ce09e817c94e302f410440e181ce03840104a6f817a29b60e1820894d710541ec4a698aa213742bd4a6787860f7a532c54f0ad117b631185ea8b6b17b430185b494c7172430f85aa94c317ac311860e94bf1424174855a94bb172430f862a94b7070c1024a59885a14ba52bc5970c592956245852e949f0b9c5274a53827e050416c4a518386079a303c54b0c0d293e2a5840b0a12156a51bc307146d293651d8326949717842d4c6290b5129260a582f903c1171e31485c6948f0cec19e8402948b08fc51f4a4381b2140c1ed4a41845228fe0e182f905b128f6089840b023128ee31385e094730c24183880e946f089c13846078816156a2f2c6210b7116662cc85e48b231644303842a946b0f0c1ed46278c52189a318c6330c6128ce04681e694630be40f145978b2e16b2517c373073d) (ReplayFast.packedGroup 6 0x98e09489da84bf01b4551813882c7097c1318a27005e266c0c5819b032a282c50b89fd13b2010c0b189da86af05fc017899b12c611840ac85f113b60d5c0338b3e8be300bc4cd810301fe285c12689d484c700bc0cf899a84bf00bc4cd825f032a27f212fc02f1336098c50b825f06af062c5054263805e066c4cd425f82fe00bc4cd819f144e11844ec815913b609340b1c0ff13a901461238050805b00b40e88146806300c411a814880af015c131816281670be4528407f882a2c6a01cc5ef0b260522017c02f016600e44fe807f004600ec01a8a21137e07440ce407f805e288c01c807f144e27f402f835708b6097a1abc07f144e0d5c4fe436380b6120c53e435780be0d5c2f98073035627b4505435780be17b4592825f94420d8403a407f93fa01fc12f8b2680ff008c01d8035144226fc0e8807e84bf114423b80b315de069c50581dd9542125201cc02f007207745138547142e06b457741dd807200bc0d88aee816705fc05989fd00722bba059c1970302064c5138a0b0103276450b407f832e0672017c02f144501460ee8154805f276c04089cb005e26fc01a83eb00fe0144505806113ce01dc12f8a2680a3014424183590bf216fc58e8a8c80ff276c4e5805100fe289c23b83590bf216fc0598a0b031a2a32059c9db1396014403f8a2708ee0d642f985ed00c202cc512835f144217c44ea8b1904bf069c59340b380fe276c1d484f709b227c4595407f93b6272c0288363144a03241ab85f5074a097c24280b3141606ac03083a502f22c640f6807e816701440594081805e26fc01a805d00e6276c0408a0b034e06ac5964081944602044fe817f09062cac2fd81b30c1a289c572c451092902060d68b2a805f276c04089cb005e017459c419d88b6051c2da8b00805f276c04089cb00ba2cdc01783eb0e662b940ce8a2695cb02341b0836314422894024837d0ec906760ce8197142e2cc44fe402f819e289459a8363144628845138059005e11dc1a1cae506852cde0bf89db1682282c0838a17035a06cc4fe8a27005a0744228847916270f44057c5b70c1e1252040c9db0102030459b8b13163205fc0578a0b1683069c59540af815e120c5114b1380a201845118a0b090607c45898358966f2cdc4ed4b3f891211840bd817902b2176c0ab4b3d88da056259dc2110e892ce603a8037166f04044ea4b3580760d7c03b4b3388da055a598c07d165f150c5154b2d964e289a595c107142d2ca601c8072964f151c50b4b2580662c02553c479154d2c86241805b163f07cc3144a8788ee0d642fa8a950bfa18345434201840227762468a728c37080430d465580b20d6203fc05506ae19542fa89c304be01fc4ee4b15891e05e2581c1cb088d2be61b68375160d0eae1d5835895e70db41c74aef80be01ca573c619084d2b8e08a813495632b8c4fc4aa7889e125430685e5146d2a8630685fb952a27b21d5c5fb0755298607180d68aeb13fc2ba433394c20cca543c3ab092a0ddc5434a9f84c227ca54dc31b02592a360f88138951713641d244a1890e1282543c44906a929fe13189f294ef08ac06b49e78356018403b49dd827a12340bd8021045e035a30fc61f13ce06344ee4a7586e2022a059c1f10165297e4fc844f0062183c520c5ed160128de02981f108f204e24fcc44f092927ce4f68ae713e518ce02a86328c5318a44f649e188ca0d524e1c3fd074118ce4f6848303e218a62fc85bf0271187e0ce818913c1186e24681788c330fe41d0448189022a6a043c00f010d182e02d8b148c13123c55840af80a602ba1e9c03d07a50d6e23c835a8c07112c58f4601827a29da2ffc3391385179e0268aee87a304dc1e8455f8a962a32056c54f015904660898118867f152c2af4145826e05120a4c1370291046e089811a823b044c08e41178226045a199c333067d05861488a36827304e40b0456f8a9a15ba2b8c54d0ae117762a58a5e8ab7152c2ad455d8a9615722b9c54d0ae5174e2f385d28b5f179c2d745a18bba16822fbc6030bed172630f85c887eb18a41fa45d78c52175a2e6c6330b990f0630c83c08bfb186c2fe442b8c1610aa2ecc60908550fd630083f4878317fc1e042c38bb20b0a2ebc5d7058527de02a8af893eb017c58849f380b62bca4f8c13d154115de2a8857693db016c55345698a9e15a24f2c5511515073609f81cc8af315442bc457b8aa215ea0bcc13d02f105de09e817682b704ec0ad4159827605620abc13b02ad05d609e8174894b155425245678a9e159a2b2c54f0ac908c60a0823082ab04ec0aa456b8a9e15aa303c2ef0c0d0d5619c835493bf019c53a49d980ce2a1a054c5510151273e19c8a7e93870e2c1aa400393da000c02a89c30252273a0f5c3c307c907960f282c903d5273e00189d900b227b22f8c03106850f4e08f80ed002e028a1adc18d153d000e1ad89ed0be2000c52089e50a7a150c4fb89f513f22c8c13f84ff13e6277a1adc9d906b604044e7435b800627c44ef83d313da000c23b833506b617dc3018613164127c652089f113c929062a3800293e317c40d38b2313e10f4e226844f07a518162328b028bb70c6452045ad8b5a0b0c30285da964701840d385ea9643000c23b8b208b7f17742df4b21831a125258fc19d09292ade1b8839293e7000c55b89f3162b04e423b8335031a)) (q (ReplayFast.packedGroup 6 0x7d60fa80c104452bae0cb8b12815b105c17e80ac95bb025408d44b1896212e4223446588ca118c1eb4acf876e2a2e05e8a8a952f17442f14a7d827e04f41014a5d81e603e40104a2d87860f62515c1c9041128a625b84af088d289e25e8394944b125c1b24a23813a049a510caeb074d285e1d98b0894170bac047811a93fb059c10349bf8606159a105c41f137d081e10582cf040d27c62c28a6893b714744234177891e05da4eac3cb01ad0b9617b8a64854701940ba423d85ca050c151823c93970dd4045435781b20d5a4dfc30314c9157e203855e933714842938963897612cc223461b861615c20b1c30102c517c60b682828bd3089c06ac2e901aa156a0b1c41102c5179e24681768b3b135c190820500ca0822230c22f08b30f1c06b41638b12058a217c2ef0816129c2ae44298ac2078a1e7c14b04ad0eae1e183e686af140c12c426381b2096a0eec0650041058e25f8a64824b037408c40d594ba08ea05fc2d303c5014606c83d880630c3c28e8570805f059c101402d88b600b2008c011006200bc4cd8963073a0144015802714420f3c4ea405180a200c4008802f13360e6c51281dd02c6098a028c0310022288c017899b073a077405f805102c6258c2ce859b0bda16dc54a89ed06b2282c214813d00ca06940d489fd142e00b40148459028e05244df8a2b039e08d404189d5007a0f54510834106ee02ac0928a4708060354010426381a201b2031c06301a62a12100c02d019616ca0eec02f159e266a05fc02f13362b3c511802f133602fc0158a21004e0d5c4ea40bf944e11dc56e80be831f019410040bf82c600bc4cd806d01a2063c5124051944600c402880bf13fa114401880110096282c241816303b902fe51180bf13aa2c9400840bf84c6289c0218461017e04a400842bd84c22c32131c02f1336098c50b810913aa02044f8426380220af42f88262857b0af41978a2c831f00c41cd8010817f00c4008804b1416276c0b18a7f142d012e032861a802300bc4cd8011141610bc0258185031e010c4fe404b805e266c4e5804b017e288401583ab00da166c2f2801114162a34017899b1396012c05f8a2100560eac036859d0bda10a458043ab939600bc062899a817f10bc02280bf031f10bc0088a0b005e266c0c2818f032227f450b8461144d02fe017899b139603141d580bf137e10bc022802f1336272c025806d020a043c01489db142e17a44fe43ab8b362a540088a0b13da288a05fc42f017e0d5e1d58a26817f272c017899b017e009421780450022282c5118483155606141ab89fc8a0300fc0ab442f93aa00bc4cd80270022282c4e5804b0316031451184830bce16f42cf806c83ff010c23041fb8a0208c20aac1790bb605ea040c04308d6094c0ac4011805e266c4e580c5009600440bf8081144609dc4fe81a1164d020602880308023272c018801100a3289c2728a2c802300c4246801100a213640bc4051805e266c0338080802300bc4cd819f018a00c4246804b12c6285c0aa817702f607fc0fd8a230022001413b89fd00a20b6411f8231086205620aaca17005e266c0cf80c5006213640aa4051805e266c025827713fa014421789be84ef11dc514415584ee09e4018848d005e266c0258179001e0014511847702aa27f4514c02908a217020aac96302aa10bc4df805114f910be23b802f13360094555415582aa055c123842f015f073416c40818206276a018ca2902c600c45138081137e2a5c4fe845108e602bc0164a97952e166c2f28a2902c600bc4cd8afd1416013423e4afd952e167c3098a290062289c239816313f212545108449089a151c0238a2b142e093c0d08158952f00bc4cd8a97159f013c5114a97805e266c04089bf004a058c31145c18b8201b201cc03d023e2b3c1198039160102060408a2294fb075c16c45e9823e034c12680ec810300bc4cd804f145200c4513847302c602040208ab114410206017899b145200c4513847302c602044e585e9018a2aaa4f8c545145517a60188a27005e266c0158027144227541d5c3d5165d0206041802f1336013c5148031144e11cc040802b004e28844ea8b0706ee0e2c51280d107550206041802f1336020451085e9144a0e2c583810b13a917a6017899b145200c4513847302c6034455543d388e62bf2040c031144e113c017899b009e28a4239816315f900c6017899b163a034451280cb137e2cac510802b1446058c040803f13fa116c580803f13fa17a42f785fb0b2600c45054081805e266c58e80d1144a032c4df89f1144628a423d804f02c6020458f8a0a810300bc4cd8b2b1442288c027896300ca29f44fe8031152e16c2018c45b005e266c0158149028e08cc0e783d313aa03fc018808113b52cae22f835d0bfd2c96017899b01fe098a58eca291446058c58e8b2114152c7658e8a211452288c23d802f133627c40b1896300ca2c944fe802915552c960238a7c8bff01042ff4b1d9452288c23d802f1336058c0158aaa94fb069459f447d88fa29f24fbc11f159927c651489cb13e22a544fb8a2293e327c450b8b1d005e266c062804b02c6166c0364b1d805e266c0118029004e27f44ea8461835e1184551c24d02b127c6017810f1335116611b845893cf116c1a0445988b20522066c47b004a0334555436f86de12922fac229050d) (ReplayFast.packedGroup 6 0x208a290c5210e320ebc043899b026a2e3c19184d516e60edc5c28a2f14da154417d82d914a62b025cdc0e904a92b060e384d5076e2b044b18b9b088d28be17d8a2e9747026c0104a2f8646154452984d5145e29b624b8a6c945f08b416983b7170a258c0f18a2f02a6111a560c4ff15812e861a28a2c94db0c8c0378b7e933713545b983b7170a2e3c120c31d0452154417c8a5305b2266c0e382410937126c0a983488b3b037c07280208a43148438c415589ae2dcc190855105f2070c51f8a6d14b6294c2ce822d091e055424f814b14922d1c0de84c112c601c45238123155d2e7e20a8b7a973b0d140244b9b893613da560c2fb15812e6617c82d3048607825cbc0e902692e5605a80208c0305f43008065165d01be0a581b7037a01bc300418f831e18045c9c06702592c0e16982c916052dde16982c904ad055e12b82590086055a5b5c6a30d4e111a59fc2970fd91e86203840b0f4129be1908a6e894b0dcc2524b0584560082043c3af0e3213e40438a898a42149e3f98213102d0bb6176840b167e2d7a290c3b709ae02f41d244b9843a1f2a043c719075e13e45b58087171d027620e8126810f021c26b84b9013a04d21b4c50304b909062938b76813b0c842a882fb083a294c1b48a4702d20904093838701320274582424185f6294c12080e501be0b64277c1c9004105a60b480b9040d0da62a882bb1512291c2904087826a135c27783210aa20bec2f582b1093e03a420c81271512021c038836889df135c27780a896d71c641d784f916d62e3a5c8c3fd073d2dae1db8b6b0bd52e1e1028b870411148617d82290a410da60208368810f029c55f80870259148619085510a4e1484581ca5316060b62106c22505a609bc0ae820c971f086410f87e2971303bc0ae8272970f01940bd45eb8442087c3d944f989f217ac5c3499b89aa0c744cd857c8bd72e3c27584d5076e1b9437483230afa17ac4cd82bb029604d41d280b5017604a455d8b888bd71354191857d0aa217ac5364b8f89aa0edc53484fb102e127c5c6c2170f952e1e27c86e50dd20edc26a84f70936127c24b855106462e1a5c5c14b037113e627c84d5076e2e142a88323169215f427583a505f2294c05a80bb017a04a45bf82b102962aec09a8b89837201c40108a458456037c22c45eb85f2294c25d84b3148a296c05c85eb169a04d40918a4694db0c84536446f845a0b621a4c3490a2611ba5b4c431085a14ca27cc4d509f22da424d849f092e13c45c282f90aa20c8c5298b8796f215f40e384470a420aea5c2c33b073d2de617c8b7897071f5459b877289f30edc27c4b81948e2ab25bfc22104321ee25bec05d165d29160e182f9148a07825bdc345071d2de60f18b75847e0b625b9c3230af92db60748126968b047c12e43af8e32210c41a8b4516da129c17184c1107e101c2ae862f0b320ebc19084d714b62dcc5ba4b778a42111a5a2c83510861c645a283ae96d30edc27b4b4596da135c19082e30386296c5b98b750bc216a43138b77107e0eec5b4834500921e440468b4496ef070c36286c9080e2cdc2ad87910a060bfc20c8a510136077408f83c707b52dce154829916e52dd6193830704422dce41781670f792dc61838a4c96df16641934b6d843e1f9a5b5c4d7093e13da1d7c21910190e461d7839096d30bfc05081e68e331c644224b6585320c9a5aec31b05b11c66447887305c61c7438c8b5d16ca17841108219043e1f6c4168809096612ec5a6830516cf0aac1934b65894e21cc17186270aba101c44384c1043e20225aecb5d10e52d8e17c814b168e09725b0c1c9005d2d7e2058a0a96bb088410c821f0fb620b4404814b038628c21a3c34708dd133626684d1088d2d6e1db84fa96b30be40a98af98386078a267c4cf09a6111a100c1950401112e23c844a951b11dc24a4a278836289a092c2e702490f3e17c83ce84ef00f457c4199833209da0cec03303390f060298a8c866f0cdc1e04add85d62b725abc2ef16890e4e207839293cf00cc4f34a37831a28da596c46716592cce0238b32937f107c4df4add88122b725aac409064e292c56e4b5381ce049a1abc2ef081616a4313811906ae181a563c167158d0e8e1b683b107452cde2048b3696a30c7c05e812c969b2d342238553045a28fa5a7c22b03b92d360b584d314b52a6e07d8a9a9697103c1d88426805f0c640174b4989aa02a25a3c2d3058e052c0f141dd840a082404181dc817f0be405f8256968b102c08d439386da0ec41c94b438f2e024442f4b4182362cfe2d7862f0ab92ce61dc84268987130c2b44b378122046a59ac2551663037c5564b2f864604b2596c03f03be056a1a1c463160d09d623b802b068509ce13a82bf04e52a7620a836d15050f4e02d83d2948300cc5204139953a04e21adc44f06b518a602d8628965713040524aa9802a2aa2314c4830c512c9e23c8494964b0e244e74b1d807e2c7258fc52905192c7623381df02ad16d602e83a08b6716cc0a3444b8896064424a439788160bbc2ae434183e60e5c23e402d8066116c01685b506812c4e2708330961b1d6c39280950e752bee26c820495e3062c57d4a99809e2a645784277809e09da584c05b06b52c1e2518aa4886f10dc262442b8b2610aa580c73b0efa02443fa4afd807600dc1ec45c1809e112c0cf84770b81))) (q (q (ReplayFast.packedGroup 6 0x26220cec00505f21dcc5e38269118a032c0688b570b5e18bc3e7877308160bbc0e7855d094e2acc1a283bb143e067400142698f722f1c17c800508b21dcc17781130f8a0c342a5824d131e23140658b570b4e265416c81bf03ae05944d982691355265647980ff11d523163dc80bb132d11663b9840b05de0be4169823f118906ae05f816d065e0abc15a812f08b206ac4ca806b042e266c4c6c991030226324cdc78f08160bbc17c8b19162209740f28503094e130419f8a57133526560d5845905f20b4c4c4c1e1011a078c25382170f1e0f3e177840b168106ae22c87b903560f3a082c1050202260a1e7c3ab0fad06ae3b982f9025226244ca81ab05b207141e780eb04ba140c4cb80cb13bb28bc5ab499792f607c44c846898c5e0cfa1e7c6890d160f3a4cac77308160bbc17c8aef13ea2c64004803b03ca097407e84a70a060cfc1e1862d14d6165c5c1498988160bbc16988c583c626240f0445985f204ec0a8823f049a01cc4c788c5042e1ae403588a908b12316039868b08b21a2c1ff81ab01ae008404188a90196231222cc2d908b22ab24c7c13b0252263c35c87b900d622a416c81c514ba20920ecc1d905b1263e10b813b0d1606ac16c81c5079f29743eb41ab9152031446b416f965607820b6c52105f205bc37486e5079e0d240a5898f045205b412a813501ca06aa4c7c52102de0f3c1a4814b131e265a1e7c16f079e052c0da898f9796148437286e9026a2f1c0d5c14b05f206aa1e7c52102de0d265c6881683df288c09641ab940a29241698b3482df02fc17c8995131e052c0f7813d025e19e44ee822902de0f3c5ca81ab037a280450741ab85f2263c097813d0cf2052c11483cf02de05b40d58bcb00ea0d240a28aad01e204b21a4c2f904522e54097867902520a1c27f844708c60d224eec14b13ba265e0de8489132e29ca4eec13d00c227745e58075155e0edc1d24aaf979619e40a582f9155e095433c8abd81c6288a557c2d304562af45244a8989e213941d24a0185f22f4a4cbc065172526560f78a1504522c140f782f9142a08a4033812901e205e421d848d132a2a2416c80eb1559265620083a6931f052c17c82ef131e0f3c12a850301b2181c52b8a3c931f102c17782d3168e29244c4c4a7174907be0f7814b036a2f2c0db82f9066226241e78b9508ba175c00a80130a1a1264223498989d62d1a2ebc49f00e907be0f782290506175c07d88248baf07bc114828301f6085c3eb41ef817e2f5c0f7457d890e15f20f7c12f05f20cc40f787b9102201ac14d898f113206340c08995131213c40a88587132620b406780c90a3a25c44bb8997155e2a7429841ef825e0be419882170f8a1dcc2c3830d0fb60a7428e81ef131e034450083b70f9d07be17781130a9607bc0f9856f0c6a0d5c11285d697af2f5c5e3c05f178d2f5e17c8b19162201cc0a8825517ab0b4c0f04bcb82960be401b803517952f4e0a9845d04ad2f4616c840101152f3e26383a48487090c16c4ba38b9a169a582c287091e05e450cc065025928560ba82a31725281604d8a04817f2e6c2908871017e0ad450a40bf817e2e6c50ac7d9042e20aa502c2f9023e025c58282548e27292404b8ba2817f052c29088710e2e1c4c17c8315017e08a41e78b95140a06d40de816f08ba283e2868446817f02fc14e885a93d3003c05240bf8a4221c418a80bf029627a4502c7130e2e08a42f8814b05f2095401b8075093e06dc0b7814501c62ab20a2c1e305b2154c4b140bf90e20c5417c814b0e2e1c4c5e780bf0386078c5ac84b3169902fe447885b062a0be4198814b039e08cc415851d017e05144f4c1bd093e21f20a2c14509ca06ac50c81f3140905164f4817f142a114450781450b6e183c54640bf829602fc0de8bd1036d02fe0a5849909d614bc27f80be97a3018455d49dd80c227725e7c871062a0be45e6c587066100e601980388be303dc2f84521864a14825e4c2f9013a028412681e096b312ec5ac45218a422e6e0e18a71863e29c25b3c0fb050d1486290821910551486290830b05c62e6c317859916cd2e6e290830b16fe0b8c09a8b9b05560c9c2ef86310432204401883ef01d22f225e5ca4905a609525cdc2b105f2052c1148b9a8a4308cc290821910352f262ae855b094e140c5b14b6d88322db25e3c05d02592f1618e852917792f0e0338a209387270c1f34b65860e2d921b4c0d906d1063e191818e97830b8c2ad4bbf8a5215f25dec4d50af92ece0b584991766081a5ddc3f30ae1282e59b8a0b0ffd29c626c8a70977312fc5a34bb783ee15ba5dac14b03c92ece56981ba97232e441f34b87948e0f8a22bc457170e123c1024601829a09520f4c08d03d1063e300818f16e52ec616781e88af713542bd4569897a15a25d7c2e1166d2eb61f785708c732dbc31c4b4f859a0b4c5a74bab89ae27ae1d989ea9753136405e8a16974f05045824ba5811a2d02537c4dd14dd2e562aa81c705b12b861db836a813b028404e4ac1845a0952544c2f905b209540a88aac94db1f8c5af878e944702ec5ca42c1881615720fbc2c103ee09ba38cc22b147d0ebe20582ef145e0462120c0b915c101be2908719075e021c0378a8882ab0394511406f80de1ba426a824116e501be0aa8817171a0c8c24f806e8ba7174c3174a2f94ae181a4cdc78f166e) (ReplayFast.packedGroup 6 0x55c28e829d086210b429789b6841b07dc26c803703ee201c3c182ef14f207f41a3820d0b4e189450584590ab9083617883130662161c40487ed0a3a0c3c35186a70b9a200414e8a71017a2d4410681c916ee09640218a5c83fb0bc40fb83130662161c1a38503093a261427984e909c22b0c00881d303aa26bc46189bb048a032416c81fd134513ce0fb803706de07dc1a380bd05e207dc18983310a06161c24e821d0f72261453e8209040e072c0b584f30862118c0a7852f0022074c4d744f389e61c5c42d8447053a13fc4db44f38a0613cc33c8a0e893b07dc01b898106df2ea44624347806e001c17881f706260cc41b7849d159a028c2468a7d00360724515846f09ca1384267814f068e2a4a237c55308dd127601e803f04b50dbe17881f7006e140c3d9849d130e0dba24ec2d30392028c01e860086df001c178831306621a840de81b509d6126424e84e5027a08241b78acd001a00f456084468d430c4c178813b048a11ac0a68acd0146082400d86a1099d261e1898035159a028c26c8a2a930b2614279885b0a3a223a4c2c7950a3a1ea24c0c80713ba1e0a3d9c2f103ee0c4c01b848d000a00f401a803f04aa0b4c0bd812913021ecc3dcc7b90fb1260610e82ad105a2604080898482f705ec104448d959a028c00781c9145605ee101848d02f5258e20a8a82918b205c3c180910ffd20b603587b2902f023c56241f7806e07dc0978526883b0bec20e80e5006a049a20ec4f900e9055620e82fb02a91f8e24f8b5a83ef07dc01b8135056a05f23dcc4f30ee51c4e17d80e50c011c0659f87f28d6f1c0438280208a031a2428082548d4b04bc2c746a18aa60b62344c25508d6096230bc4d513d517c618d828483ef00dc0fb85268b2b0c6c2f8459184522d72293cb8f0a4d07de09781f6897b0c54198441b883612f20fbc1f7026912f625e856a8ab3153c54e41f783ee13262c580ac83ef07dc01b878304261e3a04ec0fb013912b6192813488b3129c03fc3b300fd07de09a8559006e07dc137c213100d07de2ac821305e211640fb82290622095c12c8043006e1a8c3538801157a14820fbc0370ab20bc422c87ed062a07dc252880883ef0a7401b840b05de07dc51e8a0b01b2096416a859483f30c3431885cd176e05920fbc51d061a1a8c35086a50d4e102c177854b0226169c2d786310b9a18bc2b786070aba132c26481f70a0e14142c881650c2e0894256825704b20ddc048804301c6001c1378a2303f2267a137c30d0d461a9c2e6827304de03bc11281ef01c609622caca9d100115f602e80728ab30bc401b882b0fc629b42d385af0c6218bc18a85590b0e0bb42af882d094e208c20a857d10221164114825901c6095c02188230d721adc01b817d0be2288c010837107660e822bec30f0a3a15bc263836d0766285c58d838f00822b322acc31505e20cc22a4ca3b0c0d1166288845889fb08a45b3445988b200dc27e82130f0513f622c821309f9148607d812c89fb00dc4038a7905de00dc35186a70a06181c316859714160db41d985130a1a13341cf44f3945e2d7a252c31717991166281803708b111762d7868888b320ac3c78a2f14d90b3618b82cc8693118c22e84f2859f0ffc1fd83d8859b161c2bd417d82fa084c10b87b282fb1ee410e87e2806f0be401b817d083e0b3425f856a859b144401b4279890a15f20bec17d026908fe11f8bb484d3292c193423f807a2aca0edcb11006a27a20ecc0f701e22e02054c54f0aee02a42458b8683572dfc1a4418f85f208fc0ec40bf862602fa0bec0370b1602b401b40bf8b160cc201bc037063e02fa091c097011504161778b36817f00dc1918037059e0b3405f852102fa21cc091815d031e09e442481ab0296069c2c7851d05f2078c25381e1051e04d45e4811f10d6097420385030ab218942e6810504e506ae56a85e7054605d40338a2110d906761778a3c820b094408241238a4205f44398037060a0b3c16680bf05f20c6c424818f051e0d240a58a49026a078c2c7811f1792129c28e825d10d6140c20385590c5616542a4849310c6048c0dc418f82fa148401b82cf059a0be41a4814b14922ba412a417d862a00da0b6c963094a111a01bcb9b006d05160338b50813b08a414140378a4205b401b809d0dd2051415881a7035221240c788730b1e147409a817d143204f417c8a73157606ac246896d133a13d416c80cb03b627020bec17d02522734062899c828b0d2404ec2b5055e285201bc521033a205c10b8521033a1f2c01b814b178e027201bc521033a1f2c22c816d102e02fc01b857b10e500de3e5814b006e02760dc849f10c500de3e582b11092147437486e5026a06ac186814b05f206cc0a28037013a09744358503080e09a4091c1230ade131c5ad41238c6a189c2ac84a703ca13f4436812306be28b201bc0371661051616c8145123225b424581f312d111660a5819d05f2163c22c813509f206e424c849d09ca13ac5b98b4703ca2e5408f8aa909fe097227cc05f16f91166290819d02da163c27c814b0dca1ba417c813503562e5422c81b90932127427284eb088e2dcc0f284ff023e2d8a22cc2f904d301d401a8b6c83570b4c1158712833b05b405f81ab065e0abc15a812f033a09a40358005178e263417c824d131e01ac4c18101130d09a617c82d3047e)) (q (ReplayFast.packedGroup 6 0x1a24110821710251a263aa82150e8518de39887b704321f1a31ac13d036918b61478326848f091c5ba44db84262052103c4db040d171e313855e89b7171c26d873704361cb22e3c21f043208843d54207840e1d0439c820f0e5d081e10387dd043a1ed226dc211042a1caa103c213042e1eb20b9c17309b6081a160c2ef0b52189c5ab82c1011a171a090c509024118962d385c505ce0374092823b080a140c2b3446b88d6145227ac39b06c9083627a820c8c03106417f809b16a5057618f815c8bd703ec5a841f98c6215345dd81f889eb0ba41f9c63109ea0fcc01845d3852608ea299c2a10a65130e18084c281530c8c2a88a530152299225ac29304e102a625a80a88b8f129c0f245ad94c604922c3c2270b59148601e80ec802f0c2c2904009802e0024052457585e612fc2c5841714c900be0e180bd005d15ce16e84f289eb089c27a4533949a293a280c29f04d2049227fc13b027a06da27ac54d0a3a07e2279c30b09df0a8419344d9860e0c2c42e414586720cec0a28a2689af13fc29744d396a22e2406b44b9863a2efa24ec31105660cc224cc57f16910b0e2e482c2891b0a4c06e811708bb16ac2e4823b0a06107620b856684db13644fe416782ce035a0aec5cd02ca06fc5a880bd01de080c0ae826c883716bc31785dc87bb102c1d3c157149d0e1e20581248653178413cc307064d098e11386350c6e171c2e8823b020209c212cc42d0a29083631285dc81a7070c18f80d283ef011c59e41c9811a01220b4c1bf02c9055e31685970249048620580d481cb102c177845d16ad021e01f803d04a9014642b851d111500de04381570652014417e854f03ee0c7c529841f006e096420d856b096e12bc2708169041a072409380e501be048422182788393047c0e4420d863e0b4c1158209041a003413141c985b209740e4814d014d0dbe318861a810f021c01b80f084f3291c13c4329810e04d213cc31f14e2035c0b58b0284c7291c12042598a2201420e5c5311439055e0568050828b006c00680a281330bf428884170ad5021e264805080df072404c8a7480cf140c1314051806e014403382af056203c2033c067026a01bc2c781f709ae0c7c17d8037175602f4515841916da03a405383a700820ff41ec406f80ce01bc0fb8037018a03440a2821f010e1fda0a2c0d1018a218c043c0bd076e2722037c067006e01bc0338051028a163c2b6828f0466021c0fb84d716e6145c01b8bab16a2035c077815d02ae087c3fb41578fe6212443582730ba6157a06bc0bd01ad05160288067057604d40fb803705f602f45d48a7109b2081c16981cb034e06a40d0897b09ea0304262897508c62d12078c5eb09721fca033c12f00cd035e26c820680cf014419582b506520cbc03340b9868a29aa033c1f7006e02e40ab80668173134c403406783ee00dc05c86a30d4e019a05cc21d0ee62ea43ea84ab05d9019e0fb803714d2019c28187ed101220b428e80f10392035c26c80b881af002400280eb04ba2a141ee40b9891a02e40398021133a038c1e380d701e614c205cc0b9040e01844ba80c112f503c623782d9115225b45918a550409019e24e821d0f710146028836f01e2019a090c021048207245e840f1845207dc01b8121043e17ac35386a301e1048611487f30dd21b9410e87cb01e32b1c3898595025203c45b0802080cf019c1698a7103ed01be403821f10e1019e277836f00a20bec0fb81450aa2135c52982d9039201bc12c80e501be0484523824100422cbc033820680df07dc26b8b7305f6154416c81c914a608cc2b6806f03fa00dc27f838704f210cc21686890a66039406f8a5d048204b213cc4ff0aa20bec20c8245083a291c2798279091e06ea1c3c4d716e613fc20c8513048a10745b5816b093206ea0a2c1f709b20dbc277805105f607dc01b8387028a110c219843b0a021a9a1c3c36f0b1e13bc02881f7006e0e1c3538572870f087c17d884910e60a7428e892b143a087429884ff0a5e1f2c20c8b6d078612645d98403070e13d22b9c3730b1e0bec38087ed101224ac28e824505b228740b48713039214c40108a5d1489148631c8572828b0bec12b813b04b2037c07281f7048228ac103814500411406279821f0dd113ce0fe8447043e1b92277c31f03ed134e10e87d888b307244e54373827e04f4102436f825e01421a3c3731505091617d8b6d01d21402106c2fb08de08140b5844683fb155457a4171878610541a283d681ef03dc078802082af0b4c069c0bd16a205ec033820280a304d40698051043a0bc40fb83130662161c114820d04b2095c021813b02e2134c0fe859502ce2b1c142812901f600bc29682d70886055a0fec68b01c6090429087d682e308a40fe868b01c609041038a2b02e20082106c5030f72059c56381fd050a03ec2ba405183ee0c4c178803704521a8c35381f700a2140c12c82570086038c1208521100101463c18a79100e260402888c483fb2b1c09489fc82af0c4c1788a5304b20b6407184ee80a30bbc20a86070c5a165c40087f702320f0c1a2805081a707dc0ab84d901a5055e0fb803706dd034e106821d03fa0bc40fb83130662161c1a38037017a0c4c1788a7d0412081c51582d316ee0964021815702d205ac06984430e3a1b44297829d0a3a26da069c02101a604b20abc7db0f8a) (q (ReplayFast.packedGroup 6 0xa0415e80d100da00941438b1d03590a1e59088be850309ac015891112262c7406688b080ab124c135814d0c0600ac2458055033e0a044888917163a034413e8a9885030534301848b04d60a0402780d113161f1a140c493029a11b4015802704fa2c7400888e50a7e010c491427d829a11b401580250a62010c13e4055829a180c245802b03ee229c29f8899049e0152135c4a704d509f645d88c30a7e22ca135c14d0752180c126814d075211b419c85530276133427b426780860f6a0c8c19108f203441c6426583e6097a130c5430a8e249a12fc18b0196013412f424d890a1cda0d7caa50e6d06b6590895e834b154c2a8848f04fa14ba0d0c9210a2e0b4416a83ff11e20fb414382670f85010e0218aa2829b05341ff83fb07ad05360158081059d018e0f987b680ab14e4452402b80c600ac02a81a1021e2472041c9210a86249a02ac02b00aa2272015c0630342069402a802b113e151c44c402b80c6069401581a1021e2482015c54700c600ac301848f03421f62015c477009e018c0d0817f0106043c48d8927035a05340a589f90056183c30985ed0b3e2a440368377019603144598abf119506b62a9854f08d504e62a98551091e0a0429b408380c6068404185451235020e0bf8477009e2ac2031c17f00c6020c09c89090fe627e430785ed0106018c02a8897027217fc48441398106242c02380550106225c0d68063035e05fc027813906d624340688a868273020c0318055112e04e401388dd07aa150c48a41398106015444b81390196031445888c907162b5c2f24139810606b40318055112e180c0d785530a9e170448883890a8610b448a8b8b08d5020e02a81ad0106018c12685431149020e03180830272013457f413980c606b42a9854f04c2150c4a14083835a154c2a7826100c6020c1328139010618342fd892c8273018c04182650c1e17b409c8af684cb04e40bf8b26849b154c2a78260810701340318479035a05fc23e808304ca2534068826b049e09344b288e7089a009c1c6c4950b721f1a135c04d08fa250415e8623117e2cb4135895e857b17ec2cd42658106018c301817f009a06b42a9854f091609944c58623057a0e6c2258539071a0eb4596846b11810eb62a9854f08d625821c6c46d0aaa153c127814b12c223041c684c48737018c0d6804d0c2a099215ec04d0c46254446180d100da009c474824d165a0044135caa108950996301848b0aa6153c4a2853912860986127846a810705fc026847d00c628dc041860d04c209941cd88ce84cb018c0268615010509862fd8940810705fc026847d0c0611b403181ad035e01542aa85530a9e112c041848b12be0e242628543171611ac4b24083889628dc130808309c60042130c4910c05020e29c860309220e6c46a83d50216231a031c1ad035e015444f890f009a05fc2a9855104ca252406882bd075a255c49e89f315e209840158025004e295449888bb11c6256c041826b00c623c21d6c47d0b7617f41d642bd835a06bc0bf890f04ca10041d04265927a2c843198957073623420d8c5530aa22a7c29741ad835a043c0d841ad835a06c402a889f113a0af444b848300b605fc24388a715b6099215ec89d112e18a4453848300b605fc2a98551057a14ba314c89d112e05fc23f45ff889e2bda2f2c10b11b914c60128027115907c60868892837714fc4a241b180aa06ec48e890702fe06c459089248363139449541ad80aa124c0dd4103820623c20d1c55107fe0f9c29840578bfe079a02ac1b100aa24f402a81b103e2068c2fd890e80ab07c454a85e5035a05fc02a862900ae27b4477405788f2015c4f6891c8c53068c02a81f1152a23b43f98655121501560d187f303e201543148a950bca28dc1ac8129119d18a602a81a303e22a541ac890a80ab068c0f885e5025218a44858055119118a651b805b119d07c630681ad034606c40bf81f11242243c49e847f0362068c0bf81ad0c1a07c4487893d0c5206c44ad893d0346243c0bf85530aa207cc4ab89f304c22952301c5550aa604ec19c846d088d07c60f887dd0fe6180c48e87d512351fce23b84791215180e30189f91266138449d47dd8aaa154c09d833908da111c24587db8a8e1f6629e892883e307c42a3891c83e307c42a389248fab113c54641f19642151c4834139889e113449b407780c2069c03b405380a606340f8847902711f2e1b68a808307060c53f40b180be02c211ac235046e275a311c0250316188a3e3c04d031601b23dcc06101611ed62d4819c8c7318e430d43fd881a0f5a1fcc3fd07f20f5a3d9c40d146908b611684cf169d15a617b858b0ad11eb60e9800289df0b7427747ab85ce046213ac04f04e91e260c68aa688b302dc22c41dd86e60772240c05b0901046e170826902351dd652b855e86af0d5c5ab82d314651dce06280c1019225ca0e3c0d1019e25ba0b6c447038e05b23a0c3fd07f20f6a39cc37507411cae09d872a8e6f10041cf473185f62db2115c3c704551cbe1758b548e5b12fc04c472b827e078a380c7010ef608643ba4701843e084c3c446a192e2033c4c946858cfa087c3424635827618d21aac3550016111a348c6910c8608443204691843e0864348422b8456298221bc43508821312216c42d086d094e4e782528d13144c12b425387b2094c1eb46378c6e) (ReplayFast.packedGroup 6 0x22a402d89ed005217e42df85a108fa1f1c4b4818781a2139c4a94183830e041c0d28919128e060c4b48025120a11445844183928e154c2a883ff0306246430481868307060c0c3c53d12d9060e0128905030e066a09cc5a307bd041e0c189190aa615441ff81070c120f92083c107125604e40d741079256041c4794183804a241449581ad11e6060c4a341af8a8225b20d6c92b035a16f42fb89ed128d06b601289050326251c24183c10252235a0cdc48b036105e616882d50a2e0a143e0416982fe00944828195030222a43dc891882b70f0c1eb415985a60b2412a414585c22d92041c2e10105050e1898a5a8243036408c40d58b062792050c61f0326065c0c08a0280ab00943d6401b85ae006a006c0550019020618582ab0235015e0e989b0803f27ec0c689e2803700940f14015804a0b5c16581e2801b007c00a800d0036015c04086590142162c2bf86e90e3a0b7427985e10b52066c33c80d5166e1ada050c0570336028207fc301097e159206ac0810cf203fc37482e100ae06bc19d8339144e051404684c3022e15fc2d4871d0bc213ca050c67901fe1ba402b843f087610cc00684430036196410c821f0d722dac0e184c3060212fc05281e680af02040a181210dd21c5c0d7833b0672015c33c80d5080a101c38284c101410356150850905c6177406a862f057e2dba0a1c1210dd21a9c10f8658824303fc097867881ff07b408a801f001a03b40ad80ff028607b436481590da2089c09041598d9206bc21d8433002a0034159868b02b205e40d6816913a606044e841698866110c2ba8514824303fc14781ed0d920b9c0d78121035a08ea090c5c90c56172c2cb81ed0d9206bc0d68169024206740928717080a0b92090c0ff051e07b436481af0b16048438b416982b607b436482e7094e12fc38b840b067d056e07f828f02861ae40f686c905ce045408981af0866007c00686a702b607040b482b301da1b44113830d03e206b411d85c50b9605942cb83f103a204720d6c339067a140c28481ad0e2d07c646c82c3047105a635386b9041e1a2a07fc0ff0e2e15d435381430d72070407f871705ee07b436482e70226162c2b484a506621c1438e830506222b742a685870da1050e0a1871d03e2050c534871c829b26a44d3823703a60cfa0a1c14d03ea153418981ed0d920b9c089801f0886153c17b81430d16127419886d104620a3c113830f05b205a4312414385ee07b43648115035e10cc00f800d003605fc0ac85690e0a07dc35380ab0286025407689a683ef12fc57c41f580ae162c38b41f18b0605320f6c233010106be06c81af08320364219844306720cf432c803707be066c28a41af8cf203740d786c883770c0c09341af829a0ce419e8511035b105c1ef419b8a9e107c523418b949604620c4c2e316c90286050839480ab103402a83bf031501560c48055001a0cec19e801b033613b41de86490dde100c2a782cb05ae009437c81e30d36029c25580931179066e0c4818b80aa2e142728426821f10442c0842680ab0ce402a83b506c9015602a81330db9015600a800d03160ea4212810f00aa251c4ae807504ea22a20c5c33b074219240948b5104321aca0c4c41108261be402b866e829b015c38b410f86760cf4210840280f301e40ce410b8eea2b7202bc05701ff0f74040407d844e12d202ac07d084a108402a407d8672287c497807c81070c2c19340818cb200dc364407d8846291a03cca57072d015e19c833d081a015c1ec806d8a0603641d7405786720cf41fe4055867224ec5234043809e00a42d9402d86fa00b2015c451032e2a32012c02500860534301802b03ee015c48f824f129e150c29d805480af15042a3805592a2121c4a4404380ae015401580430102043c0f84055805605340fb8043049e020446f805500af00ac0a6835f00f501560858898808700ac0a6805508da010c1fd83ff07b501560a6805706ba020c0a6805706ba0d7c130805480af00ac0a682cb08da2ccc16b8b2500ad0156087889e804b053430180250752122c39b40478a8e248a013c2ef149a0e5a012c0270fb600940a6846d00560fec1ff8046804f00940a6802b08da0fec1ff8027008f01f41334027804a05340138361127a0ea4301846d067215542a98921008e06bc4874047831211fc590895b0916255a013c3a9029a00940158047080216d403c402584d60534236802b00aa0094021806d01fe05343018471005624fc49e88e1163a12142448027116e2504132890a81ff01b4015814d08da009402181f7049e0154135860308e22ccc0e783390aaa154c49f894311c22c742268027116e03440cf8191092a242c3088aa50b86250411181f501fe07b446788ef04f60a8a036c0551139009602a889d00aa053430180250912123c49e81bb1239009606880550056053459981cf0c06009449e891d121612140cd804d06822502012c05504d605343018471005624fc58e88b7123a242c012825f0a7e07cc4a2848b128101561d48555029a0ce42a9846d035e0534301805500da03441358471005606b4242848b12aa243c58e818b04fa2aaa0d6c1ad121e0a040cd890703fe17920d6c0d104d60534301802b03162c844af8957163a121c1438967004a1202036c3a9049a227a02ac05500da225c30588a280db09ac015804f033e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c00781c305e200f438c8b130161003e17882d5004a095418982d700360784043833101c6003a00dc2f105aa009412a82570aaa0b5c200855307f60c4c198801b023e008c00382090406011c030846909d20e3a00dc2f105aa009412a80eb05e20b54012825501c60c4c178833105ae028405284e10066006a052c20906e60332050c2f105aa0094344401b804a15542a9804700b613940db80a10cf9003e01282d70036078427080b0800b003c00280a4830f1024048811a807300e42bc41858a4a147c01a418385c2062c041417f81b21ed20bcc30b02db0b742994169876a109a0a4c511146900e62458a65094600e20a3c40b0236009c04684a7072504e626383a2801b00341164137801a0d52086c00d02d904260068ba6820f00342ce40f7801a03da081c00d0999040600681ee81c3003451140cd801a0902058c00d03b901de0068b4c80c700345834061801a0d0a02dc00d099d01660068a5c80ab00345144053801a12c2027c00d01c101360068aac808f00345524043801a2a3a01cc00d07c500d60068446804300340104023807a27da000c035004600042a9855107fe18243ed40358046000401280350a9e016416582d50fb6098401c83d504aa2b2201cc547004a23dc44c8907123611e4026835b02d224942708046806b008c00082d105aa00d414181a30fb500d60128493036e0fec1ff80b100c60f62016cac907b1008e08080228053064c0c08906804700044908023021a238a011c023004a00a40db806107c100a603d8023804a23f4490819305960b540de802304ae256411b87ba8047009447e889f005206f44908193127a013c01680231262116c084820111c622ec01a895b0072068201ac9df020500b601288fd1242064c16b82d1121e05e44ad81b10916016c4ab4023804a154c165854f05aa0f5423482550a290006000802300b100ae0128197031a23d2011c32f084a14d2008c5c70bc1000e0cb8181121d000600084010b6a004415c8001802200b40808059004a00d40298001000623f447f889511f603440cf804f0b82008c5434001804a154402181970ff61ebc0dc802b0c1e18342db8a9507a200040148621113900ae0cb802b15ca146c0d28944808725244aa889f127a034422a81950085014e2708736806b009401a860509c2014c00188fd112a23ec4578901033e0332029c1d1117622e444888b701a2066201ac025006a014c068805511fe25540cc893e80ab014c0688033008200940e988fd11f6067c0278a8680a7009444a81d3114100d602a894a80670094019810711fd00ce0e981d1117900b601282d705960784302801a80230404012802d11fa2524498845b0022073c019889f01a20654021893c80670b5c165802503c2073c47e845b0066060c4878181028e16c42fd893c802304040168011004a23f40ca889f02fe060448787b9059d0046080802d1262009447e845b006600442aa855307f6153c1ff8035098a0ddc4f385ef0b260524119851507ad00d61fd83ff08c900b60088059004a00b4001892f08b6065c2708137129900b6008805900a606142708025027224040cb802d006a01dc03a891300ba1e244694139804a04e40c3818d11ea2c8c29e8902830f11cc1fd83ff07ae00942a9854f08c614541288a5f11b500b60128901005a22fa0c2c0590022014c0c2818709c2228a0c3c025112a04e60cb8138830b01640088053089e00940cf818509c224042ea89ee830b01640688199033e113c2708137128104e62278137827227ba029c02511f2114409b81d1116a06144848053113600a40c840539212009447c8451006a014c58b88cc830b009447c813703a222d40c2818311350616012818511f104de01288f9026e226c0c2c0d1033224b209bc2d70596009409b81e111f211440cb84e1126a060c48483d31259060e01a8076826f009447c8197026e226c16b82d10f5e13840d38935121208140f987de826f009447c802907a213842db89350c1e11cc57240118202009416b840105960fec2a7855103c60e3c008892f11f224c4499813708aa074c0cb87f90ff61fd434c87af09520dfc45a81830372226c0d2802912720f4423a85190855060e0d38ad31212014c4664011820200441fd8401071e009416b82cb03c606140c1847508f2061c1bd87f503a6240c0d288f4830f25440d2890c830b009416b82cb03c6040447e894903a60dec3fa418387f610041c7802505ae0b2c0f18453004a05a4001837b0fea060c10e875a83070ccc24a416988a600cc0e98aea8023009447f895508b6065c0b4847508f200440d2891082d327e409cca410c1d041e0ea88ae82030164272805909e21cda02cc18312ba040402c816902fe009448283fb07fe060448c848902710406006818312ba01640bf845f094205a44758025120a15542a983ff07ca1bc4223848912320614454803b05160404479406380760a2a02dc20500c501660c1895d128e041c02d818712d211ec02c85f90b7e066c1b1891883370ffc0cd405993da0d6448c805913b223ca0c3c00d00b6060c4ae8947020e009448285550aa60ffc24281870d0e111c224845f127629042f989ed1232066e4ec81a507d9061e0128905035206cc48c88a913da00a42fc85a1030e1f1a02dc18312ba251c0838025120a1f340d481b31232) (ReplayFast.packedGroup 6 0xc05bc6850442087434b40ab86160c2435e40a78a9e03f2033c2e108120462015c6c10d8a0076015817b014e02ac00e819f027a050409d82ab00ce064405b82c5050a14a40c540b78276019c05b86950dae042c0a686cc816f0b84183827902fe015a04ec31b0139007601584350016007422280ed0156029c0cc817a8157029c015817b028204ec0a182ab033602ac12b825507aa036417083270bc216a40c98117011a29ea055c02b03360be435482cb055600ac0a1817b0e5e2a7438340a7805610d4005801d088a03b40bd802b051e029c28b813f015604dc2a8832301722c2c0d040ab851e02ac28b80b7027303ec56c4137827e04ec38f865f0816087c35582f915b2069c01381a50235029e01584350016007422280ed02f600ac09c80a7026e0f0c1f481a7034602e20d3c307061603ec36b40a7851e0b8419380570bc2140c2d480a6827304dc015817b0272050e18583070e3e050c36940a38a06028a09cc28f07860fa417083270bbe18c432d81870e0e053438f8129027215ba0d2c4a703d102ae05581a38492068612587b2826f10f422281370a5e09fc1d5802a833f00ac0cdc4350016007422280ed8a2a03b43d9413780560c94294814d0b0a0adc0cd8441087a10d4222840d02b604dc213419b9696110421e8435088a094420683c3084e0f6409bc3bf026d066617c8190805705bc01541938e0e2ebc32d417f8a0617840bf825a8323050409d818d84ae01b412a418b83161aaa033c30b05c2102c03340ab86160b840a0813b0816015c1b4818280cf015c0338182805705ec0158445087a14b409e818d051e02ac144418d8e1a1c4418582e1028204ec20580570306140c28480d90d86097417c869f043e19420c5c21f0cbd00ae0bd82e1028204ec015871f0dae062c183814500ae178428185090b521b2c0ce80d904ba0be43558b5f0cbd00ae170814102760c2c01580830bc216a4313870d004e015c0ce8b57149e129c28180d9011a1b0c12e839305f21bf404a869e80570a3c14c82a900561a0a0c5c2990dad05ee33883c302f603ec1f3417b82f610f4222852f03d505ee33a816f8b0a2d220abc29102a70b8c5b8855a829b16145a540578a920c9a01ec0570079050e18d813d028203ec58f41218b1202b2053c19d014703643d9406387de048201ec0190006191a00cc02b007a018c053801901460a3c12480d9017204c410f86950cca1aac18382e10a3a0c9c0c185df07de0dba051c003172d006603181410276006417e851104b900660538019043e1aa200cc0a7007a006410f86948033018c00c8131006d0066053830700560a3c0018135043e002c00c80a30cca009c0c384a707261a72072c589167102e62a8832314a5029e0158063007a000c00580190d2e1b9437086d90786050c3d980b90a06144405386df0dd61cc404984ab01ca19aa0a1c3c3087a04fc2228141049207ac1f3852f02562ad2031c03d0056000c15b403d807a000c34b81430632018a0a1c0030d2e00cc031c2130d61015e09f8a710d2100f63488319006704f409f8afa805718d40a184fe8053107c0dd4003862a000a007c3bb16f5000e01e8003000204bc2a78401001600640518033072210da001c003086a111401e854f0a2a018c4b5858d0d45000e001803d0596153c0a0813b001e0ad4198825704aa13ac28180d901d2053401986a9075e1992007c003007a100416583fb0a9e04f40a0813b003200ac198825704aa13ac27883d501d2054c007838f005200cc457869d11fe0e0447c402b800600f41578057005502de28e86d280af00f402b85510d56087432f4057888a154421e852f027a04ec02b89190302241202bc13d027e04ec27284eb040a015c48088f5120607cc28e86ae80af04f40c08917122214740e9869480570abc0154003807a0b2c2a78003016e054c157805682a71a340a0813b04ae095428180d901d20ebc33140b7856a13fa02bc5510d1e10f4222852f0d06147401587db12b500ae34184450aa210f4297868f0a3a0cbc4b64003827a04ec015800311f900f605b803d027e050419582d8807b294c01e82f10d5210d4222851500c60bc434982f50cca04ec19683af143627fc06c8234807b294c19682f5007a053409d81d500ad05360058019014500f6529803d05ea0bc431d865b0c8a01862058157072d00f652982f505e20b6c005801d02760064051815301da01840b7803d0cc61a04346867d16ae102c06e85af0c5e0cac0a6416f82a604f409d832b0369018600e800b01da04f409d821d00c201ac4be818112fd054e005801300e6050c19584fe8287002c00985d68213175c27f40fd862a02de17b8a5281630bcc005813f027600640b7872a815704f4009801d028217c407e40a185820ca2032c2e70a01018e34985090d51018634980dd0cc900f633e808f0cc5008e3b981c712f2032c4d0401b8ee214743a9400f807a02ac1c783d51666095a006c00f0626070c1788a53147e008c006831305e2006c01181df04b6070c2378463017a08240318202801b28c40a9803f0019008e00785db062628fc0e182f1149207840a88023021202dc0bd4047806e1d7a011c2f103860784189800f0166119c2378a5300b62ae403281428037070c00782f10626006c5cc82d880370c4c0e1801b14620bc400782428037)) (q (ReplayFast.packedGroup 6 0xc2c155872f16961d92001c76901461dac3b480250eae000c3b6858500ee1d72001c00302b61cf45cd874506160bbc20581130a96193c0b8876501060aac04085e100ae009c0c180170a0e1414254837901b6132c2ec833707e905c63b4814786160aac0a3415b82161d945d48b3a815727c459d40a382621c9a012c1330ed10036157800c8007009432b80030146009420587150a9e1024381840506da2a0c3854003804a000c38d80a30e160f0c01b86c707ca0eac28b80ef01f61b3c187807c80070094055871500062b8c05140ab804a056c28480aa82b7028c51780250146102c09280aa8147009438580250dea028c38d8677083215441e1840302b60eaa051c0250cee0cd40b880a3015a1b1c152870b025e0eac50880fb056d028e012870b004a1c5433b8173025e1b9c18582e30556028c19386c70bbe178428486310c4e2eb45e04171804a19dc0b887150e161bd409780a90dce1b1c18585730bbe18c40b9856f098e0edc0428129074905ce01285170a3a2b6407d86ce82e315b401286770aae1a920b4c0550259056e1ba813f883203e402a8043027d053628481528293106451a404f8a5600f2007ca9d06da0ecc2a98001001e013c1a28a248287107c51a40a981d202a2031c57f0416018c4df4141864614a427e413d89aa2dca06fc3cb01e6037c53b410f8f960f1c05340ab8d8e028e01280370cad00c60af8272804b028c01880250db5028e2c683b915bd00ee31385a9033a028c3034031804a00ec376814d0df60aac3798b4b0b121bdc0558030808f02f402340b18002100a055c40b016100ee0b783b9027a00ea033c40900c900ee01281310dee009437d866d080e0aac058803a80c7118c25781010aed00ee18582ab0ce6061c3294031826219b2012c3b5006200ec01281310cf500ee01d82e10062018c32e854f0822043c21386610106194c2f083c30b52100c055864d06ea019c1d580d900aa04fe1a58a2c80c7018c09ec4110b12109a08cc30b0556061a055c345174205c406c85610392045a031cadf007600c40558709081e00ec170858502321c8436a80830a3a177c2f0870f0c6216a45d080630c35046638780fb010902ae04884090b0a02043904031807602ac018840d084e087c10c85850d7e2e6c356408587ce2e444e183c90796139427a80cd069a029a018c03b061600c409882ab0ce6061c013840b01021bfc253808d173900c601d830b05c604641f7840b05560c9c2ef86310062186c28b8ad90262021208cc03b06160b8c08c82ab064e177c2f086310c4e156c28185dd00ea0d2c3d9803b061604c433380e3014e2a6c334851d179e15ba08cc2ab01630c2c17181830146015a055c03b05c602ac330830b026218f4205840d0556194c0c180570786290a055c40d015500ee099803a810b03ec334403b8dc60ed404283ab02520e84544837506ca0dac01d8054810b02c4213402588220092041c2ab010500962c48168803b075c00e402186361cc40978021004a021408c8206827700dc3ac41198136041a012c02516a100fe01b876e804b0c6c0948731004a038411480e905f600fc12e85130a1a02140fe817300690216398802501c2026c010812f040d0096012827b02520084398812f0636025c0428203040d0096010873104520bec1228087012e0382010c73101d208a417d82b10e2609540128591010a0084070822a820f08ac05b402184520ac43898595004101f60928ba300f9040e16e80dd04d2045a001c4170005011e1d88ad08027011c41c40038006004a080c003030900ce001803281ef000c08340e1800603da066c003020502de0018100814f000c070405b8006033201cc00300710166001805a80ab000c02c405380060152027c00300a5010e001804e807b000c0214035800600d2010c0030041002e0ca899080070504001800b043608743234003800604f401e4003800604f405b40038276000c179813f03c6129c053868d023202341e7812f0cc50506001813d839e002a05bc0b70c7d046609f813b15da000a086c35307f1042611789d481ab0f143e540b187ee186409483e681571614213400f882a003a054c417029101de206816880eb10340ad4061852a098a01ccb5900ed00ce081810c805700940c7401d804a091a00cc3010151004e17b83170b0600e406a400b8232002c09780b0801700cc08c813f0276002c39581e514620c0417f808d0056006437580130cd50066015808d00320864184817b0cb6102c150811a803305ec35d80138816106c5ab400b8066046400c801d060a04ec253813d0016004c25f84c100c21aec35a864305c6101c2ae82210c5e19fc2cc8327051e04240da4061827a002c009813b0432085432d864b0c7e0b8c203855d00c218bc2cc8327051e01d40da401d894e12fc260801d0d6a0864325401d827e050405582d905fe007209bc091079d02ae2a880010156018435d864305c6101c110855d0cfe18bc24f85990c5a13fa030c219042a196c31f82e3080e127c2ae84ff0c5e0a3c5b74019894e018404680190dd60f3c33581310dc9006600c864680c3129c08c813f0276078418082ff05f21bac33580610d81007600e813480670c7c0194119800600f405b864081fb06040cb8a088033006418084bf0e5503b628e81f881730b9c59b40198032) (q (ReplayFast.packedGroup 6 0x2340048005009a129c1e7876f0a9e02942b18277150501360a581e3168e021c026406d80da02843b7400d85e20c54157800d153603ec11485f5013a02ec5ca85230a562c54060803480b71d9c39f8021025e1ca456e85af0c5e157c264876e8043008401b81350eb2016c3b385eb0ea60a5c26c8b5101f203b407b80970e7e02a416f8011064d03de01b876705f6049c0148405007e0b8c19385e10c4e15742af84a714a21cfa076c11f08b203da074c00f0ecd008609a80e901da008409a40ed935a04ec01b87590e8e1dc43a98153044a03b43b78157177205aa076c18905c603b20a9c13b0e8e1d4c007876703220aec3ac82110e7e052c396825d0ede140c2038152815302a43b7419184aa055c0a5816a831f1d64184813b064d05ae0d587590e8e085439a40e1826a018e3ac8037106a018c09e8bc509aa21c409d88490a1227ac43584070bd20364070412582260a4c113816b024904161558104831b0b145d84161861618e204dc78101361de4075c0fb0755026e1d5878302661dec04d818d0f0e03bc2b9851d02c1026e04d878301d616243c240eb831e1dec3c182ab013606343c3830b0eee0b8c19385e10c4e1e04007877f080e2f0428187b301d602143be409b8e46063c04d8ba90e01026e3c183b9031e001c04d8700831f04cc3c1418d82de1e0a09dc2ab054a04ec41a4079806e00fc03c872883170b1c5ea417780761782037c06f09a22e420acc7950f521e9c0ac879082af149c0ab417390c61fdc10d87ce819305dc06480d112ed055e3ac873f04221d1a0aac74d02aa1dba0a6c80d104620444158407029905560ab8752821f0a541f9410989ba0c8422b40f5876e03d207ec41707b604241eb40b7863602da05fc2f7017d038620c80e0814b0c0405240df86a60f6200fc0fd003d00e60e1810f096600e2037c17307cd016e18f80df02aa016c0378168829f13541d2414188720962060c14f0d11012e1918a9b0972050429480fb01820ac4025415b8b1e072a030c0610ae1056614a820c81db03b42ef406d829629240ad806d02b10576113830f02b905ae0ae85a682c32a5c0b040d782d6035a07ac2f7082e0b942b384b7095e142c07a803c830b0c2427740ab826a180420c80ab025202ec05a80a70086118204dc0bd013500c614d80308113105c0bf8175011103d60668184816f03ec07a80b6830b125c27d4109808a0422081c29f0205060e25d849a828f0b9c0a3405d80ba2c42076c30d01d9022604481cc830303bc1d5404f81f62a6c05a80bb083e0f0c021817507da013c0a1404185f2189c020407386960d9a02fc05f15fa01ca020c42f008105d62aa834682e705d41f540cf802a0bcc5bc83308137026c067817282ff153c20b8a82811704b4079816906ea022a0bdc43114b105de4e280c5132505d61e4852e821327841ea856a80bf017c1d540f581ea04220b9c09b139105c62f580d282b7052c5bb8a4882930a8c2f3817502ee2f0a0a3c22701ba174a04fc12b138501261a8809f0091046e1a58364810b0edc0428055023302d439c410f829628c2082c29d0f7d03865168ac90291036e09483aa818308a4146409b819203044de408b81f20154026808a812f025c04d40d589ae097204dc09b00a902161db80848017002c4f140b3802e162c01340a582b210a412d40a1829629240f2856116ed00963eb821d1001005e01280270772058c0018a8b002d009643680030236036a00bc025002d015e14c80a0808316a41ab40278006009c0208057014a011c41340a5843204cc43740578082000c02b886f1106009c10c882713e204c444681190f49010601380b301aa029402080031756087c4028131028e1e02059c04101aa009c0528003016602f410f822104da1ec2059c9f10006038409880b3043e1ff43f58297030d0386185830710b103565cd80a58082000c06a80a5020a009a052c027014a010206ac219043e1f82059c21f0f010296052800302de02cc10c882081672ebc2d485e10432020c41440a5814a086400140a582621e32020c04100af04cc013404181c2009c00187990082015a02cc31f09820be40e18b59016611bc00a809f00b21c640524041877a103c1b681050fe20bb4253807f15e62e7c02080d4820b0db41de840f098201fc5798b9f013e03561a78001021e035406683a280af1e64434810b0fe22e6c001879910d2205408587f101220f3c25381050b5e18bc303850300ae0be400182170f922d8c0a5823e819f033c4d24123863a16142bd40e18262009e001802701c221b408dcb9b043e2002070c02710da036e0018219104902ae18d812d0156038420082d70245028e0018027014502ae07081d906ea048a051c86f043e08644018b9b104d015e1ee8832804f222409780030f46102c01b83a71081009610f84da802f1f8410c87f08007000c0b787688007005c3b587690b12000c3b68769002e1dac0988727004a1d5c18583ef00ca02b43a540178eda005c3938003004a1d5c0ad873d05c60c2c1f7817901461d2c02b80270306046c28184a701b202345b180b30e6608543a240a3851e00943ab815b0e7a05e415382970e961ccc3a8808185f2052c114818c802f04c43b440038ed2000c0998757002e1db42088581003202ac39e40178ed2028c001876902c61cf42c481330eae) (ReplayFast.packedGroup 6 0x27c43fd4013807600d40208013043e006410c87de8033004c00c80410616087c5d487f502f2061c019802c803300fc3b08013043e1fe2009c03f0032004c41d80410432088440e87d1063e00e200cc03b006a00ec192808300321782022c2b10101004e01d8035061613bc2ef829f00760b74192811500ca040c033840507de004c0468161077a130428b8ab70092005c02a8ad88083010401f8761007600f40148177010501061928016807f00ac01d403d826200ee002887a806b04c401440338432000411080330bb6059c3d7403390161eec01787e4803300ec00b40138c620c941f7801310f2186c28b851d002e04e401140138052102c43b840510ea160405688370032004c08140318eaa1cec10887428027004c580402b88220392014c0290f2e04cc3cf402980521c945cd82190f1500a6392821f0135008e01188470266213a011c84f004600a40238a38805300ac42882e3064a187419385e1109a00ac428884f007600c2011c3250e9e212c01480230c3a213c0c38030805300a43a7403182621e4a015c84f0056058c3f4402d864a1872015c21f0e9d00a6427821913e2203a011c3070616214a010c1c30211007e01b8002803b00140134011803e00442c5801c8023004400ec00501450046264801080070014001401b8b5a051a008c575003604bc00887a28037008400d882f0ad2215405c85ab0b9203743f6801d0a0608f43e284170a1e142c1728053019a035c3f1802a803b0bdc20e401b80360014400401b8042006c00e821d0f79007617b841705ca159c257803d01ae007200dc2eb0ad2045400d82f7044e1232010c56905ee1d4c3b3812f0e9a1ca4113829301ba0b9c204845d0f55007e00280168037205c3b380950e51004e0e78013161a023c3ce401580ea01143d9401380362c32007c40d1505002e06d800507720e92003c9db10cd001600383c3001605fc1ba800501ce01541f34005800a002c0038143083205d401e8029025e05fc1ba8b51027e025c06b8172800b002c0038143005205fc1ba804f0606153c20c8175000a0eac079812b012e07ec057400b800e04bc1e18419002602c41ba817500160e64007858f06462ef4080816901ce037a007c007025e00141e18419002602c4005839915360adc09d8b49001e050426b83e48017001c09783c30832004c058837502ea001400a83ed0016163c00f8a9b0a4614ac05d839d006a010c1a480b706a6299a00fc58f02760adc0bd8acb001f286c41c850910f9002e00a8b51000e04bc005800f027600140318bc50432053200ac007025e0f0c20c800b002602c41ba8175000a03ec07c82b70086015400a8323177a0404016810c802b04ec2c78a130252271c06380c313322c3c4dc401387560edc08c813e801b0f74009400781d600540068135059a005400780070f42155c0028158802b005400f8007070e16ac2e48509028d007e003801507ba1e5200ac00b000a20bc00f883f1752203410987e70982005454e401f800e00143c882ef00162cdc2d385cd0c6204d408587e7059a2e6c422880d061e0a7428e856f03e6060413940078022001c00f8135001e15d4442401f800e002c00f808f0041007e003801f0043201c2ac87fe803f007c0058ba90042084c41540218ad204d200fc2eb0226001c0028885107e037408b85a70932221c2a68005107e002c10f821310d6208c2f580bf10aa0a3c0ae401b8122024c04d4007800a001c421801f000a002c3f3801b105e17ac00ec2131019006e002800b0fce006c10f883480370bdc2c58315000a1264422830f0f221f9c56e85a70b9a0bac2a6854f022612f4147801b02ca089416c80890a3a134a00dc1bf038229c44064007895a0044204801d0042001c42d8871059a006a003c3770016001c1738b370b56169420480910932037400582e700462d4405e8135017e2b3c077828f0222031443f884f11560c3c0924023801604d42c582f7097a0a3c1d580ef025204440348023076e00ae3fb821310350086005801d0bd604d4010858b05ee12740be402184de20aa00ec0eb0039007e2ba8134803b04d40088409059a15d442d801b911e0c3c28e818100f90046256879b0f4e15d4005809b042600363c78acf0f3d002e074800b0ede101c005800d0ede00143a685dd0c5e1664284875905d2063c0aa85eb0e8d0036005876f025e1ca400283dd0e99002e005858b0019002e0058134801b00143a6800b0e52037417382f70ad21d9c2048575082e1cfc2b380950a0604742d585c9028e08f43a9849d0e69002e097875909321dc418580050e9a0a7c00580ef01f61d4c00d822704e217442f184ee801704bc3ac84990ee200143a682dd16a21d1c0278753021e177c0c24005801600140258499059a038401b87530ede1cfc007876700220622005c005027a147c29280370066060c3af4005806e003c010812f062a016c0068753000a05c40a487350e8e0a6c0af8031140e007c00e81db0015007e02d803100420c54097800502e200340a487530e6a0a6c3a3815f140e00fc00d82f1141a0104253802b00f2062c00f80d9090e0352020c315019e07940e2815100aa041a01fc0ff097e093c0f2403180b60084097800502e21d1c00687530e6a1ca4197858b003600fc02085cf030200c2002c72905e20ad40a584bd00da)))) (q (q (ReplayFast.packedGroup 4 0x140c206803d0052006c42f810b0fde21841e187b3002a003c12980e304ee0634053808a8037004c0048001000e140c00d801f12c6218200fc38507f1006e03f80198012004c431800d106204844328755007a00a425382ed026e1fbc260885e801b0024009800d10ca00ac431400d8a12001e0048013001a21942a78863081a15b400c83c3080603ac00f8007003620c200fc3c30a220bf404c8075070603f200dc01901d6008c01e802905ce006c1f7830f00c10066009800910c1003600680130012218c206803d0052000443083c3075e03643d983d906a20f341b8805507550036009803d00121d545a189dd00510026099801f001a00f4014883907ba00f4014883901ba21f400882f70ad212743af88750f9e01ec048806b12ea260c0048520801b00f4014858b001a21f2009c0130c2e00b2009c0190026207c10c8762805b00ec01a8019064a0b840178743061200c43b0816d04221d2439d802d0c6d00c600c802f00760c940b18030805f00bc011803b024600640098219103d00be10c8299060e00640c38818805b01140a580570045006601d89f10026006410f87628033004c01d801913e21d8a00cc03d003229bc009803b0052058c440802d00b20f7441e402d802621e45d785a90bc208840a287d3005e008a00cc03b0026) (ReplayFast.packedGroup 3 0xedc08f800b00850036002887b0026009a003c007001e000a003c007000602ac0b38526801713e400640078006001c0758016800f001c00083b50031001e003816f02d600840784007800e2a2c0d580010016005404f80168017001c5458207000202ec2be805d1652005c0f2811b09be002a003c007025201bc00b4015825a2bbc00a811a803305ac06980f0800f0aec00380c8802b2a2457340138b1603d2006c00d0d41003e00e82f70b16127400780eb0049003e0028575004d003606880cb13690026028815a800f0ab408240018012004c000886702de218a000c019002600244318001001a20c40908865000e)) (q (ReplayFast.packedGroup 2 0x161dc800380060034002887b0276001c0088557006e0adc0028009001604a41db814e801704ec00380110aae00dc15b800500122cbc05a8037000e0adc09d80110aae0014004813d026a04ec00380110aae00dc15b80050012002c01b80070022155c0028b6915960adc09d8009076e13543a0839e8017) (q (ReplayFast.packedGroup 1 0x2c000800300e20212002c49f0007001c001801700120f0c02f400380020014001801700e60212005c001000701dc0014009881a000a003c1330005) (ReplayFast.packedGroup 0 0x580b3000600040028ae08007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17953 : (runProg 6 (evenMask 217) (s17953,get4 s17953 0) p17953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h64 h72 h76 h79 h80 h99 h103 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s17953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5494 u43 43) u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,Z7580,Z1193,Z1193⟩,(R u109 Z2325 109),Z3735⟩,⟨⟨(R u1 Z195 1),(R Z5788 u36 36),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1406,(R u49 Z2590 49),Z4262⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z6388,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R u93 Z1535 93),(R u113 Z2928 113),(R Z4602 u48 48)⟩,⟨⟨(R u24 Z990 24),Z6753,(R u24 Z990 24),(R u24 Z990 24)⟩,Z1943,Z3293,(R Z5096 u43 43)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5553 u43 43),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1218 24),Z7761,(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u80 Z2476 80),Z3866⟩,⟨⟨Z293,Z6012,Z293,Z293⟩,(R u60 Z1426 60),(R Z2678 u124 124),(R Z4349 u48 48)⟩,⟨⟨(R u80 Z710 80),Z6512,(R u80 Z710 80),(R u80 Z710 80)⟩,(R u93 Z1594 93),Z3038,Z4731⟩,⟨⟨Z1017,Z6893,Z1017,Z1017⟩,(R (R u103 (R Z2025 u99 99) 103) u111 111),Z3359,(R Z5160 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5638 u43 43) u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1336,(R u113 Z2517 113),(R Z3990 u72 72)⟩,⟨⟨(R u24 Z356 24),Z6092,(R u24 Z356 24),(R u24 Z356 24)⟩,(R u29 Z1477 29),(R u120 Z2776 120),Z4426⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6588 u99 99),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1735 u36 36),(R u60 (R u44 Z3062 44) 60),(R Z4815 u72 72)⟩,⟨⟨(R u29 Z1044 29),(R Z7036 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R Z2107 u42 42) u43 43),Z3545,(R Z5353 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5711 u36 36) u43 43),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1360,(R u113 Z2552 113),(R Z4047 u72 72)⟩,⟨⟨(R u106 Z492 106),(R Z6200 u99 99),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u29 Z1503 29),(R u120 Z2868 120),(R Z4530 u43 43)⟩,⟨⟨Z959,Z6680,Z959,Z959⟩,Z1860,Z3195,(R (R Z4866 u36 36) u72 72)⟩,⟨⟨(R Z1142 u88 88),Z7495,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R u106 Z2188 106) u108 108),Z3615,(R Z5425 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5502 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),(R Z7622 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2338 45),Z3771⟩,⟨⟨(R u65 Z239 65),(R (R Z5855 u43 43) u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1410,(R u113 Z2605 113),(R Z4294 u48 48)⟩,⟨⟨(R u12 Z579 12),Z6412,(R u12 Z579 12),(R u12 Z579 12)⟩,(R u29 Z1555 29),(R u60 Z2959 60),Z4615⟩,⟨⟨(R u24 Z994 24),Z6795,(R u24 Z994 24),(R u24 Z994 24)⟩,Z1962,(R u120 Z3304 120),Z5104⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5576 u43 43),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1281 93),Z7844,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2490 49),Z3875⟩,⟨⟨(R Z297 u72 72),(R Z6028 u64 64),(R Z297 u72 72),(R Z297 u72 72)⟩,(R u60 Z1431 60),Z2742,Z4362⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z6528,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,(R u80 Z1638 80),Z3044,(R (R Z4763 u48 48) u72 72)⟩,⟨⟨Z1024,Z6906,Z1024,Z1024⟩,Z2030,Z3452,(R Z5186 u48 48)⟩⟩,⟨⟨⟨Z88,(R Z5658 u48 48),Z88,Z88⟩,Z1345,Z2522,(R (R Z4012 u36 36) u72 72)⟩,⟨⟨(R u24 Z363 24),Z6120,(R u24 Z363 24),(R u24 Z363 24)⟩,(R u93 Z1486 93),Z2802,(R Z4452 u48 48)⟩,⟨⟨Z907,Z6608,Z907,Z907⟩,(R u106 Z1752 106),(R (R u60 Z3074 60) u64 64),(R (R Z4828 u36 36) u72 72)⟩,⟨⟨(R u93 Z1082 93),(R Z7151 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2121 109),Z3566,(R Z5367 u43 43)⟩⟩,⟨⟨⟨Z141,(R Z5719 u43 43),Z141,Z141⟩,Z1374,(R u113 Z2556 113),Z4143⟩,⟨⟨(R u106 Z504 106),Z6228,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u29 Z1507 29),(R u120 Z2874 120),(R Z4536 u48 48)⟩,⟨⟨Z968,(R Z6700 u64 64),Z968,Z968⟩,(R Z1867 u99 99),Z3208,(R (R (R Z4889 u43 43) u48 48) u72 72)⟩,⟨⟨Z1146,Z7520,Z1146,Z1146⟩,(R (R Z2238 u108 108) u111 111),Z3632,(R Z5444 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5527 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1203 24),(R (R Z7704 u64 64) u99 99),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u109 Z2358 109),Z3795⟩,⟨⟨Z262,Z5956,Z262,Z262⟩,Z1414,(R Z2626 u99 99),Z4314⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z6432,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R u93 Z1580 93),(R u106 Z2991 106),(R Z4690 u43 43)⟩,⟨⟨Z999,(R Z6817 u64 64),Z999,Z999⟩,Z1972,Z3318,(R Z5122 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5598 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1304,(R u113 Z2508 113),Z3880⟩,⟨⟨(R Z323 u39 39),Z6052,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1441,(R u120 Z2763 120),Z4378⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z6548,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,(R Z1654 u88 88),(R Z3048 u124 124),(R (R Z4789 u36 36) u72 72)⟩,⟨⟨Z1031,(R Z6958 u64 64),Z1031,Z1031⟩,(R u103 Z2058 103),Z3488,(R Z5321 u43 43)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5670 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1349,(R u49 Z2526 49),(R (R Z4026 u43 43) u72 72)⟩,⟨⟨(R u24 Z372 24),Z6148,(R u24 Z372 24),(R u24 Z372 24)⟩,(R u93 Z1492 93),(R u120 (R u103 Z2819 103) 120),(R Z4496 u48 48)⟩,⟨⟨Z926,Z6624,Z926,Z926⟩,(R u106 Z1756 106),(R u109 (R u93 Z3147 93) 109),(R (R Z4843 u43 43) u72 72)⟩,⟨⟨(R u24 Z1107 24),Z7212,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u106 Z2179 106),Z3575,(R Z5380 u36 36)⟩⟩,⟨⟨⟨Z183,(R Z5745 u48 48),Z183,Z183⟩,Z1383,Z2575,(R Z4166 u43 43)⟩,⟨⟨(R u79 Z550 79),Z6272,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u93 Z1527 93),(R u120 Z2883 120),(R (R Z4566 u36 36) u43 43)⟩,⟨⟨Z979,Z6720,Z979,Z979⟩,(R u109 Z1906 109),(R Z3234 u64 64),(R (R Z4897 u48 48) u72 72)⟩,⟨⟨(R u24 Z1154 24),Z7541,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u45 Z2300 45),Z3642,(R Z5458 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5542 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1209 24),Z7728,(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u109 (R u106 Z2362 106) 109),Z3823⟩,⟨⟨Z282,Z5988,Z282,Z282⟩,(R u60 Z1420 60),(R u120 Z2661 120),(R Z4331 u36 36)⟩,⟨⟨(R Z694 u16 16),(R Z6448 u64 64),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u93 Z1590 93),(R u60 Z3000 60),(R Z4706 u48 48)⟩,⟨⟨Z1005,(R Z6838 u64 64),Z1005,Z1005⟩,(R u103 Z2007 103),Z3339,(R Z5142 u43 43)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5612 u36 36) u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1328,(R u113 Z2512 113),Z3886⟩,⟨⟨(R u79 Z343 79),Z6072,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1463 u76 76) u124 124),(R u120 Z2772 120),(R Z4404 u48 48)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6564,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u113 (R u65 Z1695 65) 113),(R u60 Z3054 60),(R Z4802 u72 72)⟩,⟨⟨(R Z1038 u88 88),(R Z6991 u64 64),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u120 (R u103 Z2064 103) 120),Z3498,(R Z5335 u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5697 u43 43),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1356,(R u49 Z2531 49),(R (R Z4032 u48 48) u72 72)⟩,⟨⟨Z459,Z6179,Z459,Z459⟩,(R u93 (R Z1499 u77 77) 93),(R u120 (R u103 Z2823 103) 120),(R Z4514 u36 36)⟩,⟨⟨Z933,Z6664,Z933,Z933⟩,(R (R Z1788 u36 36) u39 39),(R Z3179 u64 64),(R (R Z4854 u48 48) u72 72)⟩,⟨⟨Z1128,Z7312,Z1128,Z1128⟩,(R (R u106 Z2184 106) u108 108),Z3593,(R Z5410 u48 48)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5760 u36 36),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1391,(R u49 Z2579 49),(R Z4172 u48 48)⟩,⟨⟨(R u79 Z556 79),Z6364,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u93 Z1531 93),(R u120 (R Z2890 u88 88) 120),(R Z4584 u36 36)⟩,⟨⟨Z985,Z6740,Z985,Z985⟩,Z1934,(R Z3260 u111 111),Z5090⟩,⟨⟨Z1167,(R Z7545 u64 64),Z1167,Z1167⟩,(R u109 Z2315 109),Z3651,(R Z5471 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5497 u43 43),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1195 u88 88),Z7582,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3756⟩,⟨⟨(R u65 Z221 65),(R Z5805 u43 43),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1407,(R u49 Z2591 49),Z4266⟩,⟨⟨(R u12 Z573 12),Z6396,(R u12 Z573 12),(R u12 Z573 12)⟩,(R u93 Z1536 93),Z2946,(R Z4603 u48 48)⟩,⟨⟨Z991,(R Z6763 u64 64),Z991,Z991⟩,Z1956,Z3294,(R Z5097 u48 48)⟩⟩,⟨⟨⟨Z35,(R Z5554 u48 48),Z35,Z35⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z7789 u99 99),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,(R u80 Z2477 80),Z3868⟩,⟨⟨(R Z294 u72 72),Z6016,(R Z294 u72 72),(R Z294 u72 72)⟩,(R u60 Z1428 60),(R u113 Z2708 113),(R Z4350 u48 48)⟩,⟨⟨(R u80 Z712 80),Z6516,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u93 (R u79 Z1595 79) 93),Z3041,(R Z4753 u72 72)⟩,⟨⟨Z1018,Z6899,Z1018,Z1018⟩,(R (R u103 Z2027 103) u111 111),Z3385,(R (R Z5178 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5645 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1341,(R u113 Z2518 113),(R Z3994 u72 72)⟩,⟨⟨Z357,Z6096,Z357,Z357⟩,(R u29 Z1483 29),Z2780,(R Z4446 u43 43)⟩,⟨⟨Z894,(R Z6592 u99 99),Z894,Z894⟩,(R (R Z1736 u36 36) u42 42),(R u60 (R u44 Z3066 44) 60),(R (R Z4816 u36 36) u72 72)⟩,⟨⟨(R u93 Z1070 93),Z7087,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 (R u106 Z2110 106) 109),Z3547,(R Z5357 u43 43)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5712 u36 36) u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1368,(R u113 Z2553 113),Z4126⟩,⟨⟨(R u106 Z495 106),Z6212,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u29 Z1504 29),(R u120 Z2869 120),(R Z4531 u43 43)⟩,⟨⟨Z960,Z6684,Z960,Z960⟩,Z1863,Z3198,(R (R Z4867 u36 36) u72 72)⟩,⟨⟨(R Z1143 u88 88),(R Z7500 u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2231,Z3616,(R Z5426 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5511 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1199 u88 88),Z7625,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2339 45),Z3774⟩,⟨⟨(R Z244 u77 77),(R (R Z5856 u43 43) u48 48),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1411,(R u113 Z2612 113),(R Z4296 u48 48)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z6416 u99 99),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R u29 Z1557 29),(R u106 Z2978 106),(R (R Z4675 u43 43) u48 48)⟩,⟨⟨(R u24 Z995 24),Z6798,(R u24 Z995 24),(R u24 Z995 24)⟩,Z1963,(R u120 Z3305 120),(R Z5105 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5579 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1286 93),Z7846,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2505 49),Z3876⟩,⟨⟨Z298,Z6031,Z298,Z298⟩,(R u60 (R u12 Z1432 12) 60),Z2754,Z4366⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z6532 u64 64),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,(R u80 Z1644 80),Z3045,(R Z4784 u72 72)⟩,⟨⟨Z1025,(R Z6931 u64 64),Z1025,Z1025⟩,(R (R (R Z2053 u36 36) u39 39) u56 56),Z3454,Z5313⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5663 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1346,(R u49 Z2523 49),(R Z4014 u72 72)⟩,⟨⟨(R u24 Z365 24),Z6128,(R u24 Z365 24),(R u24 Z365 24)⟩,(R u93 Z1488 93),Z2805,Z4466⟩,⟨⟨Z920,Z6612,Z920,Z920⟩,(R u106 Z1753 106),(R u45 (R u29 Z3115 29) 45),(R (R Z4832 u43 43) u72 72)⟩,⟨⟨(R u93 Z1083 93),Z7165,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2122 109),Z3569,(R Z5368 u48 48)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5720 u48 48),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1380,(R u113 Z2557 113),Z4146⟩,⟨⟨(R u106 Z505 106),(R Z6232 u64 64),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u29 Z1508 29),(R u120 Z2877 120),Z4546⟩,⟨⟨Z969,(R Z6708 u64 64),Z969,Z969⟩,(R (R Z1869 u99 99) u108 108),Z3209,(R (R Z4892 u43 43) u72 72)⟩,⟨⟨(R Z1147 u88 88),Z7523,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R (R (R Z2240 u99 99) u108 108) u111 111),Z3633,(R Z5448 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5532 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1204 24),(R Z7711 u64 64),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u109 Z2359 109),Z3799⟩,⟨⟨Z263,Z5964,Z263,Z263⟩,(R u12 Z1416 12),Z2628,Z4318⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6436,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1581 93),(R u106 Z2992 106),(R Z4702 u48 48)⟩,⟨⟨(R u24 Z1000 24),Z6831,(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z1974,Z3328,(R Z5128 u36 36)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5602 u43 43),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1307,(R u113 Z2509 113),Z3881⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z6060,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,Z1444,(R u120 Z2764 120),(R Z4384 u36 36)⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z6552,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,(R u49 (R u1 Z1669 1) 49),(R Z3049 u124 124),(R (R Z4793 u43 43) u72 72)⟩,⟨⟨Z1035,(R Z6970 u64 64),Z1035,Z1035⟩,(R u120 (R u103 Z2059 103) 120),Z3489,(R Z5322 u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5671 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1353,(R u49 Z2528 49),(R (R Z4027 u43 43) u72 72)⟩,⟨⟨(R u65 Z434 65),Z6156,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1493 93),(R u120 Z2820 120),Z4506⟩,⟨⟨Z927,(R Z6628 u64 64),Z927,Z927⟩,(R u106 Z1758 106),(R u109 (R u93 Z3150 93) 109),(R (R Z4844 u48 48) u72 72)⟩,⟨⟨(R u24 Z1108 24),Z7224,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u106 Z2180 106),Z3579,(R Z5381 u36 36)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z5746 u48 48),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,Z1384,(R u49 Z2576 49),(R Z4167 u43 43)⟩,⟨⟨(R u79 Z551 79),(R Z6292 u64 64),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u93 Z1528 93),(R u120 Z2887 120),(R (R Z4567 u36 36) u43 43)⟩,⟨⟨Z980,Z6723,Z980,Z980⟩,(R u109 (R u103 Z1911 103) 109),(R Z3235 u64 64),(R Z5083 u48 48)⟩,⟨⟨(R u24 Z1155 24),Z7542,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u45 Z2305 45),Z3644,(R Z5459 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5546 u36 36) u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1212 24),(R Z7731 u64 64),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u109 Z2363 109),Z3854⟩,⟨⟨Z290,Z5992,Z290,Z290⟩,(R u12 Z1421 12),(R u120 Z2666 120),(R Z4332 u36 36)⟩,⟨⟨(R Z695 u16 16),Z6496,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u93 (R u79 Z1591 79) 93),(R u60 Z3004 60),(R Z4707 u48 48)⟩,⟨⟨(R u24 Z1006 24),Z6876,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u103 Z2013 103),Z3351,(R Z5143 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5615 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1330,(R u113 Z2513 113),(R Z3978 u72 72)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z6080,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,(R (R Z1464 u76 76) u124 124),(R u120 Z2773 120),Z4414⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6568 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u113 (R u65 Z1704 65) 113),(R u60 (R u44 Z3055 44) 60),(R (R Z4803 u36 36) u72 72)⟩,⟨⟨(R Z1040 u88 88),Z7014,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u120 Z2068 120),Z3501,(R Z5342 u36 36)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5700 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1357,(R u49 Z2532 49),(R Z4042 u72 72)⟩,⟨⟨(R u12 Z460 12),Z6180,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1500,(R u103 Z2832 103),(R Z4515 u36 36)⟩,⟨⟨Z934,Z6668,Z934,Z934⟩,(R (R Z1789 u36 36) u43 43),(R Z3181 u64 64),(R (R Z4859 u36 36) u72 72)⟩,⟨⟨Z1131,Z7390,Z1131,Z1131⟩,(R (R u106 Z2185 106) u108 108),Z3595,(R Z5411 u48 48)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R (R Z5774 u36 36) u43 43) u48 48),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,Z1394,(R u49 Z2587 49),Z4183⟩,⟨⟨(R u79 Z557 79),(R Z6368 u99 99),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u93 Z1532 93),(R u120 (R Z2891 u88 88) 120),(R Z4587 u36 36)⟩,⟨⟨Z986,(R Z6747 u64 64),Z986,Z986⟩,Z1936,(R Z3261 u111 111),Z5091⟩,⟨⟨Z1187,(R Z7556 u64 64),Z1187,Z1187⟩,(R u109 Z2316 109),Z3689,(R Z5472 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5498 u43 43),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1196 u88 88),Z7586,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2329,Z3763⟩,⟨⟨(R u65 Z226 65),(R Z5809 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1408,(R u113 Z2602 113),Z4270⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z6400 u64 64),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,Z1553,(R u60 Z2947 60),(R Z4604 u48 48)⟩,⟨⟨Z992,Z6768,Z992,Z992⟩,Z1957,(R u120 Z3298 120),Z5100⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5572 u43 43) u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,Z7810,Z1254,Z1254⟩,(R u80 Z2481 80),Z3873⟩,⟨⟨(R Z295 u72 72),Z6020,(R Z295 u72 72),(R Z295 u72 72)⟩,(R u60 (R u12 Z1429 12) 60),Z2731,(R Z4351 u48 48)⟩,⟨⟨Z715,Z6520,Z715,Z715⟩,Z1606,Z3042,(R (R Z4758 u36 36) u72 72)⟩,⟨⟨Z1019,(R Z6900 u64 64),Z1019,Z1019⟩,(R (R u103 (R Z2028 u99 99) 103) u111 111),Z3434,(R Z5181 u43 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5646 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1342,(R u113 Z2519 113),(R Z3998 u72 72)⟩,⟨⟨(R u24 Z359 24),(R Z6100 u64 64),(R u24 Z359 24),(R u24 Z359 24)⟩,(R u93 Z1484 93),Z2785,(R Z4450 u48 48)⟩,⟨⟨Z905,(R Z6596 u99 99),Z905,Z905⟩,(R u106 Z1749 106),(R u60 Z3067 60),(R (R Z4820 u43 43) u72 72)⟩,⟨⟨(R u93 Z1076 93),Z7120,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 (R u106 Z2115 106) 109),Z3563,(R Z5358 u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5715 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1369,(R u113 Z2554 113),Z4130⟩,⟨⟨Z502,Z6216,Z502,Z502⟩,(R u29 Z1505 29),(R u120 Z2871 120),(R Z4534 u48 48)⟩,⟨⟨Z962,Z6692,Z962,Z962⟩,(R (R Z1865 u99 99) u108 108),Z3206,(R (R Z4870 u43 43) u72 72)⟩,⟨⟨(R Z1144 u88 88),Z7514,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R (R (R Z2236 u99 99) u108 108) u111 111),Z3619,(R Z5433 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5516 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1200,(R Z7632 u64 64),Z1200,Z1200⟩,(R u109 (R u106 Z2356 106) 109),Z3793⟩,⟨⟨Z247,(R Z5862 u43 43),Z247,Z247⟩,Z1412,(R u113 Z2614 113),Z4306⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z6420,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,(R u29 Z1564 29),(R u106 Z2982 106),(R Z4686 u43 43)⟩,⟨⟨(R u24 Z996 24),(R Z6805 u64 64),(R u24 Z996 24),(R u24 Z996 24)⟩,Z1969,(R u120 Z3310 120),(R Z5109 u43 43)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5580 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1287 93),(R Z7848 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2506 113),Z3878⟩,⟨⟨(R Z299 u72 72),Z6036,(R Z299 u72 72),(R Z299 u72 72)⟩,(R u60 (R u12 Z1433 12) 60),(R Z2757 u56 56),Z4367⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z6536 u99 99),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,(R u80 Z1648 80),(R Z3046 u124 124),(R Z4785 u72 72)⟩,⟨⟨Z1029,Z6951,Z1029,Z1029⟩,(R (R (R (R Z2055 u36 36) u39 39) u48 48) u56 56),Z3456,Z5316⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5666 u36 36) u43 43),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1347,(R u49 Z2524 49),(R Z4015 u72 72)⟩,⟨⟨Z366,Z6132,Z366,Z366⟩,(R u93 Z1489 93),(R u120 (R u103 Z2816 103) 120),Z4478⟩,⟨⟨Z923,Z6616,Z923,Z923⟩,Z1754,(R u45 (R u29 Z3121 29) 45),(R (R Z4833 u48 48) u72 72)⟩,⟨⟨Z1091,(R Z7172 u64 64),Z1091,Z1091⟩,(R u106 Z2170 106),Z3572,(R (R Z5376 u36 36) u43 43)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5738 u43 43) u48 48),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1381,(R u113 Z2558 113),(R Z4151 u36 36)⟩,⟨⟨(R Z506 u76 76),Z6244,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u29 Z1509 29),(R u120 Z2878 120),(R Z4555 u36 36)⟩,⟨⟨Z970,(R Z6712 u64 64),Z970,Z970⟩,(R u109 (R u103 Z1899 103) 109),Z3211,(R (R Z4893 u43 43) u72 72)⟩,⟨⟨Z1148,(R Z7531 u99 99),Z1148,Z1148⟩,(R (R Z2241 u99 99) u111 111),Z3639,(R Z5449 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5536 u43 43),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1206 24),Z7721,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u109 (R u106 Z2360 106) 109),Z3800⟩,⟨⟨Z267,Z5976,Z267,Z267⟩,(R u60 Z1417 60),(R (R Z2651 u36 36) u56 56),Z4322⟩,⟨⟨Z671,Z6440,Z671,Z671⟩,(R u93 (R u79 Z1582 79) 93),(R Z2994 u124 124),(R Z4703 u48 48)⟩,⟨⟨(R u24 Z1001 24),Z6833,(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z1975,Z3333,(R Z5133 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5603 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1321,(R u113 Z2510 113),Z3882⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z6064,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,Z1450,Z2769,Z4386⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6556,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,(R u49 (R u1 Z1675 1) 49),(R Z3050 u124 124),(R (R Z4794 u48 48) u72 72)⟩,⟨⟨(R Z1036 u88 88),Z6984,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u103 Z2061 103),Z3495,Z5329⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5675 u48 48),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1354,(R u49 Z2529 49),(R (R Z4028 u43 43) u72 72)⟩,⟨⟨(R u65 Z441 65),Z6160,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1495 93),(R u120 (R u103 Z2821 103) 120),Z4507⟩,⟨⟨Z930,Z6656,Z930,Z930⟩,Z1761,(R u109 (R u93 Z3151 93) 109),(R (R Z4849 u36 36) u72 72)⟩,⟨⟨(R u24 Z1111 24),Z7285,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u106 Z2182 106),Z3589,(R Z5385 u48 48)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5756 u36 36) u48 48),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1385,(R u49 Z2577 49),(R Z4170 u48 48)⟩,⟨⟨Z554,Z6352,Z554,Z554⟩,(R u93 Z1529 93),(R u120 (R Z2888 u88 88) 120),(R (R Z4571 u36 36) u48 48)⟩,⟨⟨Z983,(R Z6730 u64 64),Z983,Z983⟩,(R u109 (R u103 Z1912 103) 109),Z3242,Z5088⟩,⟨⟨(R u24 Z1158 24),Z7543,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u45 Z2312 45),Z3645,(R Z5464 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5549 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1213 24),(R Z7732 u64 64),(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u109 Z2364 109),Z3860⟩,⟨⟨Z291,(R Z5996 u99 99),Z291,Z291⟩,(R u60 (R u12 Z1423 12) 60),(R u120 Z2667 120),Z4334⟩,⟨⟨Z696,(R Z6500 u99 99),Z696,Z696⟩,(R u93 Z1592 93),(R u60 Z3006 60),(R Z4708 u48 48)⟩,⟨⟨(R u24 Z1007 24),(R Z6883 u64 64),(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R u103 Z2019 103),Z3352,(R Z5148 u36 36)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5616 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1333,(R u113 Z2514 113),(R Z3979 u72 72)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z6084,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,(R (R Z1465 u76 76) u124 124),(R u120 Z2774 120),Z4418⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6580 u99 99),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u113 (R u65 Z1705 65) 113),(R u60 (R u44 Z3060 44) 60),(R (R Z4807 u43 43) u72 72)⟩,⟨⟨(R Z1041 u88 88),(R Z7015 u64 64),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u120 Z2070 120),Z3505,(R Z5347 u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5701 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1358,(R u113 Z2550 113),(R Z4043 u72 72)⟩,⟨⟨(R u12 Z471 12),Z6184,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u29 Z1501 29),(R u103 Z2833 103),(R Z4516 u36 36)⟩,⟨⟨Z936,(R Z6672 u64 64),Z936,Z936⟩,Z1856,(R Z3182 u64 64),(R (R (R Z4862 u36 36) u43 43) u72 72)⟩,⟨⟨Z1138,Z7490,Z1138,Z1138⟩,(R (R u106 Z2186 106) u108 108),Z3613,Z5420⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z5781 u36 36) u48 48),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,Z1395,(R u49 Z2588 49),Z4254⟩,⟨⟨(R Z562 u76 76),Z6380,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u93 Z1533 93),(R u120 (R Z2892 u88 88) 120),(R Z4598 u43 43)⟩,⟨⟨Z988,Z6750,Z988,Z988⟩,Z1937,(R Z3263 u111 111),(R Z5092 u36 36)⟩,⟨⟨Z1190,Z7559,Z1190,Z1190⟩,(R u109 Z2322 109),Z3691,(R Z5475 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5501 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1197 u88 88),(R Z7587 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2337 45),Z3765⟩,⟨⟨(R u65 Z227 65),(R Z5810 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1409,(R u113 Z2603 113),(R Z4274 u36 36)⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z6408,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,(R u29 Z1554 29),(R u60 Z2957 60),Z4614⟩,⟨⟨Z993,(R Z6778 u64 64),Z993,Z993⟩,Z1960,(R u120 Z3299 120),Z5101⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5575 u43 43),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1255 29),Z7835,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2482 u108 108) u111 111),Z3874⟩,⟨⟨(R Z296 u72 72),Z6024,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u12 Z1430 12),Z2734,(R Z4352 u48 48)⟩,⟨⟨(R Z722 u77 77),Z6524,(R Z722 u77 77),(R Z722 u77 77)⟩,(R (R Z1629 u16 16) u64 64),Z3043,(R (R Z4762 u43 43) u72 72)⟩,⟨⟨Z1023,Z6903,Z1023,Z1023⟩,(R (R u103 (R Z2029 u99 99) 103) u111 111),Z3451,(R Z5185 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5653 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1344,(R u113 Z2521 113),(R Z4006 u72 72)⟩,⟨⟨Z360,Z6104,Z360,Z360⟩,(R u93 Z1485 93),Z2787,(R Z4451 u48 48)⟩,⟨⟨Z906,(R (R Z6600 u64 64) u99 99),Z906,Z906⟩,Z1750,(R u60 (R u44 Z3072 44) 60),(R (R Z4821 u48 48) u72 72)⟩,⟨⟨(R u93 Z1077 93),(R Z7127 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 (R u106 Z2116 106) 109),Z3564,(R Z5363 u36 36)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5716 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1370,(R u113 Z2555 113),Z4139⟩,⟨⟨(R u106 Z503 106),Z6220,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u29 Z1506 29),(R u120 Z2872 120),(R Z4535 u48 48)⟩,⟨⟨Z967,Z6696,Z967,Z967⟩,(R (R Z1866 u99 99) u108 108),Z3207,(R (R Z4871 u48 48) u72 72)⟩,⟨⟨(R Z1145 u88 88),Z7516,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R (R (R Z2237 u99 99) u108 108) u111 111),Z3620,(R Z5438 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5522 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1202 24),(R Z7703 u99 99),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u109 Z2357 109),Z3794⟩,⟨⟨Z261,(R Z5868 u48 48),Z261,Z261⟩,Z1413,(R u113 Z2616 113),Z4310⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z6428,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,(R u29 Z1566 29),(R u106 Z2989 106),(R Z4687 u43 43)⟩,⟨⟨Z997,Z6807,Z997,Z997⟩,Z1971,(R Z3313 u124 124),(R Z5110 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5593 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1292 93),(R u113 Z2507 113),Z3879⟩,⟨⟨(R Z321 u15 15),Z6048,(R Z321 u15 15),(R Z321 u15 15)⟩,Z1440,(R u120 Z2762 120),Z4374⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z6540,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,(R u80 Z1651 80),(R Z3047 u124 124),(R Z4788 u72 72)⟩,⟨⟨Z1030,Z6957,Z1030,Z1030⟩,(R u103 Z2057 103),Z3458,(R Z5317 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5667 u36 36) u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1348,(R u49 Z2525 49),(R (R Z4025 u43 43) u72 72)⟩,⟨⟨(R u24 Z369 24),(R Z6136 u99 99),(R u24 Z369 24),(R u24 Z369 24)⟩,(R u93 Z1490 93),(R u120 Z2817 120),(R Z4495 u48 48)⟩,⟨⟨Z924,Z6620,Z924,Z924⟩,(R u106 Z1755 106),(R u109 (R u93 Z3141 93) 109),(R (R Z4839 u36 36) u72 72)⟩,⟨⟨Z1095,Z7207,Z1095,Z1095⟩,(R u106 Z2171 106),Z3574,(R (R Z5377 u36 36) u48 48)⟩⟩,⟨⟨⟨Z177,(R Z5741 u43 43),Z177,Z177⟩,Z1382,Z2574,(R Z4152 u36 36)⟩,⟨⟨Z512,(R Z6260 u99 99),Z512,Z512⟩,(R u29 Z1510 29),(R u120 Z2880 120),(R Z4556 u36 36)⟩,⟨⟨Z971,Z6713,Z971,Z971⟩,(R u109 Z1905 109),(R Z3233 u64 64),(R (R Z4896 u48 48) u72 72)⟩,⟨⟨(R u24 Z1149 24),Z7540,(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u45 Z2297 45),Z3641,(R Z5454 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5537 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1207 24),Z7725,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u109 (R u106 Z2361 106) 109),Z3810⟩,⟨⟨Z281,Z5980,Z281,Z281⟩,(R u12 Z1419 12),(R u120 Z2660 120),Z4326⟩,⟨⟨(R Z692 u16 16),Z6444,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u93 Z1583 93),Z2999,(R Z4704 u48 48)⟩,⟨⟨(R u24 Z1002 24),Z6837,(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z1976,Z3337,(R Z5138 u36 36)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5608 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1322,(R u113 Z2511 113),Z3883⟩,⟨⟨(R u103 Z342 103),(R Z6068 u99 99),(R u103 Z342 103),(R u103 Z342 103)⟩,(R (R Z1462 u76 76) u124 124),(R u120 Z2771 120),(R Z4402 u48 48)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6560,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u49 (R u1 Z1679 1) 49),Z3051,(R Z4799 u72 72)⟩,⟨⟨(R Z1037 u88 88),Z6990,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u120 (R u103 Z2062 103) 120),Z3496,(R Z5330 u36 36)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5693 u43 43) u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1355,(R u49 Z2530 49),(R (R Z4031 u48 48) u72 72)⟩,⟨⟨(R Z455 u77 77),(R Z6168 u64 64),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u93 Z1497 93),(R u120 Z2822 120),Z4510⟩,⟨⟨Z932,Z6660,Z932,Z932⟩,(R (R (R Z1787 u36 36) u39 39) u43 43),Z3158,(R (R Z4853 u43 43) u72 72)⟩,⟨⟨Z1127,(R Z7291 u64 64),Z1127,Z1127⟩,(R (R u106 Z2183 106) u108 108),Z3591,(R (R Z5403 u43 43) u48 48)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5759 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1388,(R u49 Z2578 49),(R Z4171 u48 48)⟩,⟨⟨(R u79 Z555 79),Z6360,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u93 Z1530 93),(R u120 (R Z2889 u88 88) 120),(R Z4583 u36 36)⟩,⟨⟨Z984,Z6737,Z984,Z984⟩,Z1924,(R Z3258 u111 111),Z5089⟩,⟨⟨Z1161,Z7544,Z1161,Z1161⟩,(R u109 Z2314 109),Z3649,(R (R Z5468 u36 36) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5550 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1215 24),(R Z7747 u64 64),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u109 Z2365 109),Z3861⟩,⟨⟨Z292,Z6008,Z292,Z292⟩,(R u12 Z1425 12),(R u120 Z2673 120),(R Z4346 u43 43)⟩,⟨⟨(R u80 Z708 80),Z6504,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u93 (R u79 Z1593 79) 93),Z3037,Z4730⟩,⟨⟨(R u24 Z1008 24),Z6890,(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R (R u103 (R Z2024 u99 99) 103) u111 111),Z3357,(R (R Z5152 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5620 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1335,(R u113 Z2516 113),(R Z3986 u72 72)⟩,⟨⟨Z354,Z6088,Z354,Z354⟩,(R u29 Z1473 29),(R u120 Z2775 120),Z4419⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6584 u99 99),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z1733 u36 36) u42 42),(R u60 Z3061 60),(R (R Z4808 u48 48) u72 72)⟩,⟨⟨Z1042,Z7029,Z1042,Z1042⟩,(R u120 Z2073 120),Z3506,Z5352⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5708 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1359,(R u113 Z2551 113),(R Z4046 u72 72)⟩,⟨⟨Z491,Z6192,Z491,Z491⟩,(R u29 Z1502 29),(R u120 Z2867 120),Z4518⟩,⟨⟨Z941,Z6676,Z941,Z941⟩,Z1857,Z3183,(R (R (R Z4863 u36 36) u48 48) u72 72)⟩,⟨⟨Z1140,Z7493,Z1140,Z1140⟩,(R u106 Z2187 106),Z3614,(R Z5421 u36 36)⟩⟩,⟨⟨⟨Z194,(R (R Z5782 u36 36) u48 48),Z194,Z194⟩,Z1396,(R u49 Z2589 49),Z4258⟩,⟨⟨(R u12 Z567 12),Z6384,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u93 Z1534 93),(R u113 Z2921 113),(R Z4599 u43 43)⟩,⟨⟨Z989,Z6751,Z989,Z989⟩,Z1940,(R u120 Z3292 120),Z5093⟩,⟨⟨Z1192,(R Z7565 u64 64),Z1192,Z1192⟩,(R u109 Z2323 109),Z3703,(R Z5476 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17953 ok17953)
