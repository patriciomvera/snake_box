import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s35578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 7084333437505344225310) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 1130494776001740822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 1153055654421626892) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9740205152082650513412) (lf 774711499381112872) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062944631225090188) (lf 8265096200508301541416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1130531062167699512) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 8560118002699601379364) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 7084324422609508073488) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 9298167918430513791028) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 1130538762238869612) (lf 5973401673) (lf 5973401673)) (node (lf 210014640521278) (lf 140749837107256) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12416360585) (lf 98967723868206) (lf 12416360585) (lf 12416360585)) (node (lf 1548459) (lf 747682759690207244) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 1153022668803866632) (lf 843877) (lf 843877)) (lf 3391803))) (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 7527172388865490616350) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761481) (lf 1130494776941264932) (lf 1761481) (lf 1761481)) (node (lf 13429788191944845393964) (lf 1107963581578215438) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7379454313395251101828) (lf 819750800632234030) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855780147877691534) (lf 7822239236948668891180) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750363153) (lf 1062957274601717828) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298262528114529304756) (lf 1098968476817227812) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1543675923) (lf 7379517363785671557136) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 7896161332227578953792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 630578719991365640) (lf 2056413) (lf 2056413)) (node (lf 3383707) (lf 1071964470836396100) (lf 3383707) (lf 3383707))) (node (node (lf 1581215) (lf 138550545711156) (lf 1581215) (lf 1581215)) (node (lf 4362575917) (lf 1098963530625744908) (lf 4362575917) (lf 4362575917)) (node (lf 1089999768121016482) (lf 1062924286098604040) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3391821))) (node (node (node (lf 9463472261) (lf 11543273516) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 7822194198753371848744) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333810761) (lf 1130537657895387172) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127393965) (lf 81369766690836) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743109) (lf 92368640737296) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369129474180087848) (lf 7084369475098456277038) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 48933972254741) (lf 130852286480464) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913385) (lf 882796792335859750) (lf 7986913385) (lf 7986913385))) (node (node (lf 117110136283283) (lf 92369580261406) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 698139315229851656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 8707502788712033533960) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 1099005860212703312) (lf 3227927) (lf 3227927))) (node (node (lf 88255274378863047984037892) (lf 117661166649416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 532543) (lf 85221681332238) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 675616915288408076) (lf 16443613413) (lf 16443613413)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 14362001443) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 7379517376979811090472) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 1130533259983028262) (lf 1663115) (lf 1663115)) (node (lf 140753462198504) (lf 1098960780235833366) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9961448981879765196810) (lf 6715326490739862650896) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 31339638464533) (lf 9298077843139431333934) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653250196) (lf 17181139032) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056427) (lf 882806687940509752) (lf 2056427) (lf 2056427))) (node (node (lf 12282159239) (lf 109962437656616) (lf 12282159239) (lf 12282159239)) (node (lf 12416639157) (lf 1062934733338279944) (lf 12416639157) (lf 12416639157)) (node (lf 778271) (lf 9076536749378697986056) (lf 778271) (lf 778271)) (node (lf 3260711) (lf 9003074085033454960744) (lf 3260711) (lf 3260711))) (node (node (lf 30239724216359) (lf 6715371534432717832222) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 882790749048438804) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908967) (lf 882782498147827724) (lf 1908967) (lf 1908967)) (lf 3211625)))) (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (node (lf 31338833174565) (lf 8264925058224903012382) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 137998776270870) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 8560036925811680657422) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342520455) (lf 963862690173468712) (lf 11342520455) (lf 11342520455)) (node (lf 1433647) (lf 7084333445201925619756) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 1098979474550980664) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727329169461) (lf 882795692287361060) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898505) (lf 7084333429808762830864) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 7896071254737473241142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 1108016360619688046) (lf 6510288969) (lf 6510288969)) (node (lf 17248821441) (lf 9076861034940148318264) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302683) (lf 112161863598126) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 882790748511567884) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 8707745983091911983112) (lf 827427) (lf 827427)) (lf 3408193))) (node (node (node (lf 729663413244969092) (lf 774708755769425936) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7046897705) (lf 9298077834343338311710) (lf 7046897705) (lf 7046897705)) (node (lf 14430052487) (lf 1130511269615927332) (lf 14430052487) (lf 14430052487)) (node (lf 139104127639757) (lf 1107963581578280974) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 819754099167117364) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 8265006130714777223212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396644407632368042000) (lf 1098986071620747332) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974951) (lf 9076843009546522525732) (lf 974951) (lf 974951))) (node (node (lf 12013707411) (lf 7379562399781945344016) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 7822338331533634011208) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 9002641686692668473352) (lf 2056415) (lf 2056415)) (node (lf 3260681) (lf 8707908145663846449220) (lf 3260681) (lf 3260681))) (node (node (lf 1843393) (lf 116560447045686) (lf 1843393) (lf 1843393)) (node (lf 8389107757) (lf 140747891376140) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 8707908112678497615880) (lf 7047258181) (lf 7047258181)) (lf 3244369))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 10000375941) (lf 10000375941)) (node (lf 8560118005452542083208) (lf 7084333443002902364200) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12101532535098593321028) (lf 140754334023716) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7449927727) (lf 1098959680724205588) (lf 7449927727) (lf 7449927727))) (node (node (lf 774698310208405636) (lf 100065222246416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 7379562416274619760686) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 17181139024) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986815033) (lf 1062940778772955174) (lf 7986815033) (lf 7986815033))) (node (node (lf 954862087049461892) (lf 100066161770526) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813353) (lf 747682759421771784) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305037) (lf 1152999579059339272) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 140753326932048) (lf 3408159) (lf 3408159))) (node (node (lf 95119098552453) (lf 117661435084876) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 1062934733740933134) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 738667310608580620) (lf 16443547813) (lf 16443547813)) (lf 3375457))) (node (node (node (lf 1122439) (lf 15033172035) (lf 1122439) (lf 1122439)) (node (lf 3020201997) (lf 8264961092519480180776) (lf 3020201997) (lf 3020201997)) (node (lf 44535388872717) (lf 1130537658029604902) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181819112) (lf 1153055655092715542) (lf 17181819112) (lf 17181819112))) (node (node (lf 9731956871) (lf 9297870661063897497616) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 7527091336166825705524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 1071984265065775208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436585126035516) (lf 9076680890955053170744) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 100615985488007) (lf 123156577386536) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703145) (lf 1098963530357309448) (lf 106115288703145) (lf 106115288703145)) (node (lf 14967038111) (lf 747672310303211528) (lf 14967038111) (lf 14967038111)) (node (lf 3178801) (lf 1153056760107286632) (lf 3178801) (lf 3178801))) (node (node (lf 88859811120682653817520134) (lf 8264898036627138740254) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559225) (lf 1130531059751780372) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 1044912086343876620) (lf 16040911015) (lf 16040911015)) (lf 3178861)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 2751782921) (lf 9297969747952281223198) (lf 2751782921) (lf 2751782921)) (node (lf 125908377247941) (lf 1062934734277804054) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772246187) (lf 828740402667782158) (lf 15772246187) (lf 15772246187))) (node (node (lf 110510650499205) (lf 819749701120606252) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449468943) (lf 7895990184446622285868) (lf 7449468943) (lf 7449468943)) (node (lf 1663119) (lf 140749837656120) (lf 1663119) (lf 1663119)) (node (lf 139104664461525) (lf 1044925280483409956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5435957261) (lf 9297942718657935556624) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796951) (lf 9298059833138968330294) (lf 31339772796951) (lf 31339772796951)) (node (lf 761931) (lf 140753864188020) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 107758045757508) (lf 3195139) (lf 3195139))) (node (node (lf 10551816850382935736334) (lf 138550143057966) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466523) (lf 85221547114508) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 74772696924168) (lf 1990885) (lf 1990885)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 819744752043212816) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 9298122870339612098590) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200129670) (lf 137999715860516) (lf 126458200129670) (lf 126458200129670)) (node (lf 15906676941) (lf 675621313334919188) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624270987) (lf 918839888039215168) (lf 13624270987) (lf 13624270987)) (node (lf 3154485265) (lf 7822338316140471222316) (lf 3154485265) (lf 3154485265)) (node (lf 16309199059) (lf 140750642962500) (lf 16309199059) (lf 16309199059)) (node (lf 7986667575) (lf 7231952430489609371686) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 7527172381168909221904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 9298113888429124780108) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 5534662808028219293704) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 1153051260133146692) (lf 3244301) (lf 3244301))) (node (node (lf 417827) (lf 109964048269376) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 1130493675953225742) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 6789041407241773760524) (lf 7315693605) (lf 7315693605)) (lf 3391829))) (node (node (node (lf 13221666949) (lf 12886237248) (lf 13221666949) (lf 13221666949)) (node (lf 3154485291) (lf 7895990182247599030312) (lf 3154485291) (lf 3154485291)) (node (lf 15638012041) (lf 1130511269750145062) (lf 15638012041) (lf 15638012041)) (node (lf 1958119) (lf 738672807629848598) (lf 1958119) (lf 1958119))) (node (node (lf 918828891447050372) (lf 116557896908816) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 8265006131814288850990) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 129752774836312) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852466233) (lf 1098969576328855590) (lf 7852466233) (lf 7852466233))) (node (node (lf 10256777044238822162438) (lf 116558836432926) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3825655849) (lf 882790748243132424) (lf 3825655849) (lf 3825655849)) (node (lf 16980353229) (lf 9076473698983914684424) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 1099005860212703320) (lf 3195173) (lf 3195173))) (node (node (lf 99517413499013) (lf 123159530176596) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 1098963530759962638) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 747674509326467084) (lf 7449944167) (lf 7449944167)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 774708756708950046) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 8265006128515753967656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827885064449117683724) (lf 140754334040102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13651122103080490516530) (lf 8560036937906308562980) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 10671480971) (lf 7084306408210998558736) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573461) (lf 7822284277342989189172) (lf 134702322573461) (lf 134702322573461)) (node (lf 14967038103) (lf 1130538761970434152) (lf 14967038103) (lf 14967038103)) (node (lf 141304224653533) (lf 1062950674377605176) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237141) (lf 100067101294636) (lf 1237141) (lf 1237141)) (node (lf 864792845495992488) (lf 140747891343368) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12986944728738600517712) (lf 9002758780282980319240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195187) (lf 1153056760912593012) (lf 3195187) (lf 3195187))) (node (node (lf 127005338443943) (lf 7084324430306089467934) (lf 127005338443943) (lf 127005338443943)) (node (lf 565315) (lf 1130534358286712852) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1044912086343942156) (lf 1908841) (lf 1908841)) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 7527136360068471586846) (lf 57727112241161) (lf 57727112241161)) (node (lf 954875284611965060) (lf 1107970730551590934) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 68726792478765) (lf 78071231807502) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11342585993) (lf 918828892922937388) (lf 11342585993) (lf 11342585993)) (node (lf 131403384971407) (lf 7822230229749414133804) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783528078) (lf 107762542116932) (lf 130856783528078) (lf 130856783528078)) (node (lf 1135041812513980628) (lf 1107975676206120996) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956873) (lf 7822230214356251344912) (lf 9731956873) (lf 9731956873)) (node (lf 65424633159703) (lf 7822338327135587500096) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287955020955674) (lf 5239505895649074839560) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3350935) (lf 1107993268392165444) (lf 3350935) (lf 3350935))) (node (node (lf 12819095695) (lf 112162266251316) (lf 12819095695) (lf 12819095695)) (node (lf 2056347) (lf 1062934733606715404) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 1098953083654373384) (lf 1892515) (lf 1892515)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 10940039198) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 6715389554328785485864) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 1130533259848810532) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 828743700665794580) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 1135012670153392192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362444841) (lf 7527082325669036064814) (lf 4362444841) (lf 4362444841)) (node (lf 16309182611) (lf 127553751547984) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259766) (lf 8707691956389057855526) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10182981059645083369476) (lf 9298077826646756917264) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 698134917183275016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 7231763262812585050120) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 134148203937872) (lf 3195157) (lf 3195157))) (node (node (lf 1466531) (lf 123158187999296) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 882790748645785614) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 8559928838321111941132) (lf 15906709733) (lf 15906709733)) (lf 3424599))) (node (node (node (lf 1006706695) (lf 13691543628) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 7379508369780556333096) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 137999850078246) (lf 1679563) (lf 1679563)) (node (lf 16040960233) (lf 882787995705966614) (lf 16040960233) (lf 16040960233))) (node (node (lf 17043571204103) (lf 6198817656675055681552) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308920467) (lf 7896107279136445759534) (lf 16308920467) (lf 16308920467)) (node (lf 990909030104334484) (lf 134150821412952) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693418338057388088) (lf 9076861025044543668262) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14429642899) (lf 94569274638376) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 85221278679048) (lf 4362543145) (lf 4362543145)) (node (lf 794719) (lf 738665111585325064) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 1108015258624950360) (lf 3326245) (lf 3326245))) (node (node (lf 8412490009117514285188) (lf 138553498501216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 738675560972320788) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 8707691942095406694412) (lf 7449927719) (lf 7449927719)) (lf 3195235))) (node (node (node (lf 22541129293831) (lf 954849988058832926) (lf 22541129293831) (lf 22541129293831)) (node (lf 130304812884133) (lf 9298059825442386935848) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 138001057972280) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880275) (lf 1153012775078117412) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 9297915697060171284496) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 9298077846437966217268) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 1099008061853302892) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445872513899808129212) (lf 1062950674377670712) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1515671) (lf 116559775957036) (lf 1515671) (lf 1515671)) (node (lf 417835) (lf 1130484879725854732) (lf 417835) (lf 417835)) (node (lf 1585320401323098192) (lf 828737104132898824) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424567)) (node (node (lf 127005875364007) (lf 7895981169550786134046) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 140747891441684) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257833) (lf 140746884317196) (lf 15638257833) (lf 15638257833)) (lf 3342703))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 7527055295275178770462) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 1130504671606538262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 6125057700878335901710) (lf 1925227) (lf 1925227))) (node (node (lf 9740205152083120300038) (lf 783718705078321192) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062952877763674252) (lf 9298113868637915480104) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464516) (lf 1062950677531951160) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389566549) (lf 8707691955289546227748) (lf 8389566549) (lf 8389566549))) (node (node (lf 1140973581) (lf 7379472327789397770256) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 7379562420672666271798) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 140754334613612) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014103650366) (lf 9003056044246666379320) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1515657) (lf 100067235512366) (lf 1515657) (lf 1515657)) (node (lf 1548443) (lf 1130494775330652172) (lf 1548443) (lf 1548443)) (node (lf 876645) (lf 882780299124572168) (lf 876645) (lf 876645)) (lf 3522875))) (node (node (node (lf 1204363) (lf 10939924496) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 7896107270340352737310) (lf 57728185999397) (lf 57728185999397)) (node (lf 1892553) (lf 828752501791981604) (lf 1892553) (lf 1892553)) (node (lf 16980484331) (lf 140747018469390) (lf 16980484331) (lf 16980484331))) (node (node (lf 1138699) (lf 864786796906020910) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 8264961094718503436332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513254010118275088) (lf 1130533261996294212) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1135041811574325428) (lf 1107975676206186532) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3422740499) (lf 7527091316375616405520) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 9298113881832055013440) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 630578720528236552) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 1098986069003272260) (lf 3178761) (lf 3178761))) (node (node (lf 1843359) (lf 105565330604086) (lf 1843359) (lf 1843359)) (node (lf 8389140541) (lf 1130537656284774412) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 1098953083654438920) (lf 1876069) (lf 1876069)) (lf 3457357))) (node (node (node (lf 10000343173) (lf 11678277678) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 7895981175048344272936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852041) (lf 1107975678689460260) (lf 48933703852041) (lf 48933703852041)) (node (lf 9298226494919463764140) (lf 1044916484390387732) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112709673787525) (lf 94567664025616) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369119578441187344) (lf 7379517380278345973806) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 64327403610133) (lf 138004682096720) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913369) (lf 8560172046994641551398) (lf 7986913369) (lf 7986913369))) (node (node (lf 12147925125) (lf 94568603549726) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 698140414741495816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 8781289765007005958152) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 1108013059601662032) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414891845003001860) (lf 123158724870216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 137998239465486) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 6125057699778824273932) (lf 15906676933) (lf 15906676933)) (lf 3473755))) (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (node (lf 3020251173) (lf 7527091329569755938856) (lf 3020251173) (lf 3020251173)) (node (lf 15772246155) (lf 1071947981182058534) (lf 15772246155) (lf 15772246155)) (node (lf 140753462198504) (lf 1107967979624792086) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9961448981879765196806) (lf 7084261372214724771856) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64325255864357) (lf 9298122879135705120814) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 17181925464) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 8707746009480191049784) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 112161460944936) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719529) (lf 1130533257969762312) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321431) (lf 1153011673687425032) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 9076861061328427384936) (lf 3309863) (lf 3309863))) (node (node (lf 88858040197222780681601030) (lf 7084306415907579953182) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575609) (lf 1130511268542185492) (lf 12953575609) (lf 12953575609)) (node (lf 15638257831) (lf 882782498684698636) (lf 15638257831) (lf 15638257831)) (lf 3228009)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 9297942726354516951070) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 137998776336406) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726059) (lf 1153012773601722382) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 783720904101576748) (lf 13490004103) (lf 13490004103)) (node (lf 3154436111) (lf 7379481350381815316524) (lf 3154436111) (lf 3154436111)) (node (lf 8707854107422429315212) (lf 1130537659237564472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576213) (lf 882795692824231972) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5435957263) (lf 7379481334988652527632) (lf 5435957263) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 8265006136212335362102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438565960) (lf 1130538762373087342) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304157438144) (lf 9076897063737167347768) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1269907) (lf 116559910174766) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 1130511268005314572) (lf 1564827) (lf 1564827)) (node (lf 843843) (lf 9002893888271801679880) (lf 843843) (lf 843843)) (lf 3506497))) (node (node (node (lf 1089541) (lf 774698305241579536) (lf 1089541) (lf 1089541)) (node (lf 7046766601) (lf 7896161313535881281566) (lf 7046766601) (lf 7046766601)) (node (lf 1892567) (lf 90170356006948) (lf 1892567) (lf 1892567)) (node (lf 139104127639725) (lf 9076842997451894620174) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 864790095440904244) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 7527172396562072010796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1130537660042870852) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 1153049058962374692) (lf 974935) (lf 974935))) (node (node (lf 14161191059) (lf 7822284257551779889168) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 9298077857433082495048) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 9076428662987640897544) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 9003056050843736145988) (lf 3293449) (lf 3293449))) (node (node (lf 123158188507280) (lf 117659958689846) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953559221) (lf 698140415144149006) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 1153049057083326472) (lf 7047258149) (lf 7047258149)) (lf 3260753))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468488) (lf 7379481348182792060968) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135754527527676485861384) (lf 828753601303609382) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1648378493627318318) (lf 140747421188116) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 918813498284261508) (lf 105562780467216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 7527136368864564609070) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 17181925456) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986683961) (lf 1071947978161913894) (lf 7986683961) (lf 7986683961))) (node (node (lf 1237015) (lf 105563719991326) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 1130494775062216712) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 666607517010395144) (lf 16980386013) (lf 16980386013)) (node (lf 3440927) (lf 1108019656671526992) (lf 3440927) (lf 3440927))) (node (node (lf 125905692598437) (lf 123158993305676) (lf 125905692598437) (lf 125905692598437)) (node (lf 516143) (lf 1130533258372415502) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 9002749775282748817420) (lf 15369543845) (lf 15369543845)) (lf 3408225))) (node (node (node (lf 10134610055) (lf 16912769148) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 7379562412976084877352) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162573) (lf 1107976778201088038) (lf 59928820162573) (lf 59928820162573)) (node (lf 17181802728) (lf 6789149506826970382372) (lf 17181802728) (lf 17181802728))) (node (node (lf 96217938927759) (lf 6346436645261274316816) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740197) (lf 8264961099116549947444) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650899) (lf 1130534363923857512) (lf 16577650899) (lf 16577650899)) (node (lf 141304224719085) (lf 1153029269094957112) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118209782210711) (lf 138549740404776) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 1130537656016338952) (lf 12953526453) (lf 12953526453)) (node (lf 1826975) (lf 747672310840082440) (lf 1826975) (lf 1826975)) (node (lf 3211569) (lf 9076870070726705397868) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120685952352403462) (lf 9297915704756752678942) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17248559293) (lf 1062934734143586324) (lf 17248559293) (lf 17248559293)) (node (lf 2023655) (lf 1062926485121794060) (lf 2023655) (lf 2023655)) (lf 3195245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 7084369466302363254814) (lf 7046766631) (lf 7046766631)) (node (lf 117111747289221) (lf 1130533258909286422) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444023324234301610) (lf 8560117990604973473806) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11342520453) (lf 864785697394393132) (lf 11342520453) (lf 11342520453)) (node (lf 61026049810471) (lf 7084360466799689891884) (lf 61026049810471) (lf 61026049810471)) (node (lf 1958111) (lf 140754334187576) (lf 1958111) (lf 1958111)) (node (lf 139104664461493) (lf 1062939679261327396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5435957257) (lf 6715425569931664982032) (lf 5435957257) (lf 5435957257)) (node (lf 31339772698647) (lf 8265105215404137693238) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 140754334679156) (lf 778315) (lf 778315)) (node (lf 3219847) (lf 1044942872669454404) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399830) (lf 100067638165556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056371) (lf 137998105247756) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 1044909887320621064) (lf 1876131) (lf 1876131)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 819734301515366416) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 9298167906335885885470) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 1044925283906158628) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 738671708118220820) (lf 15906676909) (lf 15906676909))) (node (node (lf 7453250302387237781643) (lf 954868685058244672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461225) (lf 7896125292435443646508) (lf 4362461225) (lf 4362461225)) (node (lf 14295916691) (lf 140754334285892) (lf 14295916691) (lf 14295916691)) (node (lf 135805995245751) (lf 828753596270444582) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1220629) (lf 7822320286348798918672) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 9298122895628379537484) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 6051171642093026263048) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 1153055658179723332) (lf 3162383) (lf 3162383))) (node (node (lf 1351843) (lf 112163071557696) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 747682759824424974) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 7231763265011608305676) (lf 7852564549) (lf 7852564549)) (lf 3424597))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 9297942731852075089960) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 91269867634726) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 7231952421693516349462) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891648401540) (lf 117657408552976) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308936883) (lf 9298023799943902789678) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206549) (lf 138004547862616) (lf 134705007206549) (lf 134705007206549)) (node (lf 7047159865) (lf 1107976775717814310) (lf 7047159865) (lf 7047159865))) (node (node (lf 10256777044239291965446) (lf 117658348077086) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953542185) (lf 1130511267736879112) (lf 35737953542185) (lf 35737953542185)) (node (lf 1135030266232471756) (lf 6789140484234552836104) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227941) (lf 1108013059601662040) (lf 3227941) (lf 3227941))) (node (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 1130537656418992142) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 7231952416195958210572) (lf 7986815079) (lf 7986815079)) (lf 3514795))) (node (node (node (lf 1237127) (lf 819744752982736926) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 7527172394363048755240) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 882806692436803640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 8707610890496253411364) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 7379454313390888255504) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 8265006135112823734324) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577650839) (lf 140754334580840) (lf 16577650839) (lf 16577650839)) (node (lf 9445872513900345131228) (lf 1098979471933440056) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10134659209) (lf 105564659515436) (lf 10134659209) (lf 10134659209)) (node (lf 516157) (lf 140754333794312) (lf 516157) (lf 516157)) (node (lf 1585320401457348696) (lf 1153012773199069192) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277107)) (node (node (lf 100616656707719) (lf 7379472335485979164702) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 1098963531162615828) (lf 614467) (lf 614467)) (node (lf 7047028777) (lf 1062926485121859596) (lf 7047028777) (lf 7047028777)) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 7822284265248361283614) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878649892996) (lf 1130538756467507222) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 68726792429613) (lf 1044913185855504398) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13490069641) (lf 1008900885470511148) (lf 13490069641) (lf 13490069641)) (node (lf 105015105872015) (lf 8264952087519248678956) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395977) (lf 138001863344196) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513980596) (lf 140748494864420) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731940489) (lf 8264952072126085890064) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 7896125303430559924288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 5460866824533992112136) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 140750642348100) (lf 3416479) (lf 3416479))) (node (node (lf 14966579343) (lf 116560312827956) (lf 14966579343) (lf 14966579343)) (node (lf 9224227824150015983770) (lf 1130533258238197772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 1107960283043332104) (lf 1990891) (lf 1990891)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 10603749406) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 7084324435803647606824) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 1071946881670430756) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127590605) (lf 828743701202665492) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743115) (lf 918844286085726280) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020234769) (lf 7822230230848925761582) (lf 3020234769) (lf 3020234769)) (node (lf 1089988771796639890) (lf 138004279394384) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 135805928128694) (lf 9076626837863919976486) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1243039680132456452) (lf 7896161305839299887120) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 9076653869361651925158) (lf 1130480481410842632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 639585919246123016) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 135247849783376) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 138551351017536) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 1130511268139532302) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 9076437672385918910476) (lf 16443580645) (lf 16443580645)) (lf 3490135))) (node (node (node (lf 1543577607) (lf 13690830915) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 7822230227550390878248) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 1044926383417786406) (lf 15772262603) (lf 15772262603)) (node (lf 17248936173) (lf 82469278318614) (lf 17248936173) (lf 17248936173))) (node (node (lf 25840603766799) (lf 6346391609265000529936) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 9298059828740921819182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 138005084799064) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693417238545760312) (lf 1153052357631524902) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10671546503) (lf 95668786282536) (lf 10671546503) (lf 10671546503)) (node (lf 11511056563710617616424) (lf 137997836812296) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510338079) (lf 8560027915313891016712) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 1108019656671527000) (lf 3162407) (lf 3162407))) (node (node (lf 8412526037914533249156) (lf 6346436652957855711262) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 864796144030826654) (lf 1130493676355878932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986798631) (lf 9002839847275296391180) (lf 7986798631) (lf 7986798631)) (lf 3260771))) (node (node (node (lf 9740061023700435124228) (lf 963857187447791646) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 7896125290236420390952) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 101165472350264) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 7231952429390097743908) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745353871) (lf 6420241635954756255760) (lf 11745353871) (lf 11745353871)) (node (lf 103915996881045) (lf 8265096207105371308084) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 1130537662727225452) (lf 5973401685) (lf 5973401685)) (node (lf 9335178535360133824700) (lf 1071957873766629432) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416376969) (lf 117659287601196) (lf 12416376969) (lf 12416376969)) (node (lf 11584834534455200006170) (lf 698140415009931276) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17248821471) (lf 8560117987306438590472) (lf 17248821471) (lf 17248821471)) (lf 3506487)) (node (node (lf 6715398561535624495238) (lf 8264916051025648255006) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336097181701) (lf 140754333892628) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241481) (lf 9003056020057410568204) (lf 15638241481) (lf 15638241481)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 7822203200455068467230) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 1130511268676403222) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 738668409583337486) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205152083120300036) (lf 819747502097350696) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8707709974640019669132) (lf 9298167911833444024360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 1130533261190987832) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389566517) (lf 9076626836764408348708) (lf 8389566517) (lf 8389566517))) (node (node (lf 44531361898509) (lf 7527046280379342618640) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 7527136373262611120182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 1099009161364930670) (lf 6510288981) (lf 6510288981)) (node (lf 17249050849) (lf 9076843020541638803512) (lf 17249050849) (lf 17249050849))) (node (node (lf 101165137297544) (lf 105564793733166) (lf 101165137297544) (lf 101165137297544)) (node (lf 2056381) (lf 828747552983023628) (lf 2056381) (lf 2056381)) (node (lf 942181) (lf 882780299661443080) (lf 942181) (lf 942181)) (lf 3350935))) (node (node (node (lf 1335435) (lf 9664225296) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 8265042151815214858270) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646727) (lf 1130504672546062372) (lf 1646727) (lf 1646727)) (node (lf 15906726093) (lf 1044913185855569934) (lf 15906726093) (lf 15906726093))) (node (node (lf 1006739467) (lf 900815593925050414) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 7527136367765052981292) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513262256791060496) (lf 1071964473856475204) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2023543) (lf 140748494929956) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 7822239221555506102288) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669491) (lf 8265105220901695832128) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827027) (lf 8559919828922833928200) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 1107993268392230980) (lf 3211529) (lf 3211529))) (node (node (lf 1581201) (lf 109963377180726) (lf 1581201) (lf 1581201)) (node (lf 4094074925) (lf 1107970729880502284) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 1107960283043397640) (lf 7315726437) (lf 7315726437)) (lf 3178833))) (node (node (node (lf 11074084997) (lf 11677491246) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 6641611585233067819048) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874249) (lf 1130538757407031332) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 1062930883168305172) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 95667175669776) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474180055056) (lf 7527091332868290822190) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 64327135043605) (lf 138005084799056) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913337) (lf 91265371340838) (lf 7986913337) (lf 7986913337))) (node (node (lf 14295408773) (lf 95668115193886) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 738675560167014408) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 9002650693891923230728) (lf 8389369933) (lf 8389369933)) (node (lf 3293463) (lf 1099008059235991632) (lf 3293463) (lf 3293463))) (node (node (lf 88255274414894044026257412) (lf 138551887888456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 1044920335231418382) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 6789140486433576091660) (lf 15906676901) (lf 15906676901)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 14362001475) (lf 9597689991) (lf 9597689991)) (node (lf 3020251149) (lf 7822239234749645635624) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 1130534359494672422) (lf 1679437) (lf 1679437)) (node (lf 15973843176) (lf 9076843001849941131286) (lf 15973843176) (lf 15973843176))) (node (node (lf 96216999387275) (lf 7526983229984559317008) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864341) (lf 9298167915131978907694) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 1062977065811017832) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711436585663037532) (lf 8781532985775163473976) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14429905047) (lf 116559507521576) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 1071941932593037320) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 6789149491433807593480) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 9076897090125446414440) (lf 3326247) (lf 3326247))) (node (node (lf 88859811120685952419553314) (lf 7822176178857304195102) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197744825) (lf 85222083919892) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 8560172032700990390284) (lf 16577847527) (lf 16577847527)) (lf 3309929)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 57727112241189) (lf 7822230222052832739358) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 1044920335768289302) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943819) (lf 7231952417295469838350) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907717) (lf 810742501865848876) (lf 9731907717) (lf 9731907717)) (node (lf 7449468967) (lf 7527055302971760164908) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097415308) (lf 1107986673805738040) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104664576181) (lf 8560172045895129923620) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140957193) (lf 7527055287578597376016) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424645268) (lf 9298023804341949300790) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 140753461534830) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 1153055657374416952) (lf 3162371) (lf 3162371))) (node (node (lf 1269899) (lf 117659421818926) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 85221547048972) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 9076680864566774104072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881))) (node (node (node (lf 872488965) (lf 783715955024183312) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 8265096195010743402526) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761415) (lf 137999715794980) (lf 1761415) (lf 1761415)) (node (lf 130307900154029) (lf 9076861011850404134926) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 864791194952532022) (lf 13624254603) (lf 13624254603)) (node (lf 3154485289) (lf 7822320301741961707564) (lf 3154485289) (lf 3154485289)) (node (lf 5839167571) (lf 1107993270875504708) (lf 5839167571) (lf 5839167571)) (node (lf 974903) (lf 9076861023945032040484) (lf 974903) (lf 974903))) (node (node (lf 14161207443) (lf 8265006115321614434320) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 7896161336625625464904) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 1152998479547695112) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 9003074065242245660740) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 123157516910646) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 1130485979371716622) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 9076861008551869251592) (lf 7852630117) (lf 7852630117)) (lf 3342673))) (node (node (node (lf 13221601413) (lf 12215148598) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962452104) (lf 7527055300772736909352) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638012101) (lf 1130504672680280102) (lf 15638012101) (lf 15638012101)) (node (lf 1958123) (lf 9076861015148939018260) (lf 1958123) (lf 1958123))) (node (node (lf 7527046280383705464964) (lf 109960827043856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 92487031301390908245950482) (lf 7822284274044454305838) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 127553751547992) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852597337) (lf 1044926379995103270) (lf 7852597337) (lf 7852597337))) (node (node (lf 30238650327059) (lf 109961766567966) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558569) (lf 828747552714588168) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832804045) (lf 9076464691784659927048) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 140753863868496) (lf 3490079) (lf 3490079))) (node (node (lf 99517145063557) (lf 138552156323916) (lf 99517145063557) (lf 99517145063557)) (node (lf 516127) (lf 1071941932995690510) (lf 516127) (lf 516127)) (node (lf 9003074085041038983332) (lf 9076536751577721241612) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 16912449603) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 7527136365566029725736) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 1130538757541249062) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 747687703466000420) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 6420223621556246741008) (lf 11745239183) (lf 11745239183)) (node (lf 99517816152213) (lf 9297978767246163886132) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134423) (lf 1130537662458789992) (lf 14430134423) (lf 14430134423)) (node (lf 141304224719069) (lf 101160975990840) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118209782145159) (lf 95669054717996) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622761) (lf 1107970729612066824) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 9076897092324469669996) (lf 3244337) (lf 3244337))) (node (node (lf 100617059377319) (lf 6420241643651337650206) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248559289) (lf 1130533258775068692) (lf 17248559289) (lf 17248559289)) (node (lf 16577781927) (lf 1107962482066587660) (lf 16577781927) (lf 16577781927)) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 8264961087021922041886) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377182341) (lf 1130534358420930582) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941613) (lf 9076626824669780443150) (lf 1941613) (lf 1941613))) (node (node (lf 13490004101) (lf 900814494413422636) (lf 13490004101) (lf 13490004101)) (node (lf 96218744414351) (lf 7379508371979579588652) (lf 96218744414351) (lf 96218744414351)) (node (lf 1826959) (lf 107762542051396) (lf 1826959) (lf 1826959)) (node (lf 139104664330421) (lf 1071946878650286116) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 79724190736521) (lf 7084360451406527102992) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508519) (lf 7527172407557188288576) (lf 65424767508519) (lf 65424767508519)) (node (lf 778267) (lf 140753998405750) (lf 778267) (lf 778267)) (node (lf 3260675) (lf 1062957271447371844) (lf 3260675) (lf 3260675))) (node (node (lf 10551960982613777399822) (lf 105565196386356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1400987) (lf 1044920335097200652) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 1062924286098538504) (lf 1925351) (lf 1925351)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 864780748316999696) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 6420241649148895789096) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852101) (lf 1130531060825522212) (lf 48933703852101) (lf 48933703852101)) (node (lf 16980484301) (lf 747678907372978196) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 963875884313002048) (lf 1155085) (lf 1155085)) (node (lf 3154452497) (lf 8265060173910305767468) (lf 3154452497) (lf 3154452497)) (node (lf 16309215443) (lf 10402594896) (lf 16309215443) (lf 16309215443)) (node (lf 135805189939383) (lf 828753596807315494) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1243022085866012676) (lf 9298059812248247402512) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135802505322663) (lf 9298167931624653324364) (lf 135802505322663) (lf 135802505322663)) (node (lf 1663131) (lf 6124958618387998687240) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 127550328864848) (lf 3244303) (lf 3244303))) (node (node (lf 1368227) (lf 116561118134336) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 828747553117241358) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 639588118269378572) (lf 7852564517) (lf 7852564517)) (lf 3359063))) (node (node (node (lf 7231862348606289805445) (lf 13423108168) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 6715425583125804515368) (lf 11611234443) (lf 11611234443)) (node (lf 127556839309448) (lf 137999850012710) (lf 127556839309448) (lf 127556839309448)) (node (lf 1958063) (lf 828744800177422358) (lf 1958063) (lf 1958063))) (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 7527172397661583638574) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 130852286480472) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338862825528) (lf 9076843010646034153510) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10671546515) (lf 123155906297886) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 85221278613512) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 7231862342004387381256) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 140753058463832) (lf 3260709) (lf 3260709))) (node (node (lf 6641602578041397330052) (lf 123159664394326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 1107970730014720014) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 828739302619283468) (lf 7047274535) (lf 7047274535)) (lf 3539297))) (node (node (node (lf 1368199) (lf 864780749256523806) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 7822320299542938452008) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 1130511270958104632) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662547) (lf 9002758795676143108132) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911367) (lf 7527028265980833103888) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 9298023803242437673012) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 1071986464089030764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345131196) (lf 1107986671322398776) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416376981) (lf 109962706092076) (lf 12416376981) (lf 12416376981)) (node (lf 499763) (lf 698136016963354636) (lf 499763) (lf 499763)) (node (lf 1585320401457348688) (lf 7231952413996934955016) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565)) (node (node (lf 127005875314855) (lf 7527046288075924013086) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 1130537656821645332) (lf 680003) (lf 680003)) (node (lf 13282128667113555558440) (lf 1098955282677694476) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244399)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 2751766537) (lf 7896071241543333707806) (lf 2751766537) (lf 2751766537)) (node (lf 1026937276696404100) (lf 140754333909014) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 68726792233005) (lf 1071934784022380558) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110512261177481) (lf 1135001675037114412) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746023) (lf 9297969755648862617644) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388905489) (lf 1044942876092203076) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135041812513849524) (lf 1044925280483475492) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 79724123619464) (lf 9297969740255699828752) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 8265060184905422045248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 6789032397843495747592) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 1044942872669519940) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140077751713934) (lf 117659824472116) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 1071941932861472780) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 140746615816200) (lf 1925283) (lf 1925283)) (lf 3375433))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 7379472340983537303592) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166948361) (lf 1130534359360454692) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590573) (lf 9076626827968315326484) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112709673787531) (lf 954873083104755784) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362444817) (lf 8264952088618760306734) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 129752774836304) (lf 1744981) (lf 1744981)) (node (lf 1112522164304265398) (lf 1153022670817132582) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147925139) (lf 9298113855443775946768) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 698136016694919176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 639585919782993928) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 17180590160) (lf 3162391) (lf 3162391))) (node (node (lf 29140078370853) (lf 112163608428616) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 85221681266702) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 1152999579327774732) (lf 15638241477) (lf 15638241477)) (lf 3211609))) (node (node (node (lf 2617319431) (lf 14228414548) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 8264952085320225423400) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 1130531060959739942) (lf 13758980235) (lf 13758980235)) (node (lf 17248936169) (lf 1044917583902015510) (lf 17248936169) (lf 17248936169))) (node (node (lf 81604190059559036492267526) (lf 6420178585559972954128) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 7822338317239982850094) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 135250333057112) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072827) (lf 1153055656166457382) (lf 2072827) (lf 2072827))) (node (node (lf 12282224791) (lf 98967321215016) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719541) (lf 1044920334828765192) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 8707601867903835865096) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 140753863868504) (lf 3211559) (lf 3211559))) (node (node (lf 8412526040113556504708) (lf 6420223629252828135454) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 747682760227078164) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 9076626823570268815372) (lf 16040927463) (lf 16040927463)) (lf 3342691))) (node (node (node (lf 9740205138888510980100) (lf 1134993975838007326) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846771849111306380) (lf 9298077839840896450600) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 138001058037816) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 828752496758816804) (lf 16309182643) (lf 16309182643))) (node (node (lf 6420178585566483398790) (lf 6641602564839673528336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460773) (lf 9298113875234985246772) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348809) (lf 1108015258624950299) (lf 53332287348809) (lf 53332287348809)) (node (lf 210014640652382) (lf 1098979471933505592) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1220745) (lf 123156845821996) (lf 1220745) (lf 1220745)) (node (lf 1564861) (lf 738675560435449868) (lf 1564861) (lf 1564861)) (node (lf 17248821469) (lf 8707691939896383438856) (lf 17248821469) (lf 17248821469)) (lf 3277113)) (node (node (lf 8486322024707362447522) (lf 9297933719155262193694) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943860034904130) (lf 738675561106538518) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241449) (lf 9076842996352382992396) (lf 15638241449) (lf 15638241449)) (lf 3391859))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 7895990176750040891422) (lf 2751782949) (lf 2751782949)) (node (lf 117111747322053) (lf 85222218137622) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040960235) (lf 747675608838094862) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907719) (lf 864783498371137576) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763625100) (lf 6641611587432091074604) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062962225558880396) (lf 1130534360702631992) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852433461) (lf 1153022670682914852) (lf 7852433461) (lf 7852433461))) (node (node (lf 1140973577) (lf 6715398548333900709904) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759956) (lf 7822284278442500816950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 1130537662861443182) (lf 5973385289) (lf 5973385289)) (node (lf 17249050817) (lf 1153049060304551992) (lf 17249050817) (lf 17249050817))) (node (node (lf 253979) (lf 109962840309806) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 1130504670935449612) (lf 1564851) (lf 1564851)) (node (lf 827459) (lf 8560172030501967134728) (lf 827459) (lf 827459)) (lf 3375425))) (node (node (node (lf 1335443) (lf 756694357259911184) (lf 1335443) (lf 1335443)) (node (lf 3825541129) (lf 8265060166213724373022) (lf 3825541129) (lf 3825541129)) (node (lf 15503909065) (lf 882795697320525860) (lf 15503909065) (lf 15503909065)) (node (lf 15906726061) (lf 1098956382189322254) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 954858784151855150) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260750) (lf 7822284272944942678060) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256791027728) (lf 1130534361507938372) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 974963) (lf 9003056033251550101540) (lf 974963) (lf 974963))) (node (node (lf 10134659219) (lf 8264961079325340647440) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 9298167925027583557696) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827019) (lf 8707493781512778776584) (lf 1827019) (lf 1827019)) (node (lf 3227913) (lf 140750642413636) (lf 3227913) (lf 3227913))) (node (node (lf 1843345) (lf 112162400469046) (lf 1843345) (lf 1843345)) (node (lf 8389107765) (lf 1130538755796418572) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 140746615881736) (lf 7852597349) (lf 7852597349)) (lf 3211601))) (node (node (node (lf 13221568645) (lf 12080021539) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 6715398561528040243240) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 140748495478820) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960495) (lf 1107966880113098772) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552835717) (lf 98965710602256) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369129474045837328) (lf 8264961095818015064110) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 102762974726248130400632900) (lf 138005219033168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986815065) (lf 1044926379995037734) (lf 7986815065) (lf 7986815065))) (node (node (lf 14295670933) (lf 98966650126366) (lf 14295670933) (lf 14295670933)) (node (lf 35737953558581) (lf 1130493675550572552) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 9076437670186895654920) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 1108015258624950352) (lf 3359007) (lf 3359007))) (node (node (lf 99517413531813) (lf 116561923440716) (lf 99517413531813) (lf 99517413531813)) (node (lf 516151) (lf 1130531059349127182) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 738667310071709708) (lf 16443547845) (lf 16443547845)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (node (lf 7315234859) (lf 7896026211044618059816) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162629) (lf 1098969578946330662) (lf 59928820162629) (lf 59928820162629)) (node (lf 17181819116) (lf 9076861016248450646038) (lf 17181819116) (lf 17181819116))) (node (node (lf 9731956875) (lf 7822131135164449013776) (lf 9731956875) (lf 9731956875)) (node (lf 64324987297813) (lf 7379517383576880857140) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856315822162) (lf 1130533264412213352) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1711436585662906428) (lf 9002893914660080746552) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 118209782145171) (lf 117659019165736) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639145) (lf 1130534357481406472) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 7231871349203642138632) (lf 1827031) (lf 1827031)) (node (lf 3391789) (lf 1153055660595642472) (lf 3391789) (lf 3391789))) (node (node (lf 88859811084653856798556166) (lf 7895963155152276619294) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248559295) (lf 1044920335634071572) (lf 17248559295) (lf 17248559295)) (node (lf 1958119) (lf 76971720179724) (lf 1958119) (lf 1958119)) (lf 3342697)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 8264952079822667284510) (lf 3825541159) (lf 3825541159)) (node (lf 117111478853765) (lf 1130531059885998102) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943787) (lf 828740402130911246) (lf 16040943787) (lf 16040943787))) (node (node (lf 92918464454789) (lf 810742495423397932) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449600047) (lf 7822203208151649861676) (lf 7449600047) (lf 7449600047)) (node (lf 1958091) (lf 1130538758749208632) (lf 1958091) (lf 1958091)) (node (lf 134706483601589) (lf 90165859713060) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 44531361882121) (lf 7822203192758487072784) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 7896107283534492270646) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 1130538762775740532) (lf 761939) (lf 761939)) (node (lf 3187075) (lf 1153056756886061112) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 123156980039726) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 137998105182220) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1153029265873731592) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 810737552788455440) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335525) (lf 9298113863140357341214) (lf 101716168335525) (lf 101716168335525)) (node (lf 1892487) (lf 90170356072484) (lf 1892487) (lf 1892487)) (node (lf 16980484325) (lf 1153052356020912142) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 900819991971561526) (lf 11476787339) (lf 11476787339)) (node (lf 4362461229) (lf 9298059827641410191404) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 1130538759554515012) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 1153055656032239652) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 9298023783451228373008) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 9298113886230101524552) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 5460875831733246869512) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 9076861041537218084932) (lf 3195149) (lf 3195149))) (node (node (lf 319523) (lf 138550679928886) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 738675560569667598) (lf 16980123837) (lf 16980123837)) (node (lf 7315693637) (lf 1153055654153191432) (lf 7315693637) (lf 7315693637)) (lf 3375445))) (node (node (node (lf 11074183301) (lf 12885426211) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 7822203205952626606120) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 882796796832153638) (lf 13490495625) (lf 13490495625)) (node (lf 16040943791) (lf 1153055654958497812) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828891648401546) (lf 112159850332176) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282405043) (lf 7896071250339426730030) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 138004279394392) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852597305) (lf 1071947978161979430) (lf 7852597305) (lf 7852597305))) (node (node (lf 47832447049751) (lf 112160789856286) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 1130504670667014152) (lf 4362543159) (lf 4362543159)) (node (lf 16980353237) (lf 675614716265152520) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 1062977062656868440) (lf 3178789) (lf 3178789))) (node (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575607) (lf 1130534357884059662) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 1153011673955860492) (lf 1892455) (lf 1892455)) (lf 3473761))) (node (node (node (lf 1171591) (lf 756694358199435294) (lf 1171591) (lf 1171591)) (node (lf 59926403915789) (lf 7822284270745919422504) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 140748629696550) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986913395) (lf 747687704002871332) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 6715371526736136437776) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573477) (lf 7379562419573154644020) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577716439) (lf 1108013062084804712) (lf 16577716439) (lf 16577716439)) (node (lf 141304224719037) (lf 1044936275599687736) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7896026205551422750854) (lf 98967589650476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526441) (lf 1130538755527983112) (lf 12953526441) (lf 12953526441)) (node (lf 12986944728738600517712) (lf 8707610875103090622472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309873) (lf 1153056760375722092) (lf 3309873) (lf 3309873))) (node (node (lf 96218610196615) (lf 6715389548831227346974) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 1071941933398343700) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892519) (lf 140746884251660) (lf 1892519) (lf 1892519)) (lf 3309933)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 7379562407478526738462) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026937276964864197) (lf 1130537656955863062) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 68726792478797) (lf 882783597659455502) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 110512261111941) (lf 900814488306475052) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384971431) (lf 7527082324569524437036) (lf 131403384971431) (lf 131403384971431)) (node (lf 1958031) (lf 138001863278660) (lf 1958031) (lf 1958031)) (node (lf 134705544077493) (lf 1098968476817162276) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731956877) (lf 7379508356586416799760) (lf 9731956877) (lf 9731956877)) (node (lf 65424767508503) (lf 7822320312737077985344) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 140754334695542) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 1098986069003206724) (lf 3293443) (lf 3293443))) (node (node (lf 10671546511) (lf 109963242962996) (lf 10671546511) (lf 10671546511)) (node (lf 2056363) (lf 1130531059214909452) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 1071931485487497224) (lf 1990887) (lf 1990887)) (lf 3260741))) (node (node (node (lf 2483134469) (lf 1134996725959720976) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160359) (lf 6641602578033813061672) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 1062939682415673380) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484269) (lf 7231952420594004721684) (lf 16980484269) (lf 16980484269))) (node (node (lf 42334217707533) (lf 1008911880586788928) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362461201) (lf 9298077842039919706156) (lf 4362461201) (lf 4362461201)) (node (lf 14430134419) (lf 16845045840) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259798) (lf 8560118003799113007142) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1243039680132456466) (lf 7896125277042280857616) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 135801968320663) (lf 9298167936022699835476) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 6789041405042750504968) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178773) (lf 129749620555856) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 117660629778496) (lf 1400995) (lf 1400995)) (node (lf 1135012671898681516) (lf 1130504671069667342) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6778560549) (lf 639588118806249484) (lf 6778560549) (lf 6778560549)) (lf 3408215))) (node (node (node (lf 1105927) (lf 13422362691) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 7084360464600666636328) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 91269867700262) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 9076626829067826954262) (lf 16040943791) (lf 16040943791))) (node (node (lf 17043571204107) (lf 138548129792016) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308953267) (lf 7822320302841473335342) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 138004682096728) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693418338862694456) (lf 1153049059096592422) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12282159251) (lf 138549069316126) (lf 12282159251) (lf 12282159251)) (node (lf 3825639465) (lf 137997836746760) (lf 3825639465) (lf 3825639465)) (node (lf 6510338135) (lf 738665111048454152) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 1099008059235991640) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113757855906) (lf 138552827412566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 140747891392526) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 828739303156154380) (lf 7986864231) (lf 7986864231)) (lf 3162467))) (node (node (node (lf 1122313) (lf 918821190502998046) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 7896107275837910876200) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 101165472284728) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662515) (lf 9076545771971115532324) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671480967) (lf 7822176171160722800656) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 7527172400960118521908) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 1130534364192292972) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345000124) (lf 1044936275599753272) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237129) (lf 112161729380396) (lf 1237129) (lf 1237129)) (node (lf 516147) (lf 698139315498287116) (lf 516147) (lf 516147)) (node (lf 1585320401457315920) (lf 828737103596027912) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359031)) (node (node (lf 100617059360903) (lf 7822194193255813709854) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 1107970730417373204) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 1107962482066653196) (lf 15638257865) (lf 15638257865)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 8265006123018195828766) (lf 7046766629) (lf 7046766629)) (node (lf 1026937276964839556) (lf 747687708499165220) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13429720636300764741676) (lf 1098956382189256718) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13490266249) (lf 810743601377476654) (lf 13490266249) (lf 13490266249)) (node (lf 131403384938639) (lf 7379517379178834346028) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 1130531062973005892) (lf 53331750395921) (lf 53331750395921)) (node (lf 1103514964915290292) (lf 1062939679261392932) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1204243) (lf 7084369458605781860368) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 9298077853035035983936) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810635) (lf 7231754255613330292744) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 1062957271447437380) (lf 3547567) (lf 3547567))) (node (node (lf 1302673) (lf 123157382692916) (lf 1302673) (lf 1302673)) (node (lf 4362575925) (lf 1130534357749841932) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 1044909887320686600) (lf 1990819) (lf 1990819)) (lf 3457353))) (node (node (node (lf 4630814725) (lf 11544059948) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 7527046293573482151976) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 1098968479434702884) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 882786896194338836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 86871082516496) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362412049) (lf 9297969756748374245422) (lf 4362412049) (lf 4362412049)) (node (lf 64327403610181) (lf 138004547862608) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805122822326) (lf 882796791798988838) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14295408787) (lf 9298122862643030704144) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 1130481580922486792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 8559928836122088685576) (lf 8389402717) (lf 8389402717)) (node (lf 3211543) (lf 1062977062656868432) (lf 3211543) (lf 3211543))) (node (node (lf 88253503491431971867082756) (lf 116561655005256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 137998239399950) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 666609716033650700) (lf 15638241445) (lf 15638241445)) (lf 3359067))) (node (node (node (lf 1543626759) (lf 14227767363) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 9297969753449839362088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 1062940781927301158) (lf 1925323) (lf 1925323)) (node (lf 17248919785) (lf 1107967979624726550) (lf 17248919785) (lf 17248919785))) (node (node (lf 9961448974183116652550) (lf 6641539514444890226704) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579237) (lf 8265060175009817395246) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 138005219033176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 882806687403638840) (lf 2056435) (lf 2056435))) (node (node (lf 14429708439) (lf 105564391079976) (lf 14429708439) (lf 14429708439)) (node (lf 101717107974313) (lf 1130531058946473992) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376054815) (lf 9002749773083725561864) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 140753998102616) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 6641584558137745408030) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 1130504671472320532) (lf 4362592313) (lf 4362592313)) (node (lf 16577798375) (lf 1153022669072302092) (lf 16577798375) (lf 16577798375)) (lf 3178857))) (node (node (node (lf 79791760605864921497911300) (lf 774711505823563816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877763674276) (lf 7896161319033439420456) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 1044936279022436408) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 828752497295687716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 6715389541134645952528) (lf 1187857) (lf 1187857)) (node (lf 134702859460757) (lf 8265105214304626065460) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288983) (lf 1108015261108060268) (lf 6510288983) (lf 6510288983)) (node (lf 210014640652350) (lf 1107986671322464312) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1515669) (lf 138550008840236) (lf 1515669) (lf 1515669)) (node (lf 1548467) (lf 1130493675819008012) (lf 1548467) (lf 1548467)) (node (lf 140752589668572) (lf 9076626821371245559816) (lf 140752589668572) (lf 140752589668572)) (lf 3359035)) (node (node (lf 8486285992611741450374) (lf 6715398556030482104350) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 747682760361295894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638012073) (lf 9076861010750892507148) (lf 15638012073) (lf 15638012073)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p35578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134e0d781e90bb2197474a40119d1e17840da80111cfa3fcc11b8e510402016c187832b01063a6439184e5100a1cf40a8812102fe38ca008c1b50022134c7db460384b60e6a269ce8f0bc230b436586d11d323a5c2dd86731f32168412d845f0c250bfe8148792851f00cc84c41538066100c84c84bd1d2e16ec35f4011861e3a3c0da85e10d961b4474d8e991d2e0cdc19883350b7619cc72885a100b6020c392872d0e46201c3c288050fb21e4c3fc873d0022162c0a9815109c642bc21880332159054e3398c2d1856048471984d3024a13ac27785370c220e6c17f86ef0d35049633986b68023180c74c8e970ce616ec74d85e1185a30ac35b84e309d613bc0a98151001e048409281231c66134c29b860d1d2a00442c686710ffa203440d864b051e158438044d389a642c63768698a15f178427184fb0862100c856c44d1d1142ae0d785db063207a2854c5e31fe5429e8538e94a06706bc18990330105429e32e8e9aa14b0a2c0f350a3824238ca850c5270905427e3fc864aa13b0a340f3509b8b361a6284cc3f10b6612fc2015097889e407284ac4af09e9424e33985c70b4142462608402a11f016c0a88005010142360198080a11701248225073863241ca844c031005a371a843c7c70e5542162f5834180d210c219fc33f070e0d02841c041022a4142840c5bb0c0141fe02f80a5002540360d6900ca0fb1a64169869ca0e706bc839507b8ebe1ffc39a5079835e085483bc1e720eb40c404050738baa018c0f45071835e048418981e902a21d84186c7f70e850c26186837f061141be0c38559079a1c047bd81929f5b01d47d64a9d82be15a427a46a38d462bd41d48a928d470e8c1cf83a115391a7635185910d3941b63428687164541ae2e581dca0d304c40145067899a14da832c0a90191418e339869aa0c319cc2e3869a84070f5c1ec8202a0bf0f5419c505d8b3e00a282bd05720be417479a505fa0ae3bba82ec6d11e81416e05b89caa0b31e143f341c1835a00dc13781c0a0af415c79c86cf1dd9415e36986cd1de541563398f98a0a702a407e505181520332827c6dd0e151afe339869e8d771aec2cb86bea09b06d4825c5ed040541261e88fbc9007151c2a4841e8f1f20843c1c37b0f1e1e0a18ec31d103a1de64018778a08f09fc14382550195411605480caa08706340655041896219fa81fc1b704aa00a281ec31503d140ee01085a09eb73d6c36786cd1dfd3d6e78586d31eb540e6167839aa06f1b143618ef6a06b06d42f485a0a06707a4818c78d0e4540be032900aa05b04440898d2a923340b448e8683123140b63428687127940ae03f87518ea240a640387248edb1ffc3b650278bea079c812c78d0fbd408e4028768a043094c1504bf599160b845fa501f898e203c3d9c8030f654076023841ca037168436f86790a6d202e009874f100a1c320e2c1ad1f4e071238dc80b0e361f2c2b94801901e1b5c38ec71d10011b9629f86e4a0330fc420050178a4614d42425015862a2982809c1ad0381403e36f900ea0230fc42d484370801403e33a8536a01b0b842d5803b0385402e12980af01f9402634a86f681a7057c2b4819c819f033c00b80d2a00f15342038484a00b1a4434585a08dfb1aac37e45118752187437444778fa21f4c3c5447188e2144423b50038a76140c2b7474b89d21ee43a546f98aa21be2800c6dd0dee1be433985c10b413ffe0d980450b920bdc11d81da9ffb014420c471380261c4c3884ffb8aea3fe63818ff7902e1f227fac5bd082d3fce0da8329046e08027f8c5ab03813fbe26584cf0a6d3fb62b681aa9fd702bc14a80fc9fd30b5c1cd4fe78a9a1222769ced31d9a1b2c76a4ed38da61b247694fe5859e0cea712ce251dda3bbc3638ef49c4b389479a86cb1e85389636986c91e75384e7098e2b1c521b4c70a4e139c2638943648e109c271b2c3638e128efb1fdc3be4fe38366014c0144fe1895e14da7efc2ef05fa0e6a7eec5c308fa105a7edc5c308fa107a7ecc41b083a3f5e2a685369fab201c39c47f1900a1fc25e7c3ab03552f365e78bcd0a6d3f4e2e5805308351e663e387989f53201c3a847598ce61af2094c12907351c6638c87588167063405947479f521d1a7e8c5491f9f11642424fcd839200a27e5c02302dd3f067e087469f93191415347218e8e1c847e3c7c90ae93f160da82029f8703ec1534fc190321f227dfc13f028a00a27dec253054d3eee2a684d89f733eac2ba4fb7836a17bc1014fb58f2a1cc63ff87308e771fdc39d47ed8ffe1fb27d9c6730d313ec636e86f89f5f201c3c94fad8bde08023dac8190f691d9e40687669f573e043e54fa9903220223ddc7d30f751ee638e87b89f4f1e643e387569f4b0eb47c94fa38f26201c3f04fa187820f2c5644f9f8d0a0e9c37347758eea200c4074f9d84a60a8a7cdc58f0d713e662f286b89f2f205c4044f95836e06e41cd4f9384a60a0a7c8c6dd076a190437d4f8f9f0e0f827c6c1c7076209f27c5c2cf1f13094c1d8839a9f0f3e043c447d78b8e10723c6c8050eb51c7e38f878c8e1f1c3c3eb858c9f0b049c0144f83895e136a7c0c80d10153dfe3c38f7d90321d1a7bdc81f0e9b1f4c3a648179032205a7bcc3b104fd3dde40b88190f0d3dd60c3855b077e064a2bcc45b090515de2bc850d0aed3dce30983950a6d) (ReplayFast.packedGroup 6 0x41c2308c54d09b5134e14690b682a739f474790c51d1e39f48568e910b763a6c0a98e6d1d221784008843321ae01a421884f31ca2018c30082051cfa1844269865d219641d2873c051083a106c26890e0a1af355c86b80111d2243962de8e89087a3a3a86bc1531d2217840088433048618027fdc5591ff5138686b8dc682a700442198e910bc239f427081531cf9438e268818482a7355c74790ad1d1e3a44008843d1d1210cc6158c2d0bc201d4218856709d643142de81b502a6424c30486250a6e133c7fa50cb8cba197c86547eb900e1faa870c4590a6d437e06f8733900a1cca86ec26d0b5e11b43fe50db8c560b0a39ec1af0e791fe632587650f0a1fe27ecc5bd1d12168c7ec803d08091dfe40c877f06f5429e2c6800f801e0542394c7430fee1ca2008ce91002201bc70280691aae01d473680570422041c042872b0f8e1d8c85285d9214d43660d781070516021481881e2a1ab0484260803d0271434e1d8830aa1973a543028e92a14b06bc10890a4a19315942bf4fd98b7a16ec8658e8880233a440088d57030605dc2f084511d1e3f6430085bb21913f667288e8f0bc21144218809302fa08e473680631cfa1844102856709c611446168c2b1c66432486990710b763a642c0858b0bb213ac0418e951d12123c7ec50d3840a08e473680630bb641c2864ce7d218b1b4474b50b9836a3eb284fc099124141d63b28e950f0a1764146909e89c308e430085bb1d2e1b4474744dd89ba1474270502982f63942811c5a104b6193c153473d83ce0b14315d0230eb516262f1823908a64312041c03d0982048420181510f2201e6402873c80233a44008808300f21624102862a8b1341e42c485810e7239b402e90b901011ce611b862ba18e40a2041ce7d044e41d403c8c2d1856020c02e80591cda38140da80a9092a124486b9028810701e40418e5120f216042c180ff01021cb43c287f9020e38140cb9053092e0a243258e94810701e4747907900b60204392872b100e1f1c3c987390ec618ac7368083215b1b2c74c462b8b1216042c3c31303d1020e0838e0520f2178403c85a30b0e03fc6168c2b036a020c74485af0b663a4c74b86730b4242b471984c102420ffc09c846505ba033c315869aa15b041c70280ff009242b43169064a187013486950bb88b2126281ec1af207941e686c90888c230c5418986111d3141de02e85db20f101e603c9075821a371a3fec6050c3d01e63fe807921751006090815080f3178c0da87fd040a08041878079044e041c73e8e051fe60cac0548e511d323a3c20084e50f22201439e8151023e048486480288ffb1ff474c85e120ea017402d8e6d1ca23fcc73e86cb1d1d3e160248f84a0eb1ff474c90c31cda41dc84490db1ca241d42ed81af03d20c540bc8e7ca0ef435486c87fd1d32430c73685db035e03fc86e8e51032e414c1449076a1bb436486dc5db035e0c6483a81e8a18704346e390c321b317846168c2b005600cc0178e891c6616f4226841b083a11fc23d8431099a4332861d0d5021a371c0da8c2d185602a4248849521ae3a240408725100e430c74750d78b7a0134226841b083a11fc01484b30a6d43560838e04880302a42f08e8f08023a24026844d005210c424a84b709e9434e240841a8107020c86350d1821a371c019802f1d1238cc24090aca19f11fc23d85368ffb177c6168c2b020e04347028dc70ffa00cc0178e891c661134856843108fe11ec24a90c189d614da3fed0c11cda01743fe8080a19b159c29b50cb898a3a5a864c0491c6543062ef81b51d1e430410090c7066e3a24728803300b60204392880721871e4c20050c19d1e03fc6168c2b020e04347028dc701063a2401984010f26201c392808100b6394419b84f30d75100601983f1021a371c200840308ca13048568e32810716f42268082a15b012407f8107208a38120cdc0490195020e05481b5009a106c20e802908fe11ec25985370ace066c82981ed0d7500467488011010642ec04182050b46178c300844d20533a242d790ad1d25020e856808286630cc419a839a8107168c2c485811d2616b42d78e971d12431c74790c11d32020c02e90c31cd9020e041872b0f8e1d8c86190291cd9430e11b86cb1cf943062f0844d0862159c6168c2b0ce613cc2758e5100b6020c39587c70ec6054c73681e921630c3c35c41538ce606d4849845f0c9a14dc33384cf216100467488011215a054a85fc1b50401054e85d81531d3208148638e891d1e178474981b50402089c1878e7d1fe6394427290c282a708148638e8900663a3c85f8e6d00ba085473e90c102a542fe2f08205036a42fc10050c78bc21134862c5bd0c01430e02d83f1006601f43928723100e20143c9873d2132100420181511d2e11b425e84c1023e371c719804905f2052285fc32b217d430617f807ca17f089c73e50bd8006037a85dc2111cd942e639587c70ec640a285bce95092e381281ec5db207902160418001010942d61958200a1670fc4019840280233a448568010a15f19cc3758698a15b197c74d40119d220044736805d01061ff639587c70ec61ff2814c1e70ce319c41468e948ffb01740d78e9b0cba3a542ec909c82a70fc40a946ef83d2078c2ec86711d29054e0198403213213040a98e9705f238ca338c49705163812308c4f31ca1)) (q (ReplayFast.packedGroup 6 0x4026030828b0baa079a7f8c5a90be93dce2f384309d2f11a48084e918b86106a73ec461005139c606f907b03cd2066114820f1ce120362f481fe80271cec00948078bde10c2402c5e108611ffe22790268ff7084486c47f7842a40ca3eec5d51d211f6e2d28e968fa71b847b9474380b21d0a3e8c05d21491f1e36090368f8b06b47f847c38dba402237ec55d0df906460c38190832b061c0ca41bf835a06fa0e1c1ad03850ff61f883fc87ff0fc41ff440587e210120c9c187032507ae0d781ea83c706bc0f141e7835e079a0f2c1af03c91f0621d8e7c8ee71f4c3b947858fa61f42396c7850e591c5e3e387168e8b1f1c3a247a38ff61e8a3cfc7fb0f3d1dc6406877086f720341bd47a1901a1e823c0c8190f011dde40c87768e2b1fdc38a47a98ffe1ea2166c80705991cbe403872e8e1b2014386458d8fba16323dfc7db0b1914663e185188f031efc28c47738f8a14623b8c7c10a310dee3c0837a859b1dc416647158ee60b32009c71500251c3638680128e2f1c5c0094203836a080a82cc1b320d5410636f9040838316c40e040d38312034a37cc6dd0df14036111900c9fd701b47f54131831604c233fc6df0cfd097e0db825e83ff06d40ff41fd836a07f20eec1b303b9076e0d981da83af06cc0eb41d9836607620fdc1b503f5184e37086128def1b7437b46f58dba1bd2379c6dd0de50b6e0dc82da83ab06cc0ea419d8312067237dc6dd0df51d062f58740a09701c48544fb780ea3eda7c8c5511f211d661c783890675192e0aa80288b07160c325432d846a134a143c32d0eb10a061408381050d40a628f8498a04f011c2e390970836133c26590e09fe719543324fd98caa19a273ec03d1cf93a461098e909f5b170c8614f8b87aa3e2a74cc067046a138274bc2290be9161e10b85869d2b1174244432386460e6a749c45909113a460d7828d204d3a3e81285f49c0b38140c1800889c306d427047b1901a1ec2744c5c7215e1bac25e906105ba04e273ec3f10b524242736d00f0a6e04b425d4e5180460522719c12b0a6d355e268906688070fc420147f5891e14da0f4c1af03d1161e0d785d50b0d1f9e080807e8ecb01c40da8337209500462e090ae8013355c7478e050022381474780090be2091c0048e330eca17bc00486cd1d2e1e4e33986b88ecb39f4004475b80b63944394840089a706d43c940118fea0024223822b1d1239b42ea84d30eca1d6c3c288050fce0042269c0090baa06bc11581e70e86134a744c009036a3eb473ec32b1c65394601780809c671b1c74c4e0580123a3c3698e7c9b8f03cc0144c2d836a19540ff4c2b835e42723fac05d0fea06d473647f580ba016c7368e510f270ca47d647438baa4292388c0ad0a6d19c62d485d10be913862f690b4864b19cc2f686b682a7416439640118e46020404290d11d2616942fa400982a613846ab9029002210cc0a984e11aae3a441208e8f0bc2420474b80090d863a62004c0110866054c2708d5700d23a4412081811c66048400480630bc218042c8843109c60c9485881508b130b7486a43259d221784008843309c2355c034843109d6054c12081811c66048400480630296431c744803d0c0216e474983f10b2616440d78c2b0e7e201c3c987111fb2004c23680a30d72371c192804120d113860048211001201740d78e910bc2004421984e11ca201cc3a0843120f23a642b384ed1d1e176c21e8e890ce21d0c3ec81e689c31624187800900ba3a440088433185a30ac18c8e991d1e10f474485bd09c20054037841d083638142a6810705161fd435d84ef89de43023fac47b08f2371c8448e930fe701ec136872b8e560b0c3e3876e89c33a44008858900120c6474c8e8f087a3a242de830f00ba06bc2f08433185a30ac21890790ace13ac8738e33024219c43a1807b0e4a1cac40387c70e221d8c0f3858b0bb2004c74a80a3092e123c70286b920fe167c27047439d2216f40088433185a30ac3a146718ce200223ecc75b100a1cd6391807a8b13004474890e5001201740d78e910bc200442198c2d1856162474c85db03d21d6c40287231d1e10f474487351ca201cc21890790ace13b403d8743820e04347028dc70922013429b873988fe106a39ac011087a3a2400481af00ba176c0f487610fee1d0c3ad88050e4610cc6168c2b09ca0544002812100f638cc083810d00a238146e3841d083611ec26884cd0ddf125429b4589802210cc74885e1001201740d787411ca23a3c21e8e890b1201bc702828b03c61d6c3af8761100a1ffc3fb87230e6a1d0c39c4589802210cc74885e10e82394400481af0b121d0c3fb87610ddd1d0603984f308611ce6008843d1d12002402e858900de3814083828b217a01ea2c4ce910bc200442198c2d185610c4271856709d6054487390a28403041c03d4009801239b2007c64b0b1a1fcc40387d8801341c46ab81531d2217840088433046e420474b8075036a08041958e990cde0c3c0ff82890862138c7f98e510b12180439c8e890caa16e41f88e951d26175c302864b0fe61fd440387ff0fb21d042c68009001d41c603a8e910bc2054c7f98e5100b60044219823721023a5c0da820106563a64337830f03fe0a2421884e3218e180439c8e890caa16e41f88e951d26175c302864b0fe61fd440387ff0fb21d048534e9b80c6) (q (ReplayFast.packedGroup 6 0x36b471680590522041c0018f0904e20b143c68733014e3b642f1823701be028c0528dff00ea42e40ff8327054e094c16f804901a211947a3913f00fe1d9e25185858f521c9a16fce2d00063c2408f8dad1ed60b143c680a71db208dc3998059020e0a4406f80a51bfe42e4193830f0bc601d40ff904b1cce06d403c827122563934090807b0e4a3ebc0a884e3100a10cc22690e71e5e3d64025830d0b6e3ab2162c0031e1209c408f8dad020e0164895873484e3047c6d6802b006200bc7568e4d01c308f42df800b85ea076a001c11f1b5a041c8958f6b0016000c7ac80e10e4602142218f4681c3047c6d681070522016486f40a78bb21f42006c2e32291002e7b58cfd22560a4408f8dad020e44d402c914d0e4a1c8c393876d0e66038406f800d0016029c7d482c3058a0e841ef85610e02206c40f876706f61d3413882df0326070c1888585059944d608f8dad020e3dac1488059225600b40529135229b047c03d8daca29716dc80c51498b6a070a8a3c2e114b145162db9066a287051c183445b88b6184a8a0c2cf067944fe08f8dad0872431c797513b8bc21134840513180fe44b681881e6a257047c6d6912b22623d8c89f913b1bfe012c896513f8866081408f8dad0422087476c8ead0bc644f62df8600a27744c47b1802b023e36b41088227043a043476c8f091d5a412c0298e671e5e016c03e87270f523d1c89cc11f1b5a043489bc469094544d686f8722a267113420d5131823e08ac6d6512f8bde07fa895c11f1b5a44ac896c21d1d5944ae08f8dad2256084476c512b840a047c6d68d0119fe08ac7b18075223944a62348487147d3e8e80c8fa30be9449e01b82692025449601e82e10385447e031831303d144162e481da94c30b3c1ea833c8fff146c27a411fa23e01a408f91050ffe2982890c3b11f25298633285e71ec619947f9849703fe38b45308ed8823f441408f8ead222716fc228910d8bc218023ffd105023e3ab40228f591a0233fc21991091ec616fc83481db0ace3d1c21a8f2f1fa610743ff854d2217051c7c15109a2563d62883c1590261441608f8ead047e3d8c7ac823b220d2986109828b149522062df81d89017448c7ac47179f521f842fa411f823e046438b910c8ec312bc8664717823e046c716805f035a06ec08f8dff050200dc13480a502fa3934090809903063c2410d82e11102202a2c3c79b0e32070a186c4c10805047e0bb8e670e2e37fc020811f1c5a017c03491091ec6114484e880501423b64271820504820a2c784831303c61d8418684012225047e38b8dff0082019408f80a114c23b64219844f08a23cbc7b182130b0d298603287171bfe010408f80a9036a17bc85c802903fe0f5416a818306791d562f88664823f027c7ac87171bfe44140328041040a02a47338d0119fe0d1436986d11ec63db411c8ed9067e018c18987550ec20c3440284e3092a05443ff811f1e5e00a489388ae8eab078c146910a8e2f399c7ac87171c5a449489491210eaa08ec118823f1e123b6419f8f6314c244ae2208f468eab44848948205016a3ab4140803704d2240c8938f2f220a011c0be83451d5a393409082e111fa06fc18487550b8e1cec20e84bd027144a603280b50142011c0228f2f1d5a0a041349127147a086c8825127886a3d1a892c7171c5a019405a809f2242113c2288f2f1ec63d1c243846911ea199410990f91db1448e3668f6ca24304447a347178e2e447e7ac91050da611447b1511d8bc616fc88dd0bf03fe076c7c581d89057172c0ed4717a226060c01a8e670242040c052805f1e1220ac75680450e2e446603480a08e2f3c247338205046208fc76c833f1ec60c4c2ea8716905700d405a81bb035a086c13482e1050220ac405c80b037d445e2e581d8a22b00f41f8812100264352889c17d1c99444602384530141299e1a2833f0626299a887c03f0b5617d43f08faf1f524064809846504c2420a886c1771ccd442e24b8f6a8b0f17547f887e10fbe3ebc3c68f590f8239340c081731e12161c73351099eb2060c883c6d31e1140962ea9024a20b060c78451038baa08640f3448d8be23fcc7db4487890e147c24643ff807a0ffa880c5ef01da07fa87fc6390cc943f614f90fb8bd23f1287cc29f101940de81b8e96a1ef0f5c19e50f5897219ec09850f38f9215ca86bc60b21ad43c62b987710f9543be1678302a1db17b40ff50eb90361c0a874c25b0b41439e153838f04b200a409882038a4a14b424c40e384064362070c0e3000e0382872c1310051438626a841ea1b315ac0ce460f8c1e435e055825e9f6b16bc052803904da02e47da9018a1a317541098e70a197119c80850c5a0ea128a1ffc4c107fd430e22c84828b0f018c2c350c18a8e1362812d025201142f632a8666a16f05040984e9780723a5a85ac5b3080542c62b583d7033942be14581e6a15b011c854c5bd083539c61458e70a14f177c30050a58932428e22c80ad0195427e2609032a13b08e403380a0a123177c0925089836a00a283fc2d50261206640c8e81042639aa83dc581203141e62f48c2ca0eb1ea43ca4a618626085c84f8a60a0e3170c749506b89aa1f5a834c069100920ce22e80b28e2f06bc41981e90e2e1d8a833c469203140de7d18ff0a04b40947f850339fe216a401e87e11f5e100a813c4610931) (ReplayFast.packedGroup 6 0x46fe2e481dca37b07bc12142a986ce07cc12142a585520e2415251bb81da458e32a82a68a2314f48b1851095cf0d541a78ae6a3731d6415151b78d0a1a1c59751b58a7e3e7a8d9c4b7026146c61d78fb0a35f147427a51ad80da07ea8d5c741100e0cea8d4c1650679469e1e685610e05469623080b2a34717140ec51a185f21a6a8cfc6ad05961e3c380519d8cf212ea7e4c0d51f91466e2e281d6a33307b41514fdf8ab23f7a8cbc5450a2146560f780288f671954076849889931ecc264519388c2039c059519183ee417a8c7c633231b189c2d051758aba45d28c5c3c10e011a261d386890dcd45961da9164a313030405d8028a30f149c24451858b8610728c1c6a502960cfa8c0c56120d145fe2968488a2fb077c18d42e9874e0ba437351658a9645928bdc5c7083507f62f481fca2f312cc09851658e0a45928bbcf810dcd45d63558700a2e717140ed51718c2a1ba28b7c1c7060945b67cf8996a2d710ac2d0516980da00a28b3c0890499459631b8fb0a2c7204c3c2856ea2c341a4341881b1f021b928afc639018a0a0a8aec4ff0aed456e1e687010eeb3dec0ca42e98eea0ba28acc81b22af3e047cf51558616454e1c7827ea2a30e2413f50f98a861a0c3734f259f2e1b9a36bc6d70e3a207227cc3f909f23c9285ac3d1054d423e25684e6a0d71ac43805069878e3f7e35687009ec7178c0fe47bb8f76207a408c5c903ad11ce40887a308e53d1e26d84d700a23a42797c14b0d4a0cf2796c1ed05413c262db91269db311448344ead8b7616f4796420180b20802733d1250ea20212726c03f001a3e9c84c4e2d8092052216fc2df203137fe089808480f300c4086902b229d000603c8497000136b62ea85ab0be934063f285f489a3131485a411f802e02bc7ef81da81c301b487c40799c9a05fc78480e1023e36b4716805900f23b642688e6706261fea268c1711c9903860708f2f023e36b421c8f4681c3393402880e109a130ae391878d0e85202e396808481c3393403c8ed9023e36b4105821504323ab478480e11ec51346716811f1b5a3d1c0848c2b211e01e476c811f1b5a38b4391878d09a21d0c7b144d189a237fc72680510002340467f85bd089a44cc20e847b0926355a268ce4d00a213447b1915120d6202a8a8c0791db2047c6d684d11ec61754716821908661f9c391878d00b207a48a991511e11454e03c8ed91c9a0c4c0b88e66a2a305fc726514988b2106a268c5bd1c9a014489984591c9a16f4028844d083a134489980b509111ce60268738a27f00bc21e830ca273012c0ec41bf85c206fa726ce4d227244fc7b14f858b963e1289fc0791db2047c6d68219005e38b402c81070fb2402289cd13f0001448e02780e0a23708cc0ed5109873619dc16d4f6f8b96014c88d4f6d86c20cf27acd08700f51e9602785c90602076a246c04d083101e608f8dad1c5a041c02c913922923d6403c8f6f22a237fc0269109040a047c6d691230e4a421c7d487e50da61b347848f6d045e171c756841f035a00c42d587c509aa17d41308e4d0b161e940908e67065212323d2c7130146034203cd1511bfe44247b7820508ca11ec23f8f4700f210243d28f58a2470814847c11f010a36b23d2c0011a0233fc249864d0a6e40d433a912280f301d4000811f1b5a340467f88070926195427184a30a6e3edc3d287ad09da0c3c03c872d211e399a8a8d109023e36b4016820500fe1c947d4914f1d5a08bc78486d31eb1453e2d59126a29b172c029841e9edf081408f8dad1e5e10fc01985a900fe1c943938faf0f52100c80c846500023dbc7a384bd1e5e047c6d6843f0be233fc8a68ead045e3c243678f6d0b92124c326848f094e40d42b6900f0dda154a8a6c001023e06ec126865506ce3eda8a4c0011ec644fe32e8f6ea2730004616c5e900ea30b289ac25f073544ae2d585d10e2e449a3f3c02d00b21f9a88ec05d04e1439e11784d2a1bf04340424f8580a61072000c0010cc9133e2fa81278fca421c04240df8b6e0c32000c11f1b5a00040898f46800701448354001800644ac08f8dad1a0233fc0378f4701be000402d805d1cce3b647ac8443010a1c9439384cf1f5e1ea479781271d5a33f402591391bfd049e7a3811f1b5a3d6422181b500de451486f8dff1c9a02a47c240df9e8e047c6d6812701bd3dae13482c281bf3dac895811f1b5a037c726802f00f61c8c3c682711db21c9c3d487251f5e000c7a3806f1a0233fc2678f2f227237fc86f8ead009633f286fc11f1b5a00bc2db830d1eb1133e39387a90e4a3ea47a3806f1a0233fc2de844d100a124425184651fea3f4c89987611d5a01342678dff1eda16d489340df80063d1c037811f1b5a340467f8c2b01be00ac0188033005a3ab47978dff0b7e113420e8fd3100a134423d87609857047c6d6812788863d6206fcf6b00063d1c037912b023e36b403f87250e461c9c7d7878d0eda1ea41388ed9036a30ac6ff80a90092037c01481271ccd30ae615804f00a23ab48a28f2e985730ac2514cfd84664472615c46508d23cbc377c5bd2265037e0a58f6b225609c476c81b500063d1c03785e10152012406f8fc503fe00a411982d5046e0cf41be838904fe128c16fc46501a10b1624886ee84e3176461540df8092000c895828905860984053c11720c9000e8958f6b023e)))) (q (q (ReplayFast.packedGroup 6 0xe0c1ca828305121dbc29a852307ee122c3f58a8724032ce488ec11116a92a1e291853507ee122c02291eb150e2df23f5c5af005609ac80987530fda1fac5ce8b65150f11b40498a3e8fd716bc1fb860524351dbe015876f0fd62ce40238045171247ac5be85af0586404c447cfa90ed51fae13682c30ed61fac7d490dd03821fe63fc8053008e2d123fccb51008a309a3b7c5350a462e745b2826d008e122c652846d147e023c48246498c420a24844802b0ede47ac32485b120261d4c3b687f305851dbe31090890ede1fce089810d17191dbe0c6818b1fc60a24015876f111e1fcc3fc488f831a062c7f1888f00fd1dbe0c6818b1fc61dbc042888f8e4a1c9c7d7876d058609b45c485af23fe40623b7c0070ede1fe65c4843917191dbe13682c30ed61cbc8ff80b88c9300ac8f58b7d021a0b0c3b5876f0e5e421c03d8007017211ac7024621a1120e0c1ca82830ff247ac90092130c92223c5a2810d150e18849068c1e8c431fe4909888f150e19245a2810d07060e541419089240218148f585350a4606242f78fc5223a1c9439387eb0eda1ea490c82c705860ef42448e0508d6128c25289f50c42110c29f920b8ab6471288ed0df021a00ac219807b00b62ff40b28806950f2d1410291fd045607fc2f18c32911f484c3fc888f040a47f410e821f03fe178c5ae488f8b6219249098383072a0a0c84487f9240218148f581c10ea61fb430f846b16aa19241c18395050642243fc92010c0a47ac2d881c10ea61fb430f846b0eda1d5c08682c3051a314c8ff810d211200ac7db888f086611348958cb8911f421c403816500f6016c6034649a4260e0c1ca828321121fe490091eb0a4614ac29a85310fa600ac5be8b390b620874809874f0f1a482c324911d170119263028b7d0b6200ac10e90130ea61fb430f8fa90fc21d3c90b8b950bc608dc32491fe8cdb08045ba4649970a2df40d6801b07060e4402885bd16ee0c0c2d082e10cda223c54386490e1d485e2e885f5088e2e42908c05b0801482e1c183950506482c9088b80a4270e0c1ca828321121fe490091eb24262df490b8205043e081c5ca91f71701485e2d880470c0a00ac90e9012a427148c29a9089008e122c1c1839505061fe4900860523d6484c90b85b1038248763a987ed243747fc30f52198522040c1615217808e06340c48c2708da2a3451f8291011e03f45d75213808e08149098c2708da2a341469211183d484e1028047043e081c909846d193a47dc6275213951a0ad4907c08d120948068f585350a462e7461d920124262d94023848b194a11b451f821f040e483a909cb9d005608740e087530eae1cc4909521588da28fa909d087173a04349098b9ca40316c45ce802b040a07043a987570e62421c3cc9201008e2d940869213998211ac05c800700f548065ce802b194a11b480c920101262d92900c43919811fe61c18395050614d40c58523031a3f8c24587f9194a48045ce520f98c633a48fbc5e303fd1fe62918535031a062c7f1848b211201140158383072a0a0c30291f7241e2ce43fc912f17011fe610887f8a41f09b4907846d0b5e437454687ef051a1e6480c9211169210e4629521183fe178c332520f84da2d44905912f189d482e1468211146947de022818d03163f8c10291f704da48045a8810d2416313c906c28d0bb20174161862b03cd482e102818d03163f8c117823318e632742e892070fb6054c86f5207888a3252900c26d23f311b44bb51f7840a1814022818d03163f8c0158b8916721fe45c0822f04662e145ca843f0ba21f6c5c687e11f5e432a3fcc28d0bb201743fc81e6a113481484451f580fe47c60a98ff0a11347c41c183950506062c1c5818d23ee47d484482a2a3eb47ac0c5818d23da47d48fc8cf5051a422462f51f9a3da48040c5818d08d63304146908918a547d68f6818b031a2e741469089170147ae8fa91eb173147d6134826d186d2f365e682910516318a5e6c5350a56148c2988bb3051a2f328f8d20507160e0c1ca828323e2125c15091f90316063490391f500514826627828b1771481e5c08b7516fa0a2c13591eca3eb47e41368383072a0a0c8fc91f1240e21fc2c985350a46122490091f523fd481e8f885350a4648242449206a40b062c0c69204a41308145c0820704262df44408b94a40f062c0c6826d240247fc2358fe318a6081c7025205836600a2901c3bf07c148060c5818d113200a28ffd1ff08d6119c5c451ff971a11b464a51fda3fa081c10e8b48a3fb307c1088b44a3f747ec10f8213183d47ee619820718b547e61c183950506062c0c68029173206cc61b8269107d47de29a8523091147d629a852323e6122420d51f3889e113412351f18316063484451ef88d232f238bc21f0e2e1f128f6c18b031a222c01451eb84d62df28f4c1f304951f0e2a783b30f853dbe2f780751edd075e17b81d6a3cf07b41b3824aa3cb051c1b68184a3c7189431885a0921f243c281890aa3c3170c2e084d6a3bf14fc7c786e8a3bb1b843068536a3b706dc0da82a0a3b3102c22a51d7895e13628eac301237d474e12c82a6a3a318bc31185a0a39f1a3434985a0a39b15647ef8ff70ae5472e2cb858f0d3d47260f6905f04960e3c32e82a29fbf0f1c7ef51c78a5a149c27a51c5832a470e7e08572a383163c2ca86430cc9) (ReplayFast.packedGroup 6 0x33e46748b7b193a3f8c13e8c33048e09a43f588ea96f733e4674805d042204340168469087201fc39287231f5e1e3480c85810fa31f445bd4cf980ba0844086802d0316063414682710ebe1d8c3b69087058601fc134843918663f8c64e4c89805a00cc5c44bfd8e4a3ea45d08cb0978300c40168b7c974308747844b7b892e2f1230fc04f23a90a1e143843f240d0a1e5aa843716a101e603c828716aa11045ac4287888e111465a417599aa19c464c4079850e05d45c8822b0316063465a8079185e3f8c64c861f1d2d01e611580792256016466a849717811dbe2cd8642850f0a1c5a88b3916aa3a5c23481112189192610f914e850f2ce4003818b031a19220bac007031606340ba828716722d44324cfe3168a087c8958b650cb62dc2143c22b000e062c0c686d30d9a1b1c3248fe30ede0a1c5d08c89187e01e4895805d00b234146338bd1065643f23b7c22b174a310c03c912b00b2342424b8bd4850f06340c58fe304560a1c0088ba9188e01e4895805d19f10a1e0c6818b1fc608ac1438ba90ede311a143c4d50ce606340c58fe30b8608ac1c183910dd61a6c181865b16f60a1c5dac08521be2ed2143c5d10e4a421c7ea87e50bea16ac5be8bd9005a3a2409085eb17fa13cc1434b7b84562e743b78c3a8c93148c2988c73195232c43248cac82eb001c1fb86d30d9a1b1c5bd822b02e92dee2918531169a2da45b88b6d0c93170400886730dd6468426c4175800e1b4c5bd81751f5e1f843388dff0c912dee01986c70d9a16a439290871f5e1f942018671097a2dec8f885d50cb6345467c8d1096f7342468680111a0919265c68cc10fce19220bac22b00661f040ba8b851d2e31da0bad0df16ee05d4040805b16f53a66180814899f3170433980111a1a31bc67ac60720692a1e08c80fc8c43062c0c6905c8b2b1654321461f8f361cb486f458d8e321632196c11108d22412003c007211218845b08045186e0e0c1ca82830c3e32845cc832d23d632f40499128865b14ac29882070436087c62f8c8319ca0cb474c866d89ea3b62310c00707060e5414190890c3e32845cc801b19f230dc027862119ca08ac21f866d092e33d42e89037197919b60038383072a0a0c844861f1942006c5cc8cf9186e013c3108ce5087e08ac5e487e70e4a3ebc74b8cbc8c43328467c8c370c422a1c33646218b7e14d41ca838b040a08441138c5f1906178c0ff86210b42184c07090228cdb19b43928faf17d6328466891ef07fd33e610e8f090eae421c86f8a87887232f230fcb990056014c023805123d630dc5b08beb043a187c336c66d19a101ee02d807a8cdb437c2218cbc8c3f2e6410e87250e463ea43c69013229e06fc2c085b519ca320c67c913b046e317c02e90af04e22f2424b8cf4800f42241c183950506001c30f8523008e14d4245866d04da47e4023826d192a47fc088920e8c3f0e0c1ca82832112187c0038a870cd92ac6052810301712a1e1368383072a0a0c29a852309122d542358111150d19b629a85231672011c0228043091647ac8ff8b771712148c2988b9109b213045584007800e4224015818b031a2e34089866d1fc62e248ff85af0872431480c466d800e187c844802b16fa16c410e8f590eae421c24b866c9eb347ac8098b7c976b044c5c642019eb21d5a003c0070c3e42240158bb508d647fc65c8053045638148a78757210e125c1008bbc976b14d42918489021a09b403b861f07060e541418a87920a1fae24b811c8edf453c3ab908721bd075e2ad83cd2389001e30f908903ae08742d891270eae421c3a98731021a09b4015807b000e016405c846b0c93125c5de41d78c3e09b48448383072a0a0c29a818b0a4606340eb87eb1fc6073411e848b23fe2a5c1c1838b0cba0fbc55283551921075e324861f0fd609b430f908907060e5414185350316148c298818d1fc6013c2df848b0ede2a1c0eb84df176a08446278bdd18ce11b42628ab0976b47fc51f4a8784da312c639821124291dbe1368227150d1926136861f07060e5414185350316148c0c68649044e1dbc3f58fe309162a1e51f865d08da32c23f5c65d188d1dbe30f810d04da01dc11984970edd19263248233046e308a324c61f0bba04341368383072a0a0c0ff87eb0c9e19223fcc46d1f691fae07080770edf0e0c1ca82830a6a148c244811d1c0a11ac482464981c217740c5818d1fc616fc81a8621176a31cc2368fb508661802310c3910a6213843f5461fa112006c1c18395050614d4295838b0a4614c43e986210546187c1028649043a08ac113876f072214c45be8b95170a16fc2f184e10ff11dbe2918535211214ac29887d3072a0e2c31082a30c3e0814324821d0456089c3b7848b054e0e0c141810d23fe09b407689048fdf1fbc3cc90188ff316843f5c1d70cfd1dbe00d83910a62014c61987eb1845192630f8205072a0e2c31082a30a4614ac29a85310fa6422400d83910c921dbc1fb87f9043e086c5ae8b4d0fd7178c2de84e10b4244ec33f476f8c922ce41368383072a0a0c1c58621054e14d4291848b16a211b40769201120919261ca9089008a47ac2918535008e122c1c1828323fe25da30fc3950c420a24844802b07060a0c324876f0fd61fe413585b120261d4c3f6861f16ca011c652461f8ff216c413586050c3e480402391fe8fd7)) (q (ReplayFast.packedGroup 6 0x10dc39843ff971a32546608cb91c0a44ac21d8cb4813b024403c8037036a0e540c58383031a02741ff8cb90052011413e8e05043e25621ffc079006e06d40c5818d0e4e01e401b8091013a14d429181b5176a12141ca8383071609f41ff8043225e0a2415384d302221384076832c89c3327461384e11a22223c32444d3972a2e2421b84d289c3327410f8c2687ff062c0c68028813b1d6c1ff81b5176a02742708437172a1cc61348c3289c306d45da809d03160634014802b0086134c088826908d230cc862901089a72df45ca8b9d16ee087c2e8903309822e42048c079006e001c2dc82390bc602421ffcb8d04d2381204ec76b171102462288600806f01e41ca838b031a062401b809105462a1a048c037031a06242698037023201e201bc383072a1d9c13e83ff00f2001c5d08091179a19648fd8bff006e09a460c86490ea61d5c3988799013a3a5c904409d8222170c0238bb51052138404e841b08ca2ac432d8bd698332f141458c5a97ff307c1458bae81230e2c1ca82a110860ffc5d0811107160e5415083830ece09f403c8007031606345da809100522ff48fd8bff04d2309c21b8c3297ff23ec0478a3497fb14d42958ba8976b062c0c68047005102461ff8ba102220e2c1ca82a10ece01e40038535031614ac0c68029012247ec5d4c6590931024604888cd011e292a5d0c76707fe01e40038535031614ac0c68b8116ea2df41038499175200a40238b89174219648128b94975301e41ff838b072a0a843b38b7d1702081c5ba810b0516220c04c882c97432e2432c84371729024604b809111812dc632a82a28ed709a4613476780f21d6e0c5818d0eb50ffe03c818b031a0ffc3adc1b30e4f011401443ff87fe314c5c68079072a0e0c1c5827d1c0a09a4103811905422ef41458a35011e47b21ffcb8d0b0a2ef408183fe8b0b0e541c5818d031203f42c1c497054513860c5818d10fe00a2269c65501f90ffe6298b8d00f20e540c58383071606341508bbd051620b4014804504fa381413488fa80fb0db4121407980f2062c0c68583036a00a401583ff172a2d7465c87f300fa3f8c0288c3317ce087413484d3199a2ed439287271f521db40df82c318fe0a247db830f06520cac6068cef09ca1d6a269c443199901f603c83ff19722d743f98b95031a062c2c181b5005200ac64e843908d2134c03e8c0c89a706340c581b5005200ac5ca8cb909a630cc23484390fe6439c63f82270ecd134e21c8d0517410ffe0038659000e06340c58583036a00a40158535072a14ac1c585230a621dac24283ff046e134c89784e1054e13d4402910116e21fcc2c28ba58cbe33222c2c585126f197c65845858a5614c427a8433126e2e9460c846900fb016c251858500f924de49b84690cbe2ea249bc6ab126d2dc6295853109ea14d4291848516722d545a88b4324022d645b6846909ca24da1ffc0070cbe1dac1ff8b71196210e46644bf997f2326421c8cb497f310f42218c9487ff1dac0c6818b0b0606d4014800717fe197c5d48c9119c2089c5da872517fa3ebc6648cb1188e11a402783ff17f12ffe3b48006978315848ad47678ece2ed23b5c0070b7206340c58583036a00a429a852b089a014440384990ed21fcc3b58bc117fe1d040c24bff900e14ac29884f517fe03b44664bc18a5614c411b84d3214e13d23b5c0070b060e0c1ca818d03163f8c13e87690fe61dac5c6844317211dae2958535089a1264403818d031606d401480511fc600ac1c183910ed638145f282691782412c1818c7705c223f40768bff82ca3eda5e0c21d180e01ec3928fa9037e431c11b8c768ed71134403818d031606d4014805108861dac7db912f046e2dee0b281848ed703b40c6818b036a00a40288fe30ed609a43f8c65f188d1dae32f876b11d60874617476b87060e2c1c8823703da0c0c1f788ff11fa24041a38c908ed3197c5b84583831606345e08b3916aa2d240888bff16f634245b2828d0bb232247f18b45006e09a4161876b0ed23ea43f88583202532265aa8b51086a2d625bdcb7b000e19645ff8bc116922ce45bd839503160e0c1c5818d05462d941468c891fc6113413e8b4504d22a2a644cb55167214d4291848516a211a452685ff15a92ffe5e08b4916aa2ce45bd80070a6a0e540c5838b0a4614c40c6820f23fa2d347f19123090a2d445a084d916b211a4260865905462d941468adc97832dec0c5818d0fe62f04108822723fa2e046298c4b1fc600b48918d0d189e2f7462b846907fe1e6c0bc872d17fe016c03e4bc18fe62dec0038cd51702017467c8bc1191201fc391878d04e219645ce4bc199f233545c0805d0fe6062c0c68fe31a122f045ce807f206209c267cccd517022e343f9818b031a10e45c48fe31a122f043ec8b9c99ab33e466a8c530886315a66accf91a123454660844319a934266848b7a9a2b00b43f987d89a233dac6134d0d98a610e462747d980ba1f641384d098cb2001a67cc7f316f6001c67c8659005a342402e807f0e461c9c3c687a904e2330489b8ca49a13314c62784690ece0212682cfa7228933e63f98b7b000e0e540c58383031a3f8c226827d0cb233e402e8d0499f333e4682c65f18dd33e6016807f0e461e340c6818b1fc609c461d826912e92dee03c839503160e0c0c68b9516ba32e462d810d0422) (q (ReplayFast.packedGroup 6 0x4e62d49018817300dc03b84d300ea01bc05c8247023a1fca06ecc5b18c619c462740b980ee00dc03a888f049601bc0398057013a02e406e8bc5088a2ef206ec4d301ba11146038b8d18a600b439a40dd972a303462d8c19005a029406e40b980de01cc03a805709a602e45ca8c0d178a316c60c8b608173134c02b807500e601bc09c85350a5602e424c4139977a301c5c68c53065a00b405287328173008400386070b8a179c2d0806f00e601d402b84d301722ecc5d58b750baa00b403f8723210e1e343f290730bea2f542d3867317a102e603a805709a60cb439287231f5e1cbc3c69009170200b40528e97189e001c2e28015027202e423284251fa50cb603f87e70659229e7dc86e8911f00dc0378075013a01dc269888f1832229c0378425023a23ca453c44518a60a2c5de488f871600dc037839500ea0a8404e8077023a23b2269c007040a134c453888f16862fac5c44b438456087461948a789a62e64102801316ba2fac10f8b4489a72e641028c3717d6004c453803700ea134a453cb43040a16e461b8beb006e00540ed90a7114e0d7421486ba96872d0c1028c3717d601cc01b4b438cbe30dc5cc820517d6004c62385e31685311e61b820517d600dc00a88810b72076c0d983910a62312c17b8c4689a708442694c4b872214c461b820517d600dc00a88810b722e640d986270b4219fc3d28184988f19fc8c64beb80962faa61bcb990ed208743f84c1189aa1b3461f4bff98222ffc5ae4c119822316c1058c32982308641128c1e97ff2d241068b4497d7171413d81d897332e641028ba108a244645e4c11b010e00da5cccb9917430054020803697332e840c18c7f1732083c62d4ba183062e64114821318952e660c5818d036a019c01440798316063403c4b8589aa3a62003c00719791cd6052828b01bb037439a4b61805a1f9c05280dd0e451fde1ca8383031a032c067804b04fd162e02080a0800f1fdc0038b990b160e541c1827f02361caa3fbcb61170a001c5cc8ba1009a0e542c58c37043a1fdc5e48059021200c41c5807f0e461e345eb8c5f054240241458ce5089a261a5ebc18b031a06d403a80289743162c61b8ca10b6e00fc291853509061fdc5e48007173206345d080ff17fe2d8421c805917ae01fc3fd872504c23ebc068804917d644fc6684bff872a0e0c0c6804104fe03425ebc58b043a30da5d0c58b000e2e641ca8383173b09fc39547fb8b6e00fc81590128fef162c0038b99072a0e0c13f81170e5714d4291818d019e032402684828b17001c5cc818b031a06cc025802900ae162c5ce8c5f000e2e6402585350a460634034806f16c22f2408487f71942120c01980d104c20a2c108872b00fd1fde0398c1100de2f240348b6100ae162c5ce8c5f072a0e2c0c487f705420a2c10889dd149610a4528814f0ff51fde5e481091822162c5ce8c5f000e2e640258205174233942ea87f719060a2c3a1875f0ec61db484382c300fe0984017905905ea2faa5d0cc111792317c1ca838b0722113411e82a119060ce414583131585162e2c58b8516c1162e034858a973b01d42c5c007173202d60259204800f162c5e480b500de001a5c8c20b00fd162e2c58b61016a01a4003458b816a162c5c4c075006d162e62f8211016a162c29a85230912111421c8ce5194216f48998015000d162e052810500b2317c2c58c11005a1f9c399c723051603722c5cc5f005a01642c58b850fce1c943918faf17121e340f4830f0e652e262c085d50bb6339467f8741089a419c6504b8588863342399c05903160624039816f09e6000481e81791905162e1088c5e81bb06bc399878d03ce078c06e858b029a1c325bec56103292dde83a901896d3169410c85f4950f0a1c8fa8c94914f229c5434b43842231ba59ccf7f07c12ac603a912e950f1dac453865b0a56148c0c4857f035600dc043811c914f01bc01b488f842208ac62d4727810e1c9a3f9c09d11811dae29a852b09311d9e1b583ee8eb71924398c88f05851c9e074811c89c30a2c51a44d3844e312a1ffc28d21b609c2009c037002601bc59e413984c20db40ee40139672027401b8057014a01d45a4801321a22d72009c03700ea01cc1c580d5072a0a845a4828b09a604e40d78b431672029402b801507061c9c1ff85b909c209f400981da82732d0c5a4838b07222d3419c820f0626291a009c2dd0a4614c489182f716b22d0426d8b690986048401a88a7002604e2270c88109c11c9e269803700ea2d24145838b01aa0e541508b39002a0e0c1418b61110209b4270d1fd1469134e01b807516920a2c1c580d5072a0a8459c809d0706134c1418b6104da047447d44d389a603545fe44d3840a00dc03a8b491672029404e805716ba175473843ff84c209a48d18b44813b025c04e87f316710cb6017817f16ed027604b810d2239025e0348036812300fc2db80971e1101e62c98028806f01e401b81b50316063404880930051025e7d39018812300dc83c8079006e06d45da818b01220274102823504620ffc04b8b7d172a2e745c48b85007e16ac21b86710fc23ebc7d484030386403425e82dd16ee010c0a4409780f200dc0da8bb501220274102823107fe0e0c1ca827d0a6a148c2428111046206d45da8535031614ac0c681890052023c04b88cd093203f414484e1065a) (ReplayFast.packedGroup 6 0x24de1d891530609223e1d190f88fe718e414147c18f8212623f8c6410df11f9e39081948fa342ec3e0c06f20a51da6025827b03b91cce23c847d0a6d1afe2e08cf48643045c845431f86420ddc18f458780a243822c2c5bd089a44cc03a841d100a134e2a684590ec10b0e161822b04223822161cd35042634fa143cd35040e34ca06fc2e714b5025e74781e6802701ac0b740098012001c06f8bfc8013002404b8b5916aa2d7422080df167a042c00984d3000e06341438bd716920a2c812900916a21d7c240876d01a20984161428796b22d545ae844100260054026804916a211545a09025050e13045a490330ba617445b68b650caa0cac826452b8876427a196c5a908761f7206fc06f0a56161429580df012e00245b28b590026134c0038b5517ae00ac026804900962d445a08b45086a13042db84031f5e1f84338832c8a57002404b8117002504e61b78242812f2f2409c809689a3060c1224139974204e21c5c17709e906ee2db803f03750cb63b48b5c827304e40034287969a004c1c183910092012c5a08303168a09348a341bb89a20b9c2c34175807e16dc8094139831a032402bc6390195002600480070a6a14ac02b803700de2ea206ec06f0b09015e02b8bd7027201bc06e4139800e2ff400440df831a062414f806d01f9015e00a80370012001c29a852b00ae077c32c849901bb045c2c240578012001c02b81131749015e0048015006e012c02b80dd009a00ac269813902ea0a1c04287251f5e3ea40dd8c7301be308a0ddc015006e013402580070fe2134c00381bb126d0a1e64c8c2f18f616dc73341bb8b6e44920bac01509a6001c1ca838b046e196455882a72202230209cc057002a00dc025804917b201345f085b70056002426980070a6a14ac04287251f5e3ea48a5901308ca098432c80b9019d037602b8015006e012c024804d0056134c6278bdd183e16dc6298113010a1c947d7830d18ad02e608b849880af005401b804d17f1002603b8007017200242198fad050e002405c800708663eb464e84391971002600481bb18b6017405c8057193a00cc2698007031a05d400a806f01ba04e45e2807f18661c94391827b1f5e1e3406890af08ca41ea0bac0090172062c0c6817518660b7e0d9804b005105d605c81bb0012316c269805d00ae327401980dd00fe1c947d785b7027201240ba8be68377002405c8057193a134c5eb804900962f9c61985b701ba021466687251f5e44fa0bac30d199904e602b8c9d0b6e00cc269818d01ba01fc3fd872504c23ebc16f40dd822632e202bc4d3000e0634026848101a2410c130827b1866015c5eb8c5a80af00c407f805d00fe1c943918fa90f1a404c13885810fa233a2004c0b900ee001c0c6817500ae00ac01980310011015e0ba80b90272015c06e873280af02e40ba813900ae03765eb804d1929015e0ba813900ae134c0c5818d01ba3f8c7028cc118a616ac26740dd989e06ec02e8bb9020e01fc5e680dc80af134c02b8075065904e60ba84d302721afc02b832d80de0cb462946bf827205d435f873398a601742698497065b2ef4083832c8d7f04e42d483f702ea134c0dd8bcd0d7e016406e810700fd037639190870f1a1f9488180dc8d7f2ecc66084cf80ba1f720ddc0770b0a330407f85d118a60174543413982ea02e426786bf01fe2f5c02584d3000e06ec3f08faf1f5204e406782610f8a381235fc497020e2ef2267c0b917ae01240ba8be509a62f5c05c804b024e06d41fb80850e4a3ebc44741bb8ce233020bac0b909a61ccc0dd804d0092012c3f981130d7e125c26781270ce22fbc3f387c102e9133e61385ab194a174426746bf809a044c025804909a6001c35f8c2717c22ee42d5805900fe1c948438fa90fca070c2fa82e70ba617446548cad1686329235fc04d0226012c024801b09a61afc3f3c80b0f351afe26987e709a6049c7d485a9080612f426980071fe2174c4478bd917ee070c16e868717e6170435f488f89a63fc42e986711f5216a420184bd0bde001c26887c116c2070c16e84d3000e0e0c2918cd902ea223c66e4b619876310c61f8b438c0e19cc2e09034911f181c34e801120011fce08984d3010a02e40dd804b0092013400d873309a6421c3f287f3111e421c3f287251f5e134c0038c4f01ba2f7430385e709a23fc463385d30b8231ac33985a0911f134c84387e51b591fce6138c1f0e8716a4397c5d50be906ee39980b909a6001c0c5818d17ae1fcc2328481022606ec447807f0e4a1c8c7d7878d2022309c62781b30e8600a4037872e911f062c0c6805700ba00a40d98c1e837702e439987f302262f5c03b84d30376091c5a1807f00b2223c03f4b43800e120423284d30e4a421c7d787e5202236b4627488f8316063402b805d00522ecc08b88268fe72f5c39980b909a60634068904304c203fc3f987c50eae421c03f805d00b2045c5d947f3a08603fc003818d01a209ec1308bd709a6307c02e85d507fe01fc61d8723210e1e343f287431fe21fca399c0b900ee001c0c6802b006600c40178bd70e66170c240841f01a209ec6178c1117b11fce24b872e8e67309c5f085c517d609ec0ee82f50495002639980d104f6002209cc46502721cca3f3c72501091cd609386708e67120464a472f831a2ee45d7848104f60342196cc2b00fd))))) (q (q (q (ReplayFast.packedGroup 6 0x412406a91ea93d327a450a83510d5a35fc1158f04a3d725541e68b7d0e9a207c8c089aca3bf2e0432a8f9c9ef70f347bd51d5859e0ce25c0c17323aa2b4415a817323aa2e041b68a70a3ab0dac5c051a1a0160e6a02bc05704f9463640b8ba4a30f05dc1214b81970245c60b989b8a2df382486c4b8187620fbc5c0915b038e3edc16781f317f20ec4167830302e2050c0a3813d067a40fc008827ea2d32d3c1148b5ea28b0ec48a251678d320c125c0c3b107de456c0e38243048a071c1d8817d170145862fc85a0a2b7263c15a8968a2a7402c8298282a29f27a48a5c6ad1781451e1c7827ca0f741ec6b9514583a616ec18245df8bbe1ae289fc0650142005c07e513789a605ba899c4bb0a6d44be2af83cd174a053c81e512b879645d2894c2ed07354496020827ca24703fc7c58d15031a002404e80290c2a031c3fb511d81aa2f0288dc0db1781445e035900a9ef7094c1508f9d01aa19147bd8b7ca20733a42f182a2a203074c49b50fd854e0a842f490fb80ce42fa87bc17d060543a61e886551f794136126824500ce4132873c06721f53dee7bd91a6a1c3094c7e150df87b23e22611c63318453f0e1ec8fc2a0f7358c1068daaa0d70e3c185503787461b9a0b9c173206d3f0e32a8fc28dff0e844be4173857e05cc1b6896882e705cc15f80ff0dfe41ec4b446ff8c6e0ecc7c8906b038e1bfc862827f0606031c05f81b704ae04f48e780290bf2459a838c64520e1436e0b8819c8dff18dc59e429385261bfa868c147061130ee1d88c3b060543160e3828082e705cc4ec50b1859e0d8487b50af8c720a02856c6fb239e428e12d8cfea13f0734181508b839a0c22844d0c7090d41ee1d981c70c6e41e68238b3d20eb050c18146f98c6a1be2839c63904fd41c606a90ba82e705cc1b6906b857e25a2833c04d09b141760b78184a0b340cc0d54b8d82ee479a09dcc6b104104de1c3838f1719001609d8005026d412e5d7903d9ef6064a797cbaf1e5e064a0b9c173206f0af44be50018ad619548004155828e0b440aa500181f642ea5c4c1b919dd05ce80082bf07622e241678969038e07b45d4830302e6090a7e4d1a71f922df25d0c0d5054d2e261e0825307620e8c4b481c704fe185431c86270c66002468286e91012205438f89ad07c2219c5d08b8907b22552819c15f033940c674781aaa0573e048b8502588da3b7a811c51b230d40463708257073540362b390ba996315846585009974231aa325c15b0c95400615b898e9f6b01940504fa785a60c0a0aac15522f1382607b8e089eff071c122437981fe06aa149c37905260c6a7b5c3c903293d6e7c086e89b8f03e46e34d1583160b447c440f581ea345262bc1d102860c22293c52718ad3a661ac8e989eb30d3c4d64f2d880e475a784cd57060d0a161d8863303a60a12756c699060d3a661a78a689d2f0e3c1514e8f82ba067264ec54d193931fe2ff8c7e9d13101c2434e7186122f4426e4e6787620e3c176827c9c1303c40144dad871e0e041ca8ce09a670e3c1c083049a2b03bc0144d11839e027c1264d0d85a619fa684c305060e013c0ec4d058a8a272a67fc45f0c2533be1688028989f15342038c4f09ad2aa6554836d19dd33e60bc819c99df0aec5384ce985463354153472b8a4614d4395848899cb013422a4ce19f2a43a41cd4cdd877e0eec50a4cd98096419266ac06d217d334620f8454999305fc1854cc1a016414c7c64cbd85a60e6a658c0db032932b6169830a995330ec1854ca587363e5412b85a099070ec46414ca1809a107a33cc6790b4132762038482992b02bc12f4c9183a20a02644c40709b9320e13f82eb85d60e6a63fc1ed013e092a63dc4b109ad31de12b845a98df0eec7c74c6b8e3e0f82633c68109b9318e2ff866498bf0f5c1cd4c5b838e2cf41814c5784ae184a617c5ff185d314e0a7855f0325312e2038c4a989f14b42414c4b828e1372623c1cf0499310e167815d067930fe5e881d9008a115261dc38f050930de3268c338ca21682617c09f1857071c1264c278ace1262611c3b103a6307e129827e9833193c32985a0823f063408f4b518aca2d423ecc2110fb12da62ea8b6898230e8c8ef4c0d8ab24582603c437206d2e5622c8b948b0b2f5c2c242a981120aa203dc02f00f52ff608187f897f30ec48b741bf807606fa5fbc21f22551c5602490a2861b00f418641b183621c52166c1b105992ebe2b08bae974b0f1c5d24bf38aca42ea5f7c56516d92f9e2a48e9297cb00fc8a54be18b723ab2344c5430d110a3e21e828e97bb16fc88d4bd9842640225eacf5b0d821b243638efc833b15ac0ce47698b8a1da22c3c5c70b0d2f460299116979b114c856480780ea201a5e4c05320b12f161e68f7d102e15845d781930d4a052c27a4bbd9fa63eb413e4bb98ac220247be8817032a2ece14891a6975f0f343804bab8766051c34a8306975307b482f4ba58aba41aa5d0c5611efa205c0c983170e0106761ec80fb03392e662ac8572972b41c42424b899712168436f82d31f112e361688a86971307c43298f9c97030c0c32f8b3c96eb05ac8584b6d8a9215fa3a5c74b03252d961c48b6186fa09fa5a8c4990a3e15fa5a6c4590aa219042444b498ae62d167fb870096870f547964b4182ba0f5c19c4b3d871e0dfc0e3827e950f0a8c15380a922d1) (ReplayFast.packedGroup 6 0x19de33b869aa55f031c13e52ad8cfa12dc16d4347868e496a955c63724a21bd2954d25b21171ab48454aeba5522bcc1a78aeaa5530d541a58b0aa54f0b5c19d52a583da0f547bd50298a3640a2951c1ed07aa3e726ddc3c11b754a8625c867e9a5b4a7408881131a594a7e71181071b394a766f7810d1b394a6e011801901954a667be88171f914a5e1cf928a85270b2c149529582ba4362949c1c901260932948c1b3036a0912947c1c9018e0a02946c041019507a62ea81e885271ab4149528b87824a261aa83e0a50f18d437952858f0e205c8ba424f8d5a093a939c5ff0cd545f612292730495093e1e3834b0596061c2b08baf1782467c40e80d5049e1de48be82a0a5070dbc1f75281879e0d8c1f7527f8aa218d474952258aa218d422c9224a4fb19cc8e586b8a3730f540f6836324fa1d3440f8baf234e1a9432291b8a4fb0d8c1e685610786064c06a814b24f349e45a1527b86de494a93cc38f17512e365c68ba8a4ef1a9454e527585aa2ea2939c045237d0c761e386b1063a2e92935c5c524d549c616a839aa4df012c936c5bf03b549ae02281daa4d33df440b8f2f071e3f22933c5bf05011d1e3a38f9ea4cb0594931c5672129498620885cca4bf16f426e525d8bc6335292dc3bb07c13f261e68fc898a70f1462952598b1e1a6a92bc8091f3d45668ac91809057014c41552558b761a6a929c3d107dd4946141827f220b012c882524d90324934927c21f043a35ea926c21b1031491e025804906052c4e3568b12a117422c3c352359baa35dc0808e0ea2e31ab436b4137983204da0b9c17322e147ae8488306a0eb073483a51df8ac20f340c94b7d87661a542a786fa8ecf05f48ed43c3879a2df20b9c3c307a205cc38383b30ecd122e2a6848b0a5a137a8edcd29008a0c0a8cac6552175453e10b8d72970332f42d04aa98b7e16ec184429981f6477a0b9d14f05322e040b98aa8a29f0dac14c509f8c8a0354152505ba1720a9282ac4af1b9b101c7dd4dbb82761c0a6bfc259234934ae0db81b5054529a66e38a688eeb469c1e685610ee934a6181923303b12a162fc8664950307c415246038dc2180a4f4c4af0a9a101c26b4299a2e20a646bf82bb13d129a615291d303ee00a24f4c3c307a206841e1896912aa07b48fc4299878627a432a829893d30f0c5c0810320b629a4800909e853335fc15d8299078627a40d08d29150229a40d080d5213d2a061d583d123b60a9c15291d3071e0c1c0a1813d028e2a048ca8a84950346543418a809a530aec1e183d112d247ac06a8107054e0a9469482311a650a661d583c307a20fbc4f4809d1afe29a4695865b20aa0004135826d1b9a2e9c6f682ef02160e6c14c8dba9a5706848f580d5020634aa84fcbc112a934ae0d083ab07860f446bf82bb12d229a44f491db054e0a941c7825b03e234ac181817d028e491c8168dec9a570aec4b48a690b9208c44aa85a1178219cc0838d2a9aff2e044be49e981fe2e041d583c307a20fbc4f48fa720ca032492691db031a09648e98cbd0cba30640e78d7f061132f636f8cbc9f4f0124025830893d30eac1e18b8101fe27a484f914f1f4d427e1c782590192012484f4fa7819e0eac1e883ef246a0934121865f0bf217f432e81b5054e116c83280491f4e168291ac3d1075606cc17785c9039a419406482a7031a48d460c514f87a2010483280c90caa474a534c6ad135927a61d583c307a22e0407f924d002a0124020804b06060e3c0d083c307a22e0492580d50caa0a8c67485e30bda27a492782bb229e29a2927d14b1545492e92582a6a49b4194064801d04b2474c925c2a10bd242fa7f0c54d1fc1416e82d897ca49317fc33452478ce63e6c34c52458d5645d425692438f76139a920c4b70a6d48fe1839233247b403c34c523b836606e418252398932117c8b5523789760b1289cd23322720c0a797c561079a3cba91ac6df07353cbe7be88171e5d48ce18185c9060d48c68d280288a2f145c263521788b21264326921698bf0b3c62f522f88b24852916c3050b8a3422915c245049a019c7e252298aa218d437d508b902e2eba3bbc14321150f0e4c78b81056225f2149c3c3102e1ddc149877ea44f050418352259d26120c911c04d20c948862a68482a43f15ac85d521d8bd61ae2274c6af095a13ec0a784e8a43705c418151358a6602c422f9134a43317042dd8660a42f126432885a123c648562e38482a42714bc29084d8821f043c69b520f8c6e307a904c1c706da24da3a5c55f0e95481e82980152089481621591eea32305848c85201871e0bbc13f51ff8e0e18dc8a8d15107dd320e36e83b1190609fc29182f70df547f61e8870707dd47ee1d881d1224918f61d886930c7a1bd28fcc561079a0b3c19d91d520971a940a5904a8cc71c1c31b8662a24717842d04b819702448c1e89170a3eb089c11582111d6d47c61078d66a3bf1954152515b8d562f02891d17117020f8c5c083cf22460e241c383b101fe456c0e38f8d04fe0c0c31c819b003a3f140be85e30499448e5c083870762448c5c083cf23be26b28f7d18f23db33fc2d051df92d22e041f391df06a23af28efc1e1131d448e0e390f704852e065c09170a07b40f48d34d7f82fa0932589c6ab16252e068ef8b811afe07e40fb81b51846448c36f86e10b4135fe5c081a10caa)) (q (ReplayFast.packedGroup 6 0x4d948228037194a41de0d5819926363e5498b4ca580de12449b29045006e0ecc2b681ab02f205fc0cc80fb01e23e545c48029026212e465288ec987f1084211806f092a1244219856d028630fc1d5870706d64b6401b923d0cca4d7c75688fb00de00dc1b583ab00560f9c0d08cbd162a0a541449077118235ee8fa8d7b042608a46b24d7ba3ea35b41078d7aa0ef41dc9b38d931b361b246bb5367a05a044469286c91a3941de089810d1bda374483b8dd4a47b197c2fd923c987f050c2108495092215b438583b326ce199430a86370c5e1bc43758009226630fc18553678ada1c2c211865f028615b40d5819901f64c6c9b188eca6cb154424153638036074464182571433473c50c513385a244ca9b0c51d1a191dbe2c8876ea6bf006c00c82d32266478c2a9535d8c5e18d420f535ba1fe478c807922ca47b006496c90890aa644cc91f804f247944ce1c982d322654d6602990ef02dd35669ac8d6b040e35629acc21d042239ba978cd2920fa0c22470d2f111ce238447288e926af18746065355836606d412453538cbe17e42fe90a326154cce0d9933280ab073402a53518cbe17f467f930aa69f106c00d85a0a69b491c068534b90de4b6c4435349818600a285bc2d1216d4d1e29f896aa5bf4b7c97b92db079229222cec5930b3a190a883c2d1220d16562c78594a5c3132c16252dda5ba4b829a2c28104fe411c1c79246a6871a5c18253418a7e14f44e648db91b60ae4976533f8d1e410299ec455080e10343214b15802e005407e4ac9850223b2535c49f1629242e535890b057e0ad4564490b92520acc4854a6b91e6292c15b8a6aa677051c26c52278d1e489a652c3b1194942268448664a47b48f418253398a7e14ec4e95025a04a3bc245ec5090a0a22f2596c4ff0a0a2cb299bc5090a0a26fa99ad2c100fa0342999c1b504854cc64a2932f855e250a97ac5ff25ea11547db914d06be09328aac587060928661d89154942f164c2e285c1264e00a4168813d026205e418447d993c63ad43ec4a138b86105a27cca171432284c50d8a1d0d5e13e2650c5c319414cb61c3837d06154cae2f08805058a180425b85930b7e4c9c0144eb59d6a0d641a789e0a653278c97bd2dd25ed4c9e0a18054a5bf482c96f4fb98ab63ee297ec2bd057e4b8a487cb1725fa243c28282b311ed4c960d580fb11d94c8e1d083a312fd43960c0817b21c94c8603480450141470e2ad91c303254c7e45f931d816e253a179c0451f690bae17982eaa637065c0c2531782864c5a47ac4a1093623d298cd319263608341128d6aa637356410c8e6ea6333a746cf820b1d994c5e09e8e08a62b171c34c4ca9876201340288ca891e327b44785313871e0e041854cc98762074c2dd827f126e0e3c66453118cbe17f420e8486a61f21fc44182af110d4c3627f850516414c2e2d08d2b25954c2609e81431b8d41ae823828104fe0124835530585a24c12983c4eb05894c1609e8130a14f16fc8535303857a276a514c53f0a7a28a2980c53f206d2a4627f8a90963f14fc29e8b1e965712845954cef9f2a33bc1cd4f7f86da3dfa97fc7850ae94bf615b82bf0a0a293a97dc93b25d71084969c5050a1224ca49dc4ff0a0a24ea544c10702163642478c9f125d62802476c8ed15124b4c4784ecf85220a2c76752d9a48e3e9c83e85c10b761992476d2d911d94be62cb858f0d31459e0d981b922cd01ae035806503092b062828a2e8db717cc36d49e393c6482a03ec1c700f9278e96d83c9078a2b0246ec8dd13c60adc15f89dc91bb237447182b311b1278e50082b513c5459e2cf859322cd4b7e96f92f793c6280415689f09f1f223c1d18f8ea5eb17fc12392f3a29a1152978c8db093e27d2973c2b725cd4bbe7c0919693db4bbc4f682b711b54bbe15782bd11b91f9e2ad83bf0fcd4bb64f189f10576238a975c2b111c54ba659c81949df70f249054eb593c60d4450949f393e6141c4fb48f191e228ea3ecceb51df63b846eb8d79007204343ec52e78942127c56a4b178a12141458b52e5893e29ca544c90914920aec54448f1855a0ac447852e3947a141c5204b318a7e14f429d8b309447156c2ab8a230a0e28aa584c4ff16114b8627f8a1ca5bf4b6c96ed2dd13ba0abc4ed52dd85660ae44f652db8ab60efc8e252d584220ffa756c3070ce623ee9198eac91db4b5447d82b911d94b6615e82b7057e28d296bc5ff1fe904067088d790202375a96ac2af056623aa969c2b5055a24027e4c8171efa094c1ea8fc8a5a3007c00a81489fcf11640628fe6a59f126429b84b118312cde7cb86e89603172434d4afb95f62cdc5804afb8d0a2bea966cfeb06611d46040875120254b2e95885a0a5932f240ee85c50905004e00992c78046007c07e46798cf214da962c2db07354b0e1b283eea5830db40e680930485495e33d82da85270a4c92b527582ae49d218ec14f06393946728819a99630f2c658526987aa49a257dc68315f5466e408919b0de92f162b38bc48a2b0e8c3744293874e205c149851520d14afe25a8536a03717ac80d437b84a20e941bd504b87aa07b41e685611752412c19d47f1876a1fc2957c1c9255d4af61da839aa57707b41b38b40a57304b429b52b783960a0295ac5c70d3d4ace0e58244a2c317f48b052b1804a008407e5283875a4a0a59bc687166d) (q (ReplayFast.packedGroup 6 0x51c554865f16fa2c5438583ab1a520e3c1698cff0bc24b2a9d2cfb704954e8e00c82d1028234a29d0c1b3036e09f29b3c11326cd4e7e1429386a0ef06840eb81890ada1c2c82783b320ed4e1e0d0870a83af15b40eb9386a73b01bc211900b197a4c2a9cdc44517ed42de25990b6a71714f4467538787da06aa288c8c3119e144446b533f85a64cfa9c1d383239a2482984c43f1e2145a68e688fea28b115499e840f0dc2182c6774c5f8312317a0ebc0f70ada0fb40eb8c3f8e160a1631b8b7c83af0fb407d836d11d906668b482270456320207bc1d7187e0664142863921fe1c1c1d883e707da03dc6648cc104a63e7413f85e32113071c3004cc18c72481207bd0ff076203ec07880f7032e33040e385fd04864e2c7db4cc1a1fe178431c83b12112180496c8b8922890a160cc83ed03ae0ec4383916707ce0a1407c80f304a64dfc13e803703a232f49848b8911f50a160cc938703ae0ec438383ed22ce0f9c5988c3f01aa0a149cd86650c2a18cc0048a2300de33029cdc3b10cbe48160379152944728ac511893b25ca1c841e14285a70e0664903870703ae0fb41f38c3f050933061d8900b197a4812142c3b100de00dc8059153198232f4142865f0d324e6677b939391ea415a9c3c1a103314dfe96c80caa63715642ba5311876203cc129912104fe012c06541998ada06640d553038762074462b9201060506662b6904f03ae0ec40c481991f2a1c2c31b8c3f0cca332498d836d22194bb60db827e963314f429d8b1891b7473458148d9a5da236415f88da91b34c0c46c51f98b8a190a83ecf85090d220612586650b2a3f120ebcc3f0ada22040eb92250e160eac0d0922506da0f9c9c3907d262247e433293578c2a002283ec36d039a41d43bb93270b8e41f28fcd333262219941258feb197a4e32883c4b7220d075e0eb86dd07661c1c2b68881035606241b69076a393230c8e2c2af118937ae467849b119924ce4998973056e25b2499c2bd056226120ebc88106da15b438583ab238a068461f80d503ae37ac499865f21364e5482b41d796624bec0eb88be9bd70db49c7893314434e545108deb234714244ba4deb816e34846f58de10c3a10f44e24a218a1226f24f9c509130d24ce2b6870b03422cc449985770f921f2c7be88171f0215b438583e70756068459891a3056227cc8e482cf03da28828e4d357232e3f7c4d74a2186da47247f281711d5927ce4c49197132124ce250849f03ae2882440c56d187e2204912870b06d60eac1f381a126724e1c844865f23f24bec9bf910313e624cc6bd51f98ada30fc44092250e160dac1d593872112197c0d080d51dee230499285770f923df48fc538d8bde478a9bfc111264a044c69282291a394c962508960a47b46b4876914093e70aec6bd89f31fd6156c2ba92990f9147e61e18940a3470f0c4a151038a12258266ad1f911b124ce036938c91ef141447b488191021c1c2b6932491f309ac70248e182ca4752440cc3f0ada1c2c1b583ab01aa47141f381a11102199430a8595213648b41c782cf05a6335467486b9162a23848d1924d11f24e5471248e19dee23849c288f8910315b43858c3f06d606841f383ab238a035432f937f071e0b3c499910326fe0b3c58a888127264b9491e53939c0a4e4c971939784d609a46f553958942127c2828b28a727086c10e8d76a5cb128424f89bc91eb23d497288f2a72312e447d538d83fe165c9c6538f9fa6105c7fe85c706113bde77b82270452367a77bcd7904563bda9c6c06d03fe46b42c782cf0d3234229c5c2cf23aa0cf41198fb306094e265098664a70f4b64832537ba6f64e166c8810d1bcd4e0e24d91cd12454e062fc8fc4a137170484d8642926719949bf82cf1265471696c9050926723847768f371b22379c113826d021a23aa470cb3126f62384499855b238a126c1e28922a6ff4df43008d090b2e1a629bec5bb0b7e0c129bdc1130222348a499c921126624c42a091cca6f315449b29223091114462ac8510981b08441158ecc91f323dc4778c0d11f14dde32f848325e716f420e4c3f8ada30fc2ff92f3038e1994126863706d21c2a591c53f0a762c8a9bac05106114c6e98b931aa6e73eac373536f876648a48a68304a5e730fc2ff86650c2a0024211936f07560da4999824b25e618948f19371197a0a5464a5371879e0f447db52f386d24bcc126536f8ada30fc2ff866509221254210861500121c2c1d986f10dd644cc1b69333060e4c5c0d5536d8a7a14ec4e34ca980a632a29b5c6ad135528ae27f850514554da68e68948a6bf34740888d76a4030ec4900535b80da454a9acc2d102dd221e43f82bd110d4d5e8e689a6a5e3006c91fc3b3239e1bea4edca39148644bc4ed523d91ae234446788c326ae23228fad1cd11dd3f6e4ad912b12cd3346899923e911315645a4486f911221bc8978884994b00649ac4c3f8842108c24a84910ada30fc65283ab0e0e0dac8b391f519a2197c7ed845483b307649784fdb8b863f6c20f913326b533468fa8707084201bc24a84910cca17ec8638cd0a3eb2f5c06e4cd186d60eac1f381a119a214842a98487015241948298b891f1133468b39133247e04f4984802922a602bc6848cbd0d31329661f856d0e163294332862f0c6a3342652c56d0e160ecc827842300de124432f85fb218e) (ReplayFast.packedGroup 6 0x285e8148a1708b23f3c6139185002a01446528184942f080c9c7909b1446309c216845f08c2285c3214a23900e35ec1258a75273124fe2f785a08f6b2784332455593c2242c07180130ada108c22a842103560eac38383e722ce199430a8a89144642ec8f1855505a641dc3da893f127529fe0c98f7d23d924fe9b38e248f6b4ce49bd85730f6a1f2c53f86ab127d41de99c86a50d761ed449d8a2b1e5e2f043e490768f6b4ce49bd85730f921f2c3da8a7f127e423c49e4a7f9f021b9434188d09447170c8a6841f21364dd24f0c90b01c6004c2b6865d0cbe40a44f081ab07561c1c1f38a2308b23a4c96c937694474ce48b39029271e033c511923114fe288651092faa463159c1678165067a4df435992389447201c402807323aa29fc49d8a23272a040c0838d2093c3197400990290cbe242c2198421089a17fc86190d913c147b63e4857522d3044408581131a31436628284ff139d41de085857493c3033c9bd87f91181182e0dc89e08b3b4cf42ce860b24613c26026841a99ab2ac4650ccd523e92ff65fe8d3d021a36da598cc2708612a262408ca094ff3a4c9bd8b31270645a479b826d1bcd29de2308c2693c30e3c16991ec92170fb4416c0e31fd90f7e31a842325d905a612e861282030ec48358937060e074c1ef40e381c615b49cf92fd0cba20b400986550ca2038c61581691af604041d8865b20d60684485490f95124c2c0898d3c92171934328865d0cb615b4385922f239e4e4a416c10125fa038c1d8865b20d6193432886550c8a004c2b683ed0e160a14917923f239e147429c89e103a6071c61b8d0d0e8243641dc83d7121e242c9658ffa82034bf407183b10cb641ac32686510cba15ac0c480130ada11542478101105a103461b86df05a61a3c784482da5fa19742b6801301c6196c328864d08aa04040d083b120d61c2c91f91cf0aa241da080c3ed0e1604044164a7594fe29d427b8a7694ff140c27e8a7e995332a420c51ef8b42095c8f752fd8026038c2b681a10ad64bf2988c3b126894c2e5448e18a5fb4bf438552ff8c6e19926b5c6370762178424c906b0a3e117c91f4c0d981a367c1098d6aa5fb126422f86370a3e4a5431b83b10cca41ac2f091cea47b163c2184bfd8206041c69140e381c6004c2b68bfc995b14b428f84da97fb0684080c56b0e162df434a854f0cb61264296814709b5038e0d0856d00262ff4656865b0ad61264296870b0dd604040da85ef00ea038c8e887411a19040691e801317fa32b42b5865b2176197c1258d7b11ea0402656c65b0ad6126422f90bb0cbe108c22a85c30c861bac65652ed88aa32b61d9935d229a006c0288cad23a14b2e2509382a52b0ecc37d5089a5fe207a5a2cb450ae93be62ac918a9c230f5c94a4a43870e0df4182416983fa07fc1eb816921b10f7e1698c368203004c9b680cf11da3a3c1ec80d302022c5c97e893a820315dc77b87c923ea205c080895f07be0af48ba8a4297fb48f4009856d17fa4ccc708865d0caa1944326824b188e068438591cf247e147403a903501c61d946864e11a47a2ff4999856b002615b424c86650a3e117c2f0923f270d2ff60d08bfd0caa23b25fec56b00261264332851f08be068484447f98ff2089c6d08d851a462ff469e47f99c223b846eb87f91df142262f0856d0e160ecc844522f8766193432884590aa248a49b2922f25e2107291ec3ed06da33e447650898df6473c0db8fc311d941de8a68936a0d706cc97649e1876241aa416c3b1105a48a417b92ed239d20b61d8914d04fe411c1c4805126c5004e24b801283af20a4156882c81ef0f047fd406ba39a2782009c0f700260a141d8856d0e1601ac1298c2307a20a8c0eb84590c7243fc910827f0bc6101c84441d781ee41dc0eb856d00260a14385806b07a2051c12982a318460ec4988865f0c4e30ac91e8303059e42e291ec6150012051c0e883b1273a106c26e921305de3e22035c0130ada03dc142870b03ae4b2c32f8615001218cc313863920ee0f9c903806a823f01b491e406b828e30ac58a83b1030a01ac9ce911701fa106c13e84dd2426047a965c01301ee41dc0eb83b122a6051c03552b18a7e14f453e4b8d9fa61372009d07703ae03dc2b692cb002606ac1d5870707ce051c07980f90cca18540048185256211642a686310c4a2e3498582d111014c2e183868f261617bc215824b274f4e8c0b74b8d859e2e34181913926a32f4424252b18c2a00242ca92b126a209340e68b88a563180c9198642802715b407b92cb20ee075c0d583ab0e0e0f9c00951378a7e235a009c14725622c5496386650c2a00240c2806b01fa02bc65e801323c6220469485ef049522061c982cf226d004e0a3806b01fa02bc0c286650c2a00240098b150b2a3a4490984dd0e8210c41cd816505de22048d6924d11ea3892009c147030a4cf421086e10c1640e400952cb81ee197c96584590a9a3a4c910841320c94d4e25082b114954b2e2b680f70cbe2df438583e7075641dc0eb92cb01f2428c9d380cf006e4ea40a393ab1fd632f49a953ab85460e3c183868f26a54ea60a38aa922194e9e2fb85fb18c64d44684868f26154d461c782cf19d14b2e2b680f70cbe2df438583e720ee075c58a814715524b2c2ff841b0bf2051c26e806b0d1e03f40579350a597075c07b90770ada)))) (q (q (ReplayFast.packedGroup 6 0xe6c168923685e301c41b688f700264db42b687b50e1607640cf90291f6e13e432f80e3252a0bdc17887aba6524c3451583c30e9a207c3b582b31fb50bc6178930d14561dac15782b313b51dae98685270572141454742f19d9e356417844f9802615b43da870b11ee07647db807106da067c33286eb0c6e0f7c41684f914ea2c5c15982b9152113e6606890a85e3149c97b4071802615b43da870b11ee07640cf893b0cbe01c42fc933325ea4b5c17880d501d2039c08b8fc5218a4b0427c80290c2704f488344f98d7613e42848b2c89f34db44f1933109f10bc6814811d1f6e48fc309933480e324ec32f88f700264db42b687b50e1607640cf83b305e2038c664906b01aa03a408b91ad05020a0c8a681d1071e095c3ec80710bee108481f85a1239e1aec9504071a6da067c2b6870b0ed62c5c53a8a2b0fce1eac159843500e10bc649d865f0f6a004c2b6870b05e210843b5c42d0766277407385e10c022aa49be81431711182e376932a85e324ec32f88f700264db43da819f0ada1c2c0ec83db0766413c44085f70bf61dac0748117006e0bc43058d0885e30ecc34686ed13c20b44178905c93c344d424ac495058a39b425d812b825606123b5c11d0c161dac9a680ab073522069c789dd01aa045c8d687d9162e29d451588810fcd277681485e121024a5249dc7b50026067c2b6870b11ee07649d2856d0e160ecc33286eb247618bc31b862326da3424169916b0cca1bac31b83df1f6e35ec53a92df12174bdc767852683b30ecc07682a52052047482d81b50bde0db4856865f0c6a1bac31b83df0eee201c068802303b123de009819f0ada1ed438583b3028e2df434a82850a9e137431a84db195a149425784b304061ecc06a80e901ce3f8c184830b06da0d845c4840f105b20b429e89c9134e44bc4a7482da6524b742ac882d0fce22044ed82af0a4d220615982b9151a126c545482d96120f140ca874d103e3f7a3fcc8171fbd1ed60d280128f571eac75882111ae91eae11391f08c27117c05586128efb01ac2ad859d8b3a15ca310c0db1df516763e48817234d161637488130f0a2e622aac0db1ed5149e528912f148d144699986008603041c081810b1a410766613842d1cf9038e1d8865f20d6038c38541018a5214cc24c40e38cba40a42f0865f1ad6149c91f4071958644bc56c401383b220b438383ed07ce0c0428880710762196c835864d0ca2195461580e300262ac46bd934711ee15540808143028e04f453a842d207e00a405f828282030ec4835864d0ca20614080930300e6097c9009107246640fc01485a1031a32f22aac3b120d64c4447a81d31c4a168433990568a2301c41d883010cb641ac32686510caa19140ec882d07da30ac1f3870701c6004c22a8421084a124c2478ab11af64d1c288840723b210242d086df05a618841cd903f097204f40988537029611fc3d587b48a230ec4835864d0ca24c440e9914d0b42051c347810086030764038882d07da30ac1f3870701c6004c33290ff20922ac430a8d7b00124ac41808511220623da288c3b1084611548c782d3197a09d418185871a650c061d88025036606e49d0819b0605076603883b1002615b432e865f205241ac2f081d907da0c0466491ef0c16180436f9075038e01f4988858521850c062b680e300e2004c32e90290bc207641f383ed20921c1c1d8865f20d6080c2198421084a17ec22685ff0ed647bc3058ab1197a430c99d933904aa0ec49bf931103a240fc09e813102960c0449d8a2b0ab60f3453f440d8226044468c4301a6f61fe465041d98762197c835865d199247bc2cd923f0e1501c60ec856d0026038c48583010cb62df432886550cba051c0c2870b075601c412f910702c605947e28d7b0496123c3a08e2511ea15343958489110244e2038c147030a11542108425081a103c2889355049630dc34780708a234e8c69482cf02dd0c060a381852052080c03984db09b21a5434b868f0e160eac1f383010a2215542b38c27085642ec22f934e8aab1d04039880704963f949d34511900a431c2b3933324710c06203844d081e033c332859d006e008c8a2425f80e610c20ecc5550ca2195432d864513c2242c07180130ada06ac1ee83ab0e0e0f9c8b3933903b2097c3958301085a1df43078cbd186e311c0ff8d7b0a2223de6bd890f19411df62438f85049a07fc6bd87b50a2323dc97182b126a63fec1e689dc8603196c39586510caa242c07180130602183c65e86b706b630dc62381ff1af63f9453a91f513b64d4c985435b803a00540644301900e285a12fd38f019e288428880cf26f637aa0ecd3391216459c32686550cb6191407180130ada10cc22a8421084a124c2478bfd08ca47643958409186e0b4c65e860f04be008c0ec8301127628ac1e691691ff50c0616e8ef726f6288c126824b06023edc187835b0946415a0ecc2dd030a0764756814b02de0814187877d0f5728ac2ad83cd20791df69bd835b094638921adc7ab0f5a1df4396835b010a35e25fed14d019e154c01b8cd1226645524e0c509138114460678bfd0a2101c60c2830700e20b3c9ac4a239dee2ff44604a179af6092c53a87b597fa32822aac55513c2242c07180130ada1ed40d583ab0e0e0f9c99c8a17019e4b6422c80c9184e474c4038d7b049629d466a93252615) (ReplayFast.packedGroup 6 0xa8c675828d15851d0e3708533073214a429081b30e86172c80d8b808e87311c626874318e9311e37085330dbe0e6429485210366311c80d85a10bce31ec3648cae98f719c43648d0a988f17142e487db0baa30363678c688fb71f6c5fec6cf19f52ee63648c6c97032e045c8c6d30d8e323a5c0cc7d0d92337a5bbcc5917b22f0a5a6c5a90b4e32aa254c4670b5e2ddc2544b4980ce08d40504b2d84d6404a04bc06104260a2c04b4b0984d6372256cc067008a08c40504a918b8e24ea2f4c5dd0bd2091a04bc5d5012d24de1e0853f126d182e2ad860a951f0d3c92d4a8d88b23f5a0e2c5b703891d46135821d0ea12a2e17b910491530c4c4544a8780a218ae0238184858318ac1604a7f9bde040c7114a7580622e423f7c05d042201fa01cc46d00721fbc86e4a6784d605d2528ce051de60b9c71c413b8276462a515c5592112462a511c2091ad128862ad85751fee2eba50cc52d0a3e135a50bc5250afd162e1ad858a93c7278c6ae8d7d041235ba4f1c9e30442085473949e39d06082c75c49e193c2089c10e8e8293c3357410d8d7c93bb15645a244058a9a135a0e2c1c5080907fe03381fe93b70eb48a8493b8a8e3e0a49bc3a3173222243e587d51f021c7c81b86c507c1242e1678361228520064009036826f0b4c09b4679875e1c1c37c463b8aee11dc9454629a26e4e2c33c86290bc218d433246298cf214ec4688823226e4e2c29c86290c6a3a4c86184110c763e4434591ee8c7711649bc835b166118a64118407218618ec31485a1200a31ea33cd38b0a76234489b88230a72179c24984590dba18d432690c3200a10449148c3706fe0e0c33c904091ef18a422d48bd8c761a4437d48a7879a45d2440c39f251121be2ab84ff0ae520b603691f68fb30f2c44444e98abe13a23dac36718fd1eae1b392748eef0db43bb478f8a7e34123bec0f31afd1dae16c92a08caf195c8514759872a002430a838305051bc66958a868ddb0f1c8cf460f8296299a041c3f10105182e29f88a68b3b01cc8d54535881e42dc0144527843e081c76344958b7644021dec3bd17710bae2ac8ff90ae50b460da938c8593361421b8d9e83fb0c14001830283b347344d7407187521b9a035c01300e2196c32a86510c9a01ac0ec84970ada0dac38583b320d60d8408e819f02fe0f6c641827314310766038849700e2196c2b6806b06d61c2c5be865506da0d840fe864d0ca21974009811d033e05e41648459245e4d942a8842117a248fc0ec886e859315b41b5870b0c1e0d841ed849516fa0ecc1b681fd209e0d14322936d01a200940c6923f05d632f428e851b1f3213d42ac81d90efa276c515930d079a1c0c1d0813a83b34c6496e876b05664c32035c071092e01c4009856d023a0694035865d049a073432a8c2b0c1e311c12593550c9a194432d870b209e07640f982d1059203447f1842f88b24d92164c3b3031a48fc2d091cf06624d820ecc6551f6d01ae0098071023a067c0d2864d0ca2195432e865b0ada1c2c82783b316fa2ac46bd855900d641ac05d80c501824db40ec82cf05a20b242b991cf00524dbc22a842d14e90b263e48817076641ac32a8029085a3f6a0ecc3b320d60f6c8e7923f126e148c0e9827303b101ae038865d00261954328864d0ada06943858ab11af60ecc0359229261e473a035c01300e2047432a860f033e197432d86510c9a15b40d2870b156235ec2ac8b7d0766413c9b68535002e00740118025031a473c91f851d0a3601ac1678d2907364dbc0b883b908aa0cfc3529103169101ae9b6860f0ada1c2c1d9904f0c8a0f6c1cd8cbd05923e64217817109ea15644ed806b261a28ac1d083c1030e149c8d382510f1d01ae2ce806a885f4db40c2842f02de1084881453587664d340688387092913e61be833c892b0ecc00d804d25e2012c8e785230b9a2e02248c0c5169910be2ac85730f92205c8d392f687bf465c4b942f183a20c0a168c13d02ae06120ecccef197a10bc81d40e3803a005406840c38a0a2542038c56d0f6a1c2c1d9904f0026067c47b80c326da01c4167836101c6035407480e7022e00dc0ec81650c2610840c2938f028600a40da88bd24764ccc9a5860b1af50766009856d0f6a1c2c47b80c300e20b3c1b080e301d2045c01b83b3209e076431b8281050619940e8838919fa0ce43ac817123d50766009856d0f6a1c2c47b80c300e20b3c1b080e301d2045c01b80e701da076433282d125ea2012168c3610ada1c2c1d982cf26fa413c684868d0dda124424a41d98ada1c2c1d986eb247648b41838777027a00a2071c3b3023a491c07180d114ee0762071c0e325fd07661d992472052034401280ab03b2197c2f08cff247d07661d986650dd648b41ef88070495030e22c863526ca154474980c30cca16f4226841c80e31ed4009819f0ada1c2c47b81d907b60ecc827807102f20db41688567085a184c215842105e2039c08b8491006e3e5401484f90cca431c30085bf264d13e637892bf23a10bc62158567085a0ecc8148203023a309c27a853508be1ae47ca923f197a462486b42d180e20db43da8013033e15b438588f703b20f6c1d9904f0d760bc406a80e9022e00dc7ca82d10cbe13e4664828105ee4a5428e8d0d0bc247ba27cd36d0f550b461ed856d0e160ecc82786650de2188c31b8c95197a)) (q (ReplayFast.packedGroup 6 0x21461647e38ebe185425386e10dbe06cc33285e70b4217243f18c690d9a31623f1c2130baa119c2d285f50fc21f7c3f18faf0f1a1ea424b8b77188e128c0858bd29837305c37086df03662d7c5b385e70b4217245704c178c2a1fbe322866485ff0bfc3f74b858422043402e91309017202c5c2475f976e32ec6098bb719761b8429983990a5214840d985c920361d7c66386c918f1305637086dd23f1304e66286cd196d30361e5853f111130264058cae980b05f45f447a58b921e925fec6df0bda0cac35c4ac382f62dca005c04f00151e9604286df0dba1e9490986988fe70a3452547ad810a1eb45f585330a42120a3d6c0850a6614849a88397070a1fca253c433094e2b0c3d68c01062e10cc56187ad010a4c841cb838517f930060429321176e0e5c1c28c9f17fb2f448af8fd29587129c5db8ac3193e2de65db81b30b9624fc62e808517a208446004ac3894e11142238c9b16f21b04561875f19892de629481b30a421b8429983990b96406c663480b8d921b0463a875f19551eb65db873d16bd07965b38b4b072e0e34151821303c9129e25383f7062d129e5db82f5997608ce21a8cce83cb0a34523408583ca0bd411980850bde31fc25387ad18122d7a3d6c43f086e2d5a253cb53193e111464b408583660bd449f85c9010a08bc1198cbb18f21b3c662412796f2322c3668c7c810b0bd40d980850b9224fa042c4a705ea08cc0d98bfd024e17bc63f893f0b46081408987ad0946021423390871a02327a3d6c80b0f591f6e01990ca824f30145fe84a705ea08bc1028c0d0b8a321409387da981b0bd40d9893f8dc21b7c49f4c0585ea08cc37086df0366339c2f78c0c97fb129c17a822f04661b8436f81b30b9e31fc6028bfd181a339a5fec2f5046608bc25385cf18fe06cc60286e10dbe2ff4606c5c50b412ff65fe8c84980b3014605cc75193e1b3c6554c058b021e56019846720321e543d481130945129e17a822f0466079437086df03662d7c5a785ef0b4217243678b6a85eb129c17a8b4d98b21b8429983990a5214840d986c718da406c2e48b4c977f14a40d985cb0a421b842998399203631b43af86c118d12d363668c68824f044c0934aef8dbe487239ecb5708822d6a17ac1e505ea129c39e8ae196d61d0e3668b5a8e7b1d7c57742f585ea1e343ef8763210e129c2ea8aef040a1b7c36e87430e7a169e2e586e10a660e64294852103662b842d38cdb20361b1c68747438ebe01743a18b0199561b3464d4ae195c211142fa4ae18dc214cc1cc85290a42331480d86c1198d0bd602e84a7040a0bd42228ab997b209c4397ccc3092e2efa17acaef0dbe1b7439e820500ba129c17a872f0fca421c3a1805d040a129c17a827117b2329c24b8bba8e5f2d34102872e8ebf1b7c36e873c85eb017425385d515de08141388ab91986044c3af82f705ea341c5f885a7005e054e2fa81530fdd1d7e02e82710b961b8429983990a5214840d9875f2036342a3afc05d04e21b7c36e86c10ebd2ae62f38c7e8ebf2c04683473d85ee2c02253cc0515de08f40f28b5f18ba01741028cbb02262ae4253849719d5129e36e85d9051a09c439e875f07ba1ea4253856d0e1633ca55ccaef047a317465d86e1072e1b7c1c685210dba06cc1508bc702020a2c2f38c7f0b42327c2e285c9039e339c8618ced08ce2b843428ab8980b2bbc11e81e516be301464f8c09887232ea602caef047a31740f28b5f040a3004601c36d179130061308c7f00ba179c6758cbb02260ffa577c1e5176e092a573cae716060d2c5774bb7836616fc5d6c6e10dbe448a5c2c6e10a660e642948521203632ba5bcc6d30d9e336a562c02d005e2de23c8c05317091d0e21f908c8bbf1b7c2ef41e58dbe0e341c98231047605dc19c921d03c90c5e3a18c9b086e32da0f2c23107260e3411d817706720c5c0f28433047e01141cb85290a5e06cc03484f51ee60a8c080811902fa04c401480a91c4a110462c8c7d19be335c5c98315051a044448347438876110464b4317847e08c462e81e5047608140bb831718ba320460784330e86125c67585d902fa333c5f48e9b09c613948428cf08e8731746408c0f06260e4c1c68339072e0a8408086e10dbe14840d985e718fe168465d8c9f0b8a430c673846715890c5e146831683cb08fc118823b03ca08143c8878d190231743a18177181d1d0e031831304e2078c18bcc7b19d507963c8878d047608c410287430fc23ebc0bb83170baa2f640f28063223e09c45db8497190d07966018bad1816079460d86e10a660e642948521036617ac80d8c7f0b8a17246028c13182e311c60441e5862a0794146849718290c5e0bb8231180208ec6268393071a0ce4294852f181a17ac6368c5909ea139418b809f161d303637086df036616842e48c0c95871b243638c7c8f231f7c3c8823b046208143a18ac298ff1b8436f81b30b961682623c5ad097e119c1fe4ac3847e08c411d86e10a660e6429485210366311c64f8ac319e2406c2d185c50b92333c6738ced097e0ff42338cba958708fc118823b19021b8436f838d072606cc352833b158616842e486c519d931ee1458497178d2b0e62e8315072e0e342f382a319d60a3404f8ac2988f317464086e1072e14cc36f83990a520e3429083930366172c227901b0b4233c419d85e7062a) (q (ReplayFast.packedGroup 6 0x33cc67185eb001631241c28521072614bc12090c72102060465984d71a262fec18587ef01bd0206006808103062dca040c741183a0034671800b189200c4112805b088e0204391878d17fa2bbc638830f03d100360068c93010a177c68b86cb19c502160428ce2801b183c5b9800d19e60cec0da893f0016312464980310d9e344c2e38cb3087e1704681880702ca307402d8326801b0cec0da893f1926002c624860f16e6088401885bb0b7a344c659800d0eae1e641478ce286770e341c9833b0e820ce2307c0690c1d295652a834f14ad183e3078ce31ad6324a307c60f18e206d449f8d6d047216e485e90ec9adb183c6388d6d19c633cc2208cca9adb06d449f8ce3010a002c6248c9304360e1436e8393047216ec9be8a791a261a1452c4d6b8d96345a307c177071a0e4c0ef833915de30740ef8ce300163124649821b0a5214bc68b84f509ca2014122860e9abf163c35b4d29871a0e4c352833b2029346625784d69a1f0a0c13f80a91f99342e1c7838106051d6e10f82690eb5342605e93489a0b171467a4d01816a00da672cce51a02379c2338de29a0311ac2368f1099cb3cdc6f984691e3d337e1ba83e08c770e7c31d4a6186c2298266acb990f92205c668c5590d56462a656cff722b9329696d829105d5328610e8b6686bb0f3c1ae4c958a0a4732405c55910150d761ae914094431aac5104c7fa0f6082c1128ed698f70fb412648199032086c10f82071d6d31b607682a486470a541914c6b801630c461484bf188123e600588f898030e5c6004c479f2e465a621c21d040e087c6b64c2d9cd608446a94c1b84d6373a60bceab042639e260ac5a9007e087c7d14c0b81aa1dd259bcb37234d302608b80369803002c13f47ef897e1fba5f6c00b072e0e1413f4beb8f461f3a400c3550d0a1a94400447788ee0f825e9d1570f952f2e8c38338977f3abc1038edc97733f042b84bb787ae310a1bbc3b50c6e1bd2174c3550d0a0e8c7cf82e9102a0ddc6354ba78a9e2e46383863723612de638387c296ef3e1c9014b6f87822dba56ac3ab15a92dbe1cf928525152da6165834b06392d36356835103c23aea59ece750422357a596cb3d17f12b56167835d060d2b16167835d14e70f3c19c490d87960baa470c3c1111120ae3e58f810d11202e24f85748adf3fdc2b747ef8982393a3f2c23f03b51f760d180fc8fb73e5c44747ad843e081c76647a587a240823cac3d11f391d7e2d88b2c8ea3152c3a1c5630afd1cc60bb8e5a8e5b09a46f941c5807e0712392c36111c116d63e58b988b4f010467243278b621d42191c3270645129e34a890a812311a404843ff8b6a09a4398912685ff13648bd84da85ef00fc20141e58bd6424a070c05300162f5c7b7400b80161d7a042cc930da633ca005c0e118fe17ac005402f99a61b4c642400b805e002c5c8872519a60bdc66b865b19c5002e0f2800b01c2172c04285210a5e3ffc17f42f78c8a002c04280e1089e4c8408c810083cb03842e59097001500be00580e107ee113c600400b81c207945bc81b301c2172c49f802f177e038463f8085105607940d985cb0456044c29485210dc214cc1cc901b005e0bdc39285cf094e0174005807f210e1f942d341e5810a0384415802f05ee2dac5db874316bd00be0708c7f0b9602143708533073214a41c68521072606cc0178b4f176e24fc80d85e716be2d2c19d8b6f062a0792017c0e118fe17bc0708b7902261c9404285f1033200bc5f585f10226038463f85cf010a2f4413085cb094e1b8429983990a5214840d9901b0bce1cb43ca83ff190e2b5462643ff9772017436483ff1a1500be04280e117a2098463f8c610bce01741ff8cf6801717c407085cb010a00bc3ca8beb00022fb4364800b19091e5607085cb010a00b4562800b0e591c9630a87248e5b2e5c5d386c9170d1c960708c7f176e179c33244cf80ba044c96a42ff8016136a070c1b305fe24fc2d180e1176e1e943af84a7099e1e5464f44cf81c21e943af84a7099e1f6c3cd872d045637fa267c1b305fe24fc2e48bb718160bfc04290b90656302217fc0e1176e1e943af84a705fe16942678c51012e01745dd87dd092e329a267c75f01c2129c3d28bb705fe1f6c7d787e116d22d3217fcc9f18ba00cc2d7846702260bfc80c40e1976e1e943af84a7099e328c67380330b520384630815384321754089815281c3133c0d986df0dc21eb467b85e70b42172467d87a5194600cc3af84a7010a03844868bcb0226016403f87251f5e0a3c66947ad899e2edc3f744cf94e62edc3d2875f0f5a129c04286df03662fac2e28c15231e24fc2f3880b08d22e5c5cf8b830b52133a405c1b30b8a2edc4058c9e95ab0a345c24a738f4a01dc5db84550f5a129c0428a73121b2edc3d287ad0dbe06cc115821119ce317460a87e38bde463a3d2cbb70fc624343d686df03661e9456a86cd0d8e33ec6878c150bd6463a56ac6e10a660e6429485210366334c66d85c50d82406c66f490d8fc61d7c3d684a7010a1b841cb86df071a06cc6738c9f16be2fac2e28b97127e16842348c5d0bce044467582a3051a2b5404d890c8fc71d7c25386e10dbe06cc60b8c1b0fc6327c67585e70b4217246768ccf188e1e5c39d817702fa060c6078be919020b9486a47e38fc6326c0c186d318e91f8e3f186150cca) (ReplayFast.packedGroup 6 0x8745af820718ba06045f48067036a327c1cb838d0a4214bc66784d909822ab413482ad172e2b5c32d8091054d02e601c8081193e002c61a85b7007e000437086df0a421b742978ccf0172190c2328be50f361c640e182dd0d3633b426b84bf05ba1b7c36e86a1165e1a1467640b98072333c0058c350b6e00fc29086dd0a5e17048f08ced21321e6c38c91b703850206000800d00161b8436e80811c0a325c01f85b7043e196c66185d101720c5c3388c150fc211947d78fa90c860bdc0e185c1097a46dc66240b98016381410f8c97007e09843e28fa90fc20c5c338408183060202048c041072614bc05490e4810300340008235086e16a400586e1072e14cc1c285210dba02e4242827d0c86170432d81bb006608ac04885d10ce2301c3f08b7f01022e8a048c00b187a02445cf41bb83762d9a05cc00d000208d421b80b90376196c5b341bb80162d1c10f803f0b521b8436e85d10ce230543f084651f5e3ea417b81750386098432185c10d0e2daa05cc00d0072000411a80b9036a10dc2d4800b045606ec32d8c3d0ce21f847d7893f2166170463541bb801a00e405c8113045610dc32d8735036a14cc36f8529127e0b4424c85c11a0e06ec1908bf086771ecc55840b9886e002c2998529048e0cec6108b4b043e044c479865b01710cee21b85a900160e5c1c682130cb60a8c525828d187a2d9c01f8152846b002c61485ab046a31440c18b53051f11140188152846b06d449f85c1160107a60da87e282f701041c9852f036a06040338b4902f604c48c440018072002c1cb8533070a148436e827f0906000464b8c29193e328c0d685b104d6087c1478aaf1556225c51e861708d62e2c0f4824716a62ff40188caf0f8a174c353858c83d308d40f4428f862e327a0f4d08318a2025c5dd40018a4214cc2418039001600040f485cd051e0cec609833b00161b8436f8467086e037c45d8665188216842f286c118890cee0058397070a09fc37086df186a32ec1358467113230cc332428f8a4214cc241800b072e0e1413f86e10dbe173c2d0828f186a32ec135846711310a3e0da85d5062e315423388ba83d300e400085210a66120c0058397070a09fc14781e90ba6175418b832708ce2aac1358c4517fa3082193ccc717fa3152147c00b072e0e1413f8039186a32ec135846704662aaa0f4c5210a66120c0058397070a09fc18b85af0016037c7028467155609b45bf81e904560aec5a3811b126107a600586dd0bea3e8c3f0803d1f5e2f6c1fe82f9097a1a7206fc5af007e09ac38b400180161b7465f8c3919ce00fc2db821f086e037c0008ff10fc23ebc7d482f7038612f416e869c8003174c2ea800117fa318206fcce700161b8436f85cd19f6037c2e785d50b4206d463040df801630e42db803f1fe21f84040cfaf1f520bdc34381c28073003400586e1072e14cc36f83850a4200e40da85e3046e2ff42d0865f210216f432e827f0906020441680df03d20a3c67d80010d86334a147c00b051e310462286c318610a3e1358a3d15560874233846d16ae420c5c741e9995e32ac3618c9a81bf14842998483001607a464b8c29194609ac112908301be11ac5c54225801630a464b85330a522d4c10e81130f6623aa0f4c5210a66120c36f86e1036a16842d18bfd03d232fc6628cc70cde330c0058e05035a0fc430285d70e1e1fa43a790dd14ce2e3c10e908316ad07a621c843519a6119c5ad80df8016420c4bb826b010b09b45bf4081801a19740804039801a19742f080850cbe42041cb838d0546178430085a300160e1413f85210a66431c241852f09ae020c0348b3101aa420c06f80391c0a1cbc0f48c548073002c01c8c3d18ca33dc0408ca7040e119c51f40398a5e148426b800b00720a340f48c6b187230a42338adc807331846288b83086a00e20f4c207051a292c2838a4e81bf002c66b8cb71862316466d8b93040e0a3408883fe81070e5c1c682a300160e1413f80df03d2020c1128cb708722d6a112c43d086a2d5a041c225051e09ac04187f318c10a3e297852109ae002c6108c6b051a2b5a112c52f0a42135c51e8aad010631aa0f4c00b072e0e1413f8c3d19422d9c66b8cc30102110c51e408580160e5c1c2838d0482197c151827f010a2d9c66b8cc30102110c44a81e8810b002c1478225186231645ad808519a50a3e0058e0518aa0a3c65f4225801608945a58b4716c60a3e146826b111607a2112c2050016110c089822518c230e414685d900ba44b453a422583d2002c44a88a504d60a3461041e98bfa2eb206fc00b192e31446518b531852329c042c26b099d020e103821d169502060058c3d04d633da006cce30102345c294838d072614bc0428cb3001a307427a84e5100e31c41a18319161e10ec21e8cf31db22dca006c08519660034041843d1585020e03980811a2e1b1c67988050bc21b8436f80df0106168206fc5bb0d86344a042c081010a178406f8d16810b020468b808501bf1b1c67940858102345c00686e10dbe14a429785bd2076168421884f50106431c12080de81071ab40b288ae8103003436f85eb0e8230740408cf317fa177c35b8c7109c6018c042808306ce431a041c30f19c600340058c49196616dc041817f17f502160068bfd18e2002c624820719c6021406fcb730886332a042c00d0102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a220fdc2531f7a0a847c98d0504f9025613a82790735022e04a808b0051070e34a8f828377094c5b08f9c82f71afc303868b0c8505863038c3282a7048c18882cd0e7e0542093c53b0ae504060ab81611a11037e025827705fa46fa05cc23d214d029e0238069089e10c484b84d3083501fe0278cfc80cf01143f2405d8a7e1564444857306e64dca019c53f0b0900be02480a6801b011c20c400180660004370802f036a00345c081e5024d00fe876833d03f5003602e802f036a00cc000800b001a30c463e8c9b044624fc01f87a70fc219c466b8497196e2f0c08584a3024e119c2e08cd2807f002c618803f18fa088c2d58fa902ea070c03385c104d6334a006c0330002002c00686d318490036017805d00660004006807f043e02e463a8101190e037c5fb8b86820331d400583970a660e14290865b18f2321413f848304d6119c55540df843e321c08085d1221d02e62f8800b0a6614a45a7824d156231e408987b311e501fe369803280bb0004019802f00ba1a04093405d836a017463e8c8b087624fc2e38c7480bb1b4c66d8317036a1b8436f85c70b4217b45c0402f806602e403f80330002002c05c86dd001a0e141c98b81024e00bc001830320c100be005802f0da62d6c6188c590b5600c40a98cb6805f002c63e8c25169e313463a85d500ba0cb406f8c870cb600ba05cc001006605dc1c6839306722bbc5c040978dbe148436e852f0d361a742e384d881031a7483084d880cf31f41718cda8067019c040803281074ccc8b04033801a000404b85fd0dba1b7c05c9255012e16f42dc858f0cba1484299848300160e5c1c2827f0a5e135c0418ab100ea2cc407980ed046600cc0bd81bb030a086c0cd8085148228fc1fc8224806714842998483001630945a38c311c0a30a461c82270226110c47a8033095108ce041880702ca42e20ddcc7d18ea10f45a7417b80160e5c1c2827f0a5e148426b817b13c2334c6428ca31c9a33ea0bdc6dd04d62a5451e91b70436322a05cc38507264df404bcbad0b321442040c067000214a41c683930a5e05dc0be80810082046c84e83390bbe19b2040c00b072600041c28303001a0e5c29985210a5e09f432f8085091202045e684d9017216ec04b8a9515320fe464d8cab09862f8a04bc00b012d02e6297852109b21b740058393070a0c0c36f86a10172025e04b8c2518820b945ed40b9911a2eb204bcbf505c60b9c5ef40818a4214cc1cb8385001609f4042848912ed019e000800b070a0e4c05c809725220914033817b03760c0c0058c35072e0e141c9852f02ee02640498c0f026200a40408b9704fa09a447e8111197502060518ccf17d2002c61a81ad01522f1c02f9115193e02047d68ce704d632ec08588fc837705f405c417b8172002c61a81bb1901025e05c800b186a320410d809702f606ec52c417b82f602e204bc0b9001630d4640817b012e06ee1708c0482f7002c1c2839321ed025e0058c351902086c04b82f5193d025e0058c35010228dc1358269012d02e6005824d16be30d4640821b1976044c0bd88f30376317405c8d2919e106ee2998529067502e636f838d07261d042f583390d71025e5cb8fad19cd0246005821f0426308203fc73d088a111c65b4039a5de1e22016c21f040e3172000c183000200e4006800b005a01fc04b8091186a09ac673409780162d1c1358b628123003401c8001005a01fc048800b088a025c61c85ab0062054c05c8c60812f0244222800b0b4a09ac0dd8c21012e199424b8bb08377002c0da893f0b8e31043608bfd1889024647c8cbe80ff002c03f81bb1c0a2d5c10f80310f8a1d3c3c6809118aa06d449f85c7182506ee01681bb03d3125c33241bb80fe002c040802d03762d1c10f81e90173201c2f78075017107a659f800b072e0e3412382a109c22d2a05ccff31f8a14a429780b88377002c294852f088a08ac51e82470cca01d440385ef0caa3f1405cc32b065213d203fc0b9005a002c61a8cbb19ce2d7c2d88113043a00c480987530eae1db43d49087058e0f7403f8465094a15b4827407f809a020403f8bc7022e414203fc00b186a00c410e811300b201fc0bdc443199d02e601680810a6614842448085017232ec6738b5f172e11ac08989050fd6199205cc02d010a148429984890102002c05c81bb043e05ec5b18b3b08d607a451f88990b8e24fc123417b888a044c0bd41e9810a04440bd844515c106ee0058c39168e2dfc23584451555021600581bb010a30e20ddc26b04d22e6a0bdc6650fd6240a05cc00b1c0a2d5c5c7821f0c921d3c3c6809118aa06d449f85c7064e1b04662409180ba2ae2016c08100161b8436f86dd0b863eb4321865b05a2091c048802d1c0a2d5c5c78cc318aa0434146875a805b0e5c1c682a30172084c01640b980162d2c6108c6527362e0a016c00b0baa02e40bd8b47187a2dfc222828d005a2e120bdc5ab04d20a3c59d40b9947a28d4222828d16cd02460058c3519762d7c5cb8ceb18ba310c0898269241902060058397070a09f47d68c00800300e400586df0002020461a8cbb193e024413080b916be10e4089821d0ff601740f48c5c81730e5c1c2800b04fa098461a85b7007e05ec62e820720261d5c3cc8181199e2fa421a830c812300e40408c9f197608cc01c80810002003405c800b186a) (ReplayFast.packedGroup 6 0x219c1a188490a7e13fc400422984520d845b7884885db3eac437422989c608a40a5855f077e21ac1d182ed10920d5417342ed90d6164c2cf81b305da217434c8543095a223c34184fb0612203c09984c885db06e40d9814706060df41d8883f055e0bb442143178d063c2a131c263062e164c2cf832d06da1a6a196c31706ce0cb41f4831710722134431836d16d22122196c32d04c60ff418b43ff8786427c8d343fd8dba164c0da801b0042167c0d9836d02fe060c34f82470a9e12bc26c86ef07fa19742b384d3181242ea1fec6dd00361bbc26983830df1098e13183e9864e067c411426384c60c9c18b834506ce0db40bf83ff07fa10341f4884907fe213441c8b6910ce218c2ad83e10f161e1421f885d0a9e3e0a21fc505024d0ff61fe840d834e208a1ffc3bf077621ca1fec3e910d60f843c48f81109246d443343eb8a7e15ca075c1b5036e0f6407543e9873e0e8444643e38ab21c0a1e9c42109750ee62a5837b8e0a4322193c025064e21421b1c6b921290cee3fc8786862f0c5c196c26310460c9e15e883e85db06d40db8b7084c700944284139829e395a012c13906d600942cf83cf0b321ae413183d1036a0bb41968327169a21fa196c1b50366220c35683511d76081c7424327855a0ac419d42eda66604e40d9802506fa06e487b4263827200941e7837d037206cc4488263110a0da4181817d2665098e1e783d1055a228209cc02507a620e401281a50ac2061c1e783b90b32167c0d982630d720f8c0d482ed064e0cb4658813910510cb616587490e9a0dec40f8fdf11350c9e44882b110610bb644682b1105d098e01283d11116227c1e783d1114216642cf81b30d721ab41a58263037a220c1b7813884c70f8c74241d385220a3470541398d5a0e941a586ed04c63a12012c139065a074c0d282ed0b26167c36e869b003600940648849060233140888ba285db164c2cf86dd0d3606cc193882f1882000468981bd07da0bb441341d3865a164c2cf81390dba1a6c0e98d130e1206cc19685930b3e04e436e869b03a631040da8c69040e21fc44e8001111a226c29f85590bfe3e7c948880906c6205c8348890865b04e41c286dd037206cc1b580918606051c8b3402d836a06cc048802d186904e60db81b902720ebc196438d836a06cc5df4139907e0e3409c81b7004206e41cd83e9006d04e61f5838d02720fa40d9826d18350e76136839c87d3006c012811b01910e761358dca871b04e41c683e9266620f41d583e926660ff400d802507390ff62c9859f0d3606d40d9887f03a60c821cec26d073a0694064439d836a06cc1358c2d041e370a1c8cd63042239e21c6c1b703720cb61cd81a5065907460da81b31ab104e60048f9502720742190c321167903ae07582a086e739bc1098e9c869306d40d98c1686031a1443541d79d0609a46ec41d1875607441f483eb06e6075c0d281b3105205dc0de830110620d2474341d783a20fa40d981b5103206dc4f18659054606940eb4373834a20ba0e8c1d10676026441141d1836a06cc0e8833b834a209a09cc0091f2a0cec09c41d187d2090a09cc13903a20dca09cc1b5036604e21b9c1b5036e21fc1588b7111050cee19d81d110790cee19d83e925210cee1d5839d03660cec0888e0504d206a40d083728677006c01280ff019209040da81b90366027c5e581a902ee05f419d88670942215219dc1b5036638146e88dd51b820cec6df4373913a226c305887086770b84454432d8036008401280c9006d0ca60db81b9075a41ac9ab839a864f20dc342882e864308741038d7080af0eb400d81b70366009402b906a862f0264999430d834620e2180c1b5037229ca17bc00115190bb62ff9290845316640da859f0d6e0cfa0e9c88d0d0a22720e8c2bb036a06dc15f82b51126222c1e88b70826f024c0e48242816b1a54885408583da3f92017c301081a34ec0868db48027004c3ac83d104a60eac1c88085016a0c0a009c02f07a2094c1d58f951f12074409b822903a20f440178253075632f40428d1507de09ec18485c103a6045c32d86f123f6004a0e9c2a719ea0a8209bcf7903a6012c09b422983a20f4412983ab197a00bc7ca83ef0e12308c60c81732092045c46a41d1805e3e2c1e88f8904a60eac7c6827d03a208a45c480f3249508ae85c879484530eac129827d07a200bc89085c5197a3e5460c904900da1e52042c253005e0eac1e880851cce1d641cd408587a2094c0428f79075600bc176839b016b02d4037807505410216017861500123e2c1e88253010a163c31f8321054208a485f81a505e908a604285b902fa30aa0ccc199045608a41138d5a84570664740822b1aa5066610d924e810b0f44017861500123e241d58f95009204da017c3ab07261b7436f800b060a00bc60085c10d320eac1c9800b06060f441cb802f04fa491c1f7814105ed00be0d283ab0726002c18183050dc20e5c29986df0a420f44042802f019e0a9c15090350d7e485207ac2a71a5603d2042c3ab0726002c181830500021b7c36e817d028e1a649be85c11a220664042895885ef002c1cb8c0104fa196c37842f5803a005406542e79672064a172c14712750b8e1678361060d0b4612d88f6858f13f42508576851f15041fc847484eb16ec7d942358aae049a119c55b0aa908962ac853b0e36)) (q (ReplayFast.packedGroup 6 0x24dc29f83e10d961b447928ef88d7b18e47d246b18a7a202a350c211043a39da325c6b111c11686145806103c507ee2e086090059001600281fa89470014251408b800a022a080c0050201058600281608b3f00146874599800a34220f2c00503c9164e0028bac8a6b001429a44c9800a13221f2c005262d0e4600292ce870b001480d4363800a192a194c005242d0c9e0028c36862f00148b74301800a371a143c0051c11098e002918e843f001460c41d1800a2ed20dcc0051f7d06de00291d0836b00148f141b3800a473a075c005231102460029004805b00142d04029800a00a2012c0632155001635f8025034a001401688aa800b03ac01281b504c606cc0028819012208142cc85930b3e06e41818305028e1a6430087070e0a026c45988b70a0a0742075c37d070a0c5c0da82630366001440c8091036e197415186bc805b00940da82630366001440c82050b32164c300809b06ae0c9a012c6a104c600941434005800a06cc0db809101d6197c7bc821f005a1afc131828791260aec41a421f8b32164c0028263040a03ac300809b043e069c048865f005a024435f88b70a0a1c2c5be88b2843f074413140eb8d7e00b40028361115a16642cf86b90d5a03ac13181b5040e087c76a40eb84c606d40d98ea9042639da002c263005a1afc00282ad11460aec130828701d621d4102836306e100b60488263004a0eb4180906b0cbe00b2180c09107ca0c5a0c7cc9d0a5a3732048c091031e0c0414385990b26098c10283290c02026c1c846b78aa24a1a1c8c263036a0e44103821d1ae50e4613181b503660e42143c02504c620d415c882884370a1c108821d1c05024635b8263036a06cc04886cf041e086c73c46cf84c606d40d98e87040e3af235fc6bf04c51af613186bd0d7f0ae400246bd84c6228c156800481230d1413182050b32164c002832905720aec15685f10c0222e441a88a3075203ac43a8091175e206c40e8f810e3a43e48cb86d5116622c43408c4b0d790d8e1ea836284c720f435082628d7b1a1445546b7804a1a8613080048d37082476b46719e0e3af41068e868cdb31fc83d8e7904323aaa30bc8171efa158430b81928c933c944534617a3062eba20ac1cb183d013e5e8804f09b901e66ab841500f1183e33486070cd5182e199832f07351816090805f0e1917b616a91b28bcb01d42c645df8b1e106a2e9c4d3100d1746029844d100a1bbc2698f848b9f12c454645c586ca1aea198c27704e60cc22dbc9570d1225420fdc3d504a60a840fb86dd076a07ec8c4818b24e107ee1da86dd07aa094c3ac8fe903f516c61aa81388b5f191480644e187aa138204ac00b0129070e2a781c280ff002c03f45a98312437a2d1c5a50ff916360058cfc8b0b151c3a145558a8e4322299c5471a31129e1d984a68a53154445e45218b76418a1cbc389072d019e2df80668a2318b463b44e19a5629a2267ca131951132661b91ee897f16e466444bd876a47fa254c2d3244d12562dc8494894b0db483a4397872e36b2251c4d3031a062c2168d090052104c80b447785ae19fa23ac567232910368ae83ff9fee229a1fed2690f0d04e623b857280af031485740058272015c002432d83a638bc1458eda800b04e4196906b076a0014428432d82720cb4428438d8dba4af202bc1a500ad0d3632a81ba865b18dc0024139836a0094449826310fe04e41598829111603ac438832d06c600841ea834d11210086010920286c706d40db82a305421914605434997660f0a196c3a1107d0ca60da8349040e087c76b4327836a06cc6168207043a359218bc32900490c361da920e86030c9c0c7c3b50c6e41aa0c0c06b02e504e644382bf0576224a048c1b503721a9435686ab115a22d40b283d5068502168d7857e804f0d7c04240218f0e3df440b83fe80370e8c63786e6800b0244426801b0d5a001200dc0910b32167c35c400580420604048884d069e21ac1dd81b9036632346478e8506020b7401384bd028e3bfc1818e3d0762001441f8fd50f7a006c1358c10803712bc25e84e30b26006c433850b0ac6151c21984d9229214da013c86b0b26167c42e8699062d00860c08091109a0d3c2cc8021004e167c43186bd0d5e063c0b781391071063e048884d069e06042cc859f0d7a218c3578f0f07ba063c186870a8603164c2cf869b10920c04785418190d6024442683a30302218c547918d0f0d06060bc886b01220604433853f065a21340dc81b306da20f41b186810d0621740a3830b07620ae441f4363874608a49804181812221ac2cc8593036a167c0d985630302150c2a283fd10ba216434d8147095e42546e6836d15de420441e84d303062ffa0c0c563012221ac2cc85930b3e0cb40c083630d3106061b6883d036a06e40d982e510ba1a0c15c8321107e0604869432d8122213443583a310923e7c114c8150e3e2a3a048c593036a06dc2cf81b30452218c0b280910d362124180832d06ce20f415c82b3057e0e34190883f1086208c1ea82a10546045432d828087fb150c42e817f12750cb6435832d107208a44318165012221241fe8867036a06e482f8843056e1032048c1b5037206cc1b091d506fa02421fec53f07d30e8c1aa8b771f3d0cb60da81b916820d9c0cf883d057e208a114c86b036a06e411488391682068c0ae83d706c2) (q (ReplayFast.packedGroup 6 0x217625a84f490b7140c2bb48598d0a017242bd1dd0a21215681f883290a71284535467f896a19fa428c16514c121361b681c7011246f21a3c39f068d20fe0b1883e909718dc7c94849873e16c21c6c2d507192116129827c9087141450d48418936400a41fc159005120ee34386d79fbe1ab41a586d6907320d43a38825075e18dc1bb883b107a20e47c9925315160c3241ec3cf258520e641b883911a520ee41b8747104a20d41d788d325024a0c1e8883992a626349b5911a906f068441248358e8e1c1c41248318792036c282920a905f379c0818e18905307b41b392a6904f488c86148258e8e0ee4414401f803e10c23a1c45f012115c622c900f065111c629e850307f215c45f58470831f3a2464e818f06b61d0a2d4c5110059047e16783610b5238440ae83d7023e2d02408c77d00511fce29e89c88e8f275c46987470fe606a441347f38e8e06a44698811136e0afc3f9896712a64a942b087e11355204641288d28fe7068c3a3c9d511a620a43a387f3034220444bd810b0576254c4b38bc123724daa407cba103291fce4bd82b113191d1e4ea882911a61d1c00981a10fe6127c40747479052234c3a38967056a26323a3c36f03420eb44a9898d0e8e036c5e081c70d4a4dac1e782cf24364502414c829035520b62b087e09053234c41290e1104f26dc15e897a904b26dc15b898c9047104c26e44298bfa10a48f34811851206842ac895312f62184007480f84a60eb44e486390d7a09fc063865510173fcc5ee87948fe714fc4a98fb90fe5200629f85751f56465a3a3c53f131a254c4ce8747046508b6116914e8ffb0ea43f547218ab61c84119444b87ee112a3fdc6df1fd11fbe0e38f788c0b1fbc20e42e585ca1812386c2e50e191efe17287be8e270b9438947f997ce46147e840f587b2062431c83b104a6308c8908cbd17da031c10f8d1501e91dce0888dbc8cdf080c2598300819b169c0669051204d186631c8e888baf19146dd45ad8ee61b9a007c2e507520f3429f85751ff61f243e588171f022ebc03886e90cde175c2d68619001d1fce7cf899c85bf098c16f47ef803212ea3f5d0f91f5610fa3f4c6370ad61b740c48f910aa249fc22c9365201e171c7f780c70992108c20e47e5843e0a9a1f5c7870f9220241f083eb0da24c020eac1d51022013a3f1c2cf06be412a3f0c3a320d23ddc54747c584a60f547c58f7b197a2fb40fc82628f770ebc3dbc70706d6494a009c36b00251ebe1c48f2e8f5b12d401647a7813204723d1c5c7082d1cd65d786a50e92477c0a591a70e6a0f0a3cec64501aa052c352870e8f3712bc5e2479988b2401a3b6c4b51a191cf636186e686f715343b642e586f60b94434442981261eac044802886f70dec28484ff0852215a39ac64501aa1c3e8e38c268a331a1400d446f869e006a1fac42303690fce3408ad487e3134c22c86df0002327421381b486f71c3c43282e510d20dec29e853b0a7e216c42f886d0dba0fc21bdc37b10a60b94434855907ea0fcc87881870a310dee17288690ab20dec41d846f104a0af415b884121c22112237c2e510d215641bd846e8e1f1e9c429870f0a33068441d446f833e20ea1bdc3f507e6061c87842ed8a7e0bb47cf431f80d248f484b41e183c20c7a172c73505ca215c28c837b08de2fbc3cc446f8a320dec237879887e30fc4269446f8a321e6c0d182e510f2141c39e846f10f91e6e2be82e500021db428c81a310f614043d347818ac6425228cc37b0a32216a2a0c54b0a811466172854917de1c1400085190eda217c283873d10d914661df851910c91db622c8761095e06340c5842d0de706e4014841309b10fc60c5818d07e232642168413005111be22c85490c6a1c1493f93650de601343eb4449883614ca1bdc46f0892151c1bd45418e0a15fa28cc5010f3511be0d182e507e20fd41f9886d0a8a20ec3b68857030e158424e87710a321d243d1846e8893068c224854110bd11be1e1810308dd1506172850710ad112642f82e510ae069c41d854107e20fd41f981870ac21e043b8879d0f5e206c2638baf0d82112424e88248f53106420b801524791e9e1e0879b87ea1574355924322e91e660d1887685cb0b940d1883a8ee71a043748615189d1db60d3882485cb0ee417247578746480a172c2e510da158439a876d0eae14e4864476d85ca21b42b087350afa15ec3b682e510da158439a87570af6069c43687350a8a2194412885b0d560adc4228bc101aa46523b6c7570a8a150c42d885f13d212bc2038f2d02e205f40a384f50a4211523adcf7d0e9a1e1c40f92030d96462a3abc18707ea0fcc3c087711012206c81b86c3175d0b9643687350e7a0b9442f474b81360612172c70f0ac20b92214c42110c90b962a3873507e20b942a2885b080e326464d88650ac612bc79684290a6e1d0e22e81b885cb061c1fa83f30ee6204c81b8f9f0d022194172884a8e7b0fc41fa86830a86407c44747178d5e0f140a7874a8e1f157c0c383f50d56139c3db870f0e2d1cd60d488528e1f1c3c3dd88a68e5f0eac81c4723839617f412643738f5a0dca38dc68f005908567838dab042a3b5a16fc25306fe0b5413f82df1f251c665958b348b6f16dc4a343499efa205c1a4471787e60fd43b8470f8a1e143435584e68ddb01bc40246cf9486475235fc3c10746) (ReplayFast.packedGroup 6 0x1a7461382230cb619740e585cc8337066c32f827b18f518fe122808b0e0e216c2b6863f0082027c94680011f6e02b40b582238ace309c11184b5064d18fe045824507ce216c388863f0d351c467db8185026e01f4728469b8002022c383885b075a15b40ac82f50ace060434d9043207e140c111469b9f6e04da338c33f0d6a17b231fc5ff2749091604583e710b60eb4017817702fa091421585ed04620a0432d82630d661c3a2f6c16b06720b5c2644245805e024c044809d1f6e05ac215863f0992196c32f870f1efe091487a9257012904a606388551f6e090c00582730251059e0b385ec8c7f0a0414181c703960e3c81f82f1026117a60be85ed10a9066e1d68165030a01240cd90470046071c0a4459fa07e167a263c2470bd23f12116c08109b5088e2a980cb20861c42110cfa5098e09fa10cc875044e18fa105ce05043235dc1058eb28433088451142178ce21a6c10b82231cf1085610a822d1b02086475e469b8d363aaa43dc06d00ca092a433c1a1011508ae24b822a90b70fb40454129831604a242cc5030a6d074e1e581d31ff5215e42c885713ca277c34489ea90b3293c52986891489215e2ad8bb9046518fe1078d68842735a41098d928c5b083c6b9452f8ff618b2281c52f255a0e6a18bc42100010bc625a92ad202200b20b5c5fd256503d61d389ba81a7111c21d8d828117022c069856d05e215b40d580d3062e022e2b681ab01ea022c49585050c52034c0b591cd123d022e2b681ab0116140c3f8933901ea034c0b5863f0942108458b88da8c7f022c07a8421162e3cf2281c08b01ea108428189b48117022c2b690588117034c2b68c3f01a601ac30980f50ada1c2c31b808b26da215c49585050c7e4734352891f099e05941b08ab1067d022e31b845924fe3e449b280c7017e022c3eb48578ada034c03580f50356060c0bb816b08423edc58b885307ae396c43d88571e2102d62a780b490af2c1c58283f916051ce6443830082db05b40b38854899f0ec40e3835f20f10f1e0a3905481eb0f1c2b680d305e203d426784210d4a18a496988e0899f0f1c2b680d30356057c30987ff0c723a4c21680c711150f1e2b681ab078e0c5c06943e58762316a1e3c421078e15b40d5815f01ea18a406992d31e7a0f048e6888907ca1a9485843e59242126c49143c788420f1a1ebc4170b8e133a1e3c56d0e1603d496981ab0c52034c0b583d70d4a0f1a1ebc63702be2a743ff84b5252a10ac34984c881eb034c2b680f505e20f5a039c07321290bc62a684af05e206aa1ebc56d0356034c07a831782d612bc1d88421028e2a742f586b90f260b4c5c6830a85e306242b48857095e051c54e8fbb03ca18420b5cb7507ca0ec416783d702d646cc18b836105e1198628289d289570d3c4d740f58ada06ac39c84ab0f963e0406980f50fd2198239cc56d03561084819936d09561f2440b80d3266e0adc8e68ef913061a9416783d702d63db2330c2b71316223c4c844ab884212ac29d89bf09424cdc2bb44aba66e15dc2b9849f0942156c255866112991a4628489c48cc3034c98d84a101ea0adc4c344ab937a271c250885a85d314fc4dd41338a7626d2069c4210ada06ac25580d302661a44000818909a612bc2b6870b26822a74352885910a63cf2099c0d3095600040c484d321c212bc348886724ee4d04429813281a712ac34880d3095600040c484d3095e4d0454e889d0d4a2162099c50910fd034e0c48001095612bc2b3842b085a2254255842d085612bc54e856d0e1619842b6870b095622a41e080d30c2a142449a8ae71821034e21584af153a1ae42c887930c5206240008667091e125c3b080d306fa0e24141873909ba04cc284893505d2245a454c4ab113a1a4631b854f076a1bec348868b113f10ac264489d913a12aa330cb750d6603c424b84c904c606e4330921924bd22762578a9d0d4a00040c484d321c2227a433c509125116d62fe866489573fb421084ab0fd24ce444e886725a616d244ec4ab0fd21a74870856d0e16227443888a9136122762b6870b0d3a22744558f5d0d0e1a144e948ab926e0adc55f48a989423d3244ec5090a0a2272452c37f228d12ae2b684ab0355131e0259044895712ac21088cb25a64db45cc87d50e3e4a5c46344ab884243844528b1710a615dc3e587b1132a2c5c9b689b5130a26c44d986870fb20fe426386a509562a72452d0e1114a4b9431d82b71301229615b89f28a07214c4d885031e79228e24f87209143233c45f88cd09361e6c7e3489fa68215648c5881f0f0a4b9c2ba489d856e2b5a44dc2b514dd22667be8817112f0f0c83891a6912b153c43b85369127011c74848778a9e117c23080910372136a433cf8110ce21dc46b48918d0e231a446cf850501222e1438854910f062c920488586fa09f2441c19b030921fe2ac8fa11689215642a80bf005121f61b68c2e90f73b141898eec90f30efc4404877923240da43acd7704223aca439c2d9236521c68368af50d062bc2436c3c10f9240243ea486b927a24e449a83f90a06126c788486991ce1a2446f4867925624bc3448914878f222447083c7123d1ffe28e87fe90b323844978859122921962fd84c88c7f23843ec89088c5b18fc316802c90ab215401448638a7e14ec49e422d845a0852430c10b020637ba42fc00b2251)))) (q (q (ReplayFast.packedGroup 6 0x22c1d6859f01620dac1f7838900ce20f40e488c11f6e108421684df23f602820e4c067011618a42ac92eb0ae61f2c7c083ad0b3e02c41b583ef07120e1c43e87ef17f212943eb86150c721a04372886a8163019c04583ad0b3e20f40588b9106ee49f40e9838903924aaa0e9c3ef02f21ffa0e4c3ad107a18dc07987f10c520dbc9419273097a0e24969938303920a0c82282f51f8a074c46240b180ce022c0d08559075a167c41e862925d615cc3e487cb102e3e042938baf0d5a02c2094c20f0251167e04581a100ce1c1c43188bf079a108496991c305d622243ce920a80870114021452790d223a2288cbd51ea1010e0218d0b23f5137e26f8ebd0422360226fc2270c59134e2ad87ea87db149c70240b18692241a033c3ed00ce134c04580b1075a20f411544d38162019c04583ad0f4a0fb441e90b887db022c03380b1075a49ea033c42107da134c03380b1011618e40c1932113b50fb6033808b075a219c31c920507d9134e033808b075a134c0d092c7162a18e4216859e89a7019c04580b1075a0dbc1f7838707124abc18b842d02ee05f48d9885480cf134c05880670a0509f61bb86630b76137a033c08b034202c4941838909a60eb4288920704fa3e342e680670cd1173604581a101621444903842125ca4a722d0cda7021a37e2288c08b01624a0c1c384d307da05dc0be8089012646cc53b80288a0719a433385b90842137e2158600838b11b40e244d98bfa00b2269c49709a61774058808b09b219644ed85bf0842180411f831689b302c40c1831689a7022c1d680b1107a02c404584d307da0eb40c183ef071210842169321224a0282269c0b101160eb41b783ef25260e1c1c486512456134c0be8177011246cc014848f016609ec33544d38ca20b047e282f5005d0fb6058831686430f3c3fd4317a53e044c0858d4885bf21843b98a7e81e73ec437a854f239502c604583ad0162094c00980f30d7a18e4063827f1016195405842c186de092a10cc1f7043234041cd40f3811602c41e88253075a0274079836502ca1fec0b682c104c60882079c08b016202742b682c104421c1c32d806d8c661e54036822100260f4412983ad01e60c5c1cd867705be154c21081b9177a137216fc3ad0026094c1e8850305890b0604590e9016105b60fc816c8443094c1d68220813b002404e82318c2a1fda10cc2d703f20b7a0e5c687145d066636e854f0ec106062dc926682d7146c8504131871e04c481f40b18842022c3838219094215b404580b1039605ac0c08567075a0fb40d08b1512c208c40cc8d7b22e64d6a118c65f0cba49b414087d1208d08662b6808b0162072c0b5818107da068410c8230848b16447cd41cb8162072c0be808b07da06841d68ab100d24c840508041050209f468587070c72197c40c88f5046315649a385750f963e0411891b514a61c844f54231948a1c844ef41cb8ada06040458707016200bc118849f0942072c122865d0bc249bc8068ab10c021c6457b85bb0d0a0c82122c3ed156235ea0e5c8f5268e292c53c900d0796072c2ac864521d508c604583ed016208c410ccab1043108c6017856d0302022c38380b1268e08c432e85e12052309c10190c70c021c542dd84df03424cdc98d8fab10ad08c604583ed044607d4369930a8447383c0838d7683eb364c0838e1a82d7068489f412985160c4c16085a08163216c04583ad07ce04a405880650342027c0bb92c7205e414c000809d1f1a09f411886710a0605aa0b6c6b5067d02c6094808b07ce216c1d6856d016212bc0d08723030210840b681650b9905b69638b15095e00041bd9207083602740b58171222e088c26e40b18252022c1d680b103423302058c4210252022c1f3885b075a0684903809d0e4602c40b2824510f6092c805915303ea134a058c08b0ada0eb442d83e702520684903809d0e0e06042a98567162a00040b6883f222e02c442c44d38ff6098a122c65f0bf2091414142f19a163e320b6c723258e06040b582f10a0617e443d900a82d7159c27a842d24ae4682094c16d013e00040b5816d0252024c04488550316134a0b5c16d0252022c42d816b013e0eb40bb84af07ce024c0be84d90a360bfa26cc093212a1acc35a82630bda08c4823416b82da04a442d84af013e024c0bb817d1f6e05ac20d84d909ba1ffc19ec5eb0f25088e04b91088337011c02184d882db04a404583e710b60eb40cd833d0c721c8c947816d04461acc35a8245005a0a0c28880bf0cba06148f481b8867b022c42d812903360cf401780bf107e17a60c2842d0371066e094885b03361c8c0b284af0b9b159c27a842b0d6613220cdc42110b6022c19e8001005e066c17a80cb0cba17e40568b30867b00540e48c7b2702090a122c38f04ae0cf4359802c84470cfc19e82d503e621520e5cf8122d9066e17a824b0336165c7e2419b87ce0eb49498c7b1856410c065827300464b12094c08b07ce216c1d6819b0c724a3c0e580bf107e04a411180890bd1088e2b6808b0c724a3c0e580bf107e1c1c39181850302227c34e81490d661daa094c639251e02fc41f8129011205f442a8fb7236605ac16c889e82534a3c05f883f030a04a49688fb700f9072e0178281090e027c7c2419b81161c1c1f3885b0ada091431f819b0082027c94690430002123412a80ad0e5e) (ReplayFast.packedGroup 6 0x47e0aa811f03422612267c59724b105560aa811f0342265216dc67d05b5104e0e7934282ab067c08f8154850f13fc26741558342232c2ac8155136614f424f893300ce15bc4db415582aa019c3f489b70d5613fc60689ba82ab06244b9856b02aa223c4dd415588b215ac1e581890a7e0ea445589b502aa0fc420889b7050e45d4209881b20564882456c68312c922ae2ac87ea8adf13fc2b7912a850f0a1c90f411f833e047a454c34f15d11e7627f879c80af031431c907d00ad22861d988a08ca342dc0a0812d0c21104632884590b9e0c9c0da8411244122760e380568d370d3c34d46c99ebe3c043648f54823f047c44e88c491431a54914489d823e2284454858d0fd2088444e48a987ba24ca450c11f0c96264208fc2b7023e18a415788fd0b1a227627f8cd490ff14fc4d0464b8a7e1cf208fc2b710fe22841ee80670dba1fa431b811f104a18a41ee88c9113a192a450c62907ba0abc476836d113a23848e686a5176e23fa44ec89d113f13fc412489d816a4baa267c6ab1111047e267811e912b0af44bc488f8aa20ecc37c927f245201ac2b8888b8082419243fc2b711ae18a439e487b857a25b243acba512e11bce2a686f28203040416a85988593034c1644019803200540b7486b876e0e6a069c86b01a620a2435c4350882110c6c342c985923642434cafb1e190ce60608c90807f00fc19c479587120e3c1b383388043069401047278e4e40fa12bc613085a03aa041c6370fde02641b6808316590086010863704ae0c342cf804b0f291d562a7868b08e51bfe26483271509095e12b89b88db302649354617818a3a4a273d27f085a16620f9cf7d0f5e185c1e181f301aa16644198028859b12b427d84e682a3048c1e68561114e1c040a886a7059a1cfa36ac65518d9192607180d10372419a2ebc0e523a50b5616a813f22f100860d28021137112262cc8488890b104c2424489890e1224209845d005113a61aa864884af00842eb84e8810730ac12b868d010513a64cf898f10ea0a144e886ff135a3d643568baf103a1ee438e84e913aa18dc36c86810d261a3436a83270ea91b6614289d10c6e10844e185070db217cc90489688dff0b3c1b0863710d21a4c34684c9064e19942fc86fe90d32fe437f45d790ea175c4c746ff856625a22ebd29706921e1a010c02110d621ec55186ff10d20d3c2b085d7104121ee0108875135a0e847ac92a8804321ac0cf897d12aa1584010899f094e274443d89d50d56229c25684fb248521ee1b082cf02ca2ea443d43fd87fa0f82010c19f12aa25f437f8355004207b443dc2b912d121ae435898e90eb067c4aa4153830e205c3bf8baf0d4e054a435c2af12f921a60cf89fa90cf03a401440f58c2603d23d7c38f0f5d218e043802881eb094c07a484d827a050c01440f5909a03d2430c36724f10bc60e3836d05e1095612a919290bf00b43e9c45f0fa519261ac8a5c8a2f0abc4c7429386960a4a1d3c685074e1922147c3f90a0e145c147485b988e45d23edc3c10fb645d242cc6ed0931215e2a384da8f8b0ec43e248218ac20efc356834f1782462c06a881d10420a943bc871f03be337c18d485594263fd433546bd8e0e1af2425c51b0a3e1eca41cd08b252d1d0e36e87431fdd0e46247839090533c4c79a843d1b250e3612983d50719208e07380288c7f262415789768c471954270429983e20a62048c3af0a9e46c437b862f0c461a2c31f80908e33096438c480b871e0e04183480193262604951895c8ff7465c46b47f7974a44ac4ff47f18cd2199431b870a8fa32e944a447a5a25626123cec6ab0fb11cf61d183c10ab224dc35f83eb0f12205c7c0873d1df10cee19d8a8e8f2b03b432a8ff30a4e0a923b9c0fb0de91dae0e6824c8e6b127c400436986d2494a329c65315011cbe32a92488e330f5481c40f9801603e238ac3a312ad1a8e1ea86a28e2303b437ac65520b51b9607686550a060a9411b86688a07195428146bd875e494c1e8825306ee0c3431b86bd24a208f433546bd8c6e320a002c005022e167a351c25323751a6e8b88fde8cef126c24f89028c7f0c9c31f46718d2e137210cc53d0431198e05b89428bdb17b4148828d1c0d18fe2fb86688c7b06cc686462d918a02dc4b645ed9d960a2c70e433180160cc22dac6330b69179617d885e8bbb0f5441445d1828a208a11ac4f70469173e36f85ce8b9b002c2e8459f876a212a2c6c06710710c7e227831e8a4f2f5c2f2402787aa009a04ec0ff0139144e11f911285cf0efc173417b8b8205ea26fc285133111ce1da86370df50f7e1ef8572858314fc16043df86921f22160c3a3027109f61d189cc8463206c39a422ba08206da110c53d1311086640091970c3a144c239416987be26ea07ac0eb1f1902c6231816881174c8c07a86a280db33fc016406781160eb4033806d24f620f41e88253085a08ac925406d8116019c058806c81f3094c10c40b1875a094c31c827f0d7a031c32a90e906021e5433280f903161632036c08b00ce0f4412983ad016201b41b281650ff605b40e9c263044243a2036c08b00ce15b405887070caa4124036822081630024118875880cf019c04581a10ab202c4314842100020dec45041c9813e17fc16040b181160eb42cf80b106d60fbc1c481c90c6e0ddc31e87ef0d1a0c9c210827c8393)) (q (ReplayFast.packedGroup 6 0x6848198cf921b603ec1ec86810c061a9c0ad8d0b21720aaa0adc1a120661a04301868f0d2e20942ab819d02b633e40d9856d0e160f640c4800b05fa0bbc67084232172201410a88f50531180e412827d113e18f43548576882720942ab889f2672104c2b94299a68e180c2ba41b38dba0ecc14c82cf02ba0d848c88c5f20be09640fc884d03650a663b9836d0766436c7e18299071e06ca13ec8250aae227c9b685730d26127c13e46a98f92205c3498ba5057e268a349c7c9102e334446546038f92205c349860312b118f641284ff0aee1f2440b863d0c063f7c477463d94761a6c51c4603857a257a013c949004e25020f8c7e312b102f612c80e508ba02f4059408f849609340f78d01011e092c0148b8919de07c43018397097218f2329c599090d193e22c8c9c8907159c22c8738880b15342028a19090612c40da45e38a3a45fa047c08f0ed5104e32387ca84b70eac329825b036a104c15082a70c9e40d434b81cf24c1104e1c78413072d096e1d5865d216a0a941c7825b0bc64df4016435f86be49e2353c6970d1e087a349cba511dd06ce1ec81890c0606cc18346479f02076403891cd12e105060a0802886d30eac1b442d1876618d491486930d1a087c16882a50cca178c0d9461984b220ca242c54d08b203a40738599090a00a21efc53b0f39020e062861880cb020c0328471023e0f7c0d2867911a61fcc4a988a313910f7e0d287468107019404181a507bd189e4b88c9512f10f7e08f847107be189c033853d1146230c033853d0ace228c1e4855b0c8e3df440b8193175e052c352909502d1191e40487fa8c4f0f7c5bc853d1146186e1e488d10a0a470c3ec91cd02961a941ae88c887bf069403383de84633e0411843df917e0ac44a1408380ca0694041427d938e32544d3408388e2020c032827d07be4d04467872108424b921efcb7926da233c41889c684fb1b1433c933900ce156c0b488990c4105a646b88d10ffa230a019c3a90065020e032811f0105048e04688628107253c09186c50105048e33c895681071564210878312860ea43f5895080cb048c238811f00ca05a4041853d04a214f412b82850ab643641ef4257855e25ea041c53d104a020c39e8a3081070abc4fc80830566279a0b4c123136d0196091882500ca11c458d87f302d21cf45994169855e2acc04182b314f505561188f8102d1048e091825708e209f40aa853d10f61cf4273c4210d21055630983b309ce05542c644e7816a139c21085090a0a0abc55644e78a7a21ea13ec12304ae11c41e4855b00ca186c13e84e70c8e16343cd81470f0e0f8415983450d4e071c1f2809918561c8c86886270bf21c6a353c3eb14f9191e273827d08e20f242ad879b055e0fac55b44e788e2191c21084e68c8f4d0443d461b816a4db4210887b09cf14142848b2884af019412b80b5163e048c238842103620ce628489b086531e6c3e4425780ca11c40918b19094606c62ad83de8247019408f84710246095c0d88a290e79095e4ab81b18f5e0ecc309932f02ab18dc12b83390e4e0a0a091c11f12950196032812302aa06c2128c73d13ad06c64eb87a10e7905560aa8635114201ac18f842e824701944db403384a20f242ad81870ae6470c8e6888905d600cc3e486a90d4e191c30d877f0f7e048c0d8406589ce11c419480650d8a223c44cc421266d223e99c887b87923292194c4e70d8a01942b3855b16460ca42b98421162d0ca644c87c880cb11642b386dd0766055431a855124fe4d94914806b110e0134346832900ca02a401444e7823e139c238478380ae1632273c4e7104a287415982af13ce22744fc44e78d8a139a35fc53f12ad139e4a586bf09ce0abc42146bf8b1a108402b44e789ce252c2ac87830ae61f54157871f0d7e27f2421c50513ed1ebe03388f089cf1ebc30984e700ce27b23d8c53b12a11ebe31a8b7d1436210c29d890d02aa19142b3927f201a01ac22c81150f811e8629f89d68f0714fc29d8a2e894714144da439987e20e6425146c587e20e641bd44a58a7a0a1a238c15113010a3e3b291e483e7126c238415183e6069408f8151128a14fc14783ff8b1a0f1e1ff886e851f047c0a881f312da251414789450ab614fc37188c50e6a2624252886f0ae61d1c1e389f2894b0eac29f87c90f96205c7c080710d02242c8c08982851f25b42ad83a90fd6262a110c4ff0e8d07ce0a8853f0e7a26120a8c11f02a225144c881f316f214144c541f396f222bc2ad85730f923df41e691cd1112477c352814b06ba260a0a8c15103e613fc2848ae308422b6a0f9c1f309fe26320f9c505016a262a0a8c11f02a207cc4c8828f04422284457428f851e0efc143898c851f2b3c14787c910de08d429e8acd11422b2a147c817114d07ce5008a0b140e0f04143853d0a76280c4508a0482a3047c4a28991016a156c4c288af0ae61f2443d91cd02a218dc1d9898306c21ebc4474151816a22bc2ad8573239a21ec3e4881725b60efc8e1805f02a20efc05a88af0ab615cc3e587d5239a22243d887a10f920ecc0c38613131625b44c183a1059e0d8409c82b90f06099c362895b04ca12940f98989051e10844c3487b80ce21ea457c53b131521ee43d88c4911f095c14146f986c2059435a85ef067d19f6062811c83e70f340f9456f87461faa0aac3b30df1) (q (ReplayFast.packedGroup 6 0x1ac253816c811f01c40a9808f02b6192c0b6c2b912d5056e013805f011e01c40ad815282d326bc02a89d682b70e841df855b01f6052c7ba82e71efa0fac255408f80e2054c1d0805f004e156c0a383b30d2a1f0c5be80b5011e196c1df8e7109ba0d145e8920326260c2c3c383871efa203a0a9c02700e2054c1c7873d12fd054e3e18b7d094e196c410897081f702648f24071804e017c0d280fb02a60b3c2538361232201c41748973137626dc1d4886f0f963e048cb86e70dd226cc34086150a9a1944244415381f61c4402f40fb804e017c0d2855b028e0db404c806b12e6268c07283c5016a061417489bb0296064c8e1874906723e0482a91971365023e035809906da1b741d987c316fa2eac32d865f0c5e1aec1c385d7011d03964d18055136d01c63098147059e0d841ea919102ca21440b68e71030a1acc34b811b011a04641cb802d00520a9c30680b280d70db416781ed0f564644960802901ca09645a1405f85de01ac3a380fb00be14fc3f1912f135d017e177806b0e8e017c437406b809e15b40d580fb02d2009c257836d05de051c1d583d124a601ac29c853f2682136c4d786ad0d1e2f0406a825a80d70eac01384af00be01ac07d836d0ab6051c2b9815b0752054c40480710dd21a0430a90d1060e137430881cf05a63f4c10f8c6282b703ec0b4802706da0bbc0a3815b0e9a207c2848fdf08422c420add1df0296061404f869082a71e6c013406b85de0e3c02f806b10de1d1a035c2ef071e156c02f857301f60db4013814702d214240358421153d01ae356906f0296061404f897480bf0bbc3e4881700be229c3a3405f8652009a02ac4ff04f9009e013805f009e01ac3dd89f107821ec442191cd050e27bc02a89f880bf009c1b1802712f214ec1e68889050e189c352885112f5009e035804f00be1ec4061804f0f76252c1d088e106760ae4352802680ab0ecc1b086dd02b60b8c34682cf246643bc8c883d502ca05b402a405f83b20e842ad806b07661b7402f85050eb60cec7ba89a902960d840ad87e30429017e0ec83a100be0cec4d487e30572259202fc1d9077e0e842ad806b05ba14ec09392db0272470c3e480d5068a017c168888910da49a44d3828702a64dac132826703e610844d241d980d61eec09981d8842b08540c241d989460f3444491cd23861a944d1814b14c105a61ea839280d705a4035933903b2230c0d2873d12e507664bf816980d6013c0ec816912ae22fc0d28937129505a60ec806b267208840b481a50752156c16087eb13690b062ad85730f963e041d486e900e21f247be8187077e4b6c1608f750572099c06a814b115a1dfc1af83110c7905a62ad806b02d108862ad85730faa1c7c3e48f7d11ae06944dd83a125b63dd415c80d5029625ac1af8a8f135d07660ec804f158207640359339009e141447381a50e7a286a0ecc55b00d64ce40b48661034a1cf4251406b81fe076407f82210ada4cdc035870b0e5d01ae99b809f00d60da20ecc0fb06d60dec2ad93390ae61f2440b87cb07a2229c3a3839303b2191c8c0863c872707b4392437b809e250c4ab8951075222aa1b5d33906d6156c2b987cb1f020dec15e841313750dee2ad8973264625fc3f5897886d7013c2ac895112ae15bc4a543638a0a25e207dc0fb05df0ecc02787b71fd9085616783610cc503ee07d82ef042a1d1c1b18509084224d21b1c221028e0d8c07d82150e8e232c1b58e710d02013c24588bf0c5201c43cd8808842b13fc17740fb8442051c17780fb0916143c2ad821507560dac73891db0d020e4c27f874709ce14fc39a807110261e142ba84a106f610844de450f85de013c27f85090e8e10844a6448b85de13fc3a383d98842468a1c7c53f12fd0886177889904410bbe1c78363009e0f6445f88cb11ae051c1b586290ab615cc3e58f8105de230a225c55b02d10e3e1ec814706c603ec027844b07560dac8ed8393059e122c1c789af03b2143c9a0871706f61d1a1c7c55b028e0dac29f85730f963e041c782ef85de01c21c7c53f028e0eac1b591db059e0e3c1e88971078a482c06a90fc8917013c35f80fb07b2051c1b1844b07560dac8ed82cf26d1112e0a3807705d223642ad89bb0ae61f2c3e78f810f3e25cc1d4873500e21ba44d9895f0d021854644858b1362122c2f984a108950f661ec855b06c64ce42b987c90c0626ec1b583d10b064ce40ec466382b6476a301c3d90ab64ce42b987cb1f020d8c07d84130c060dac1d5876726720f1490580d5061e0f441c790fc8c070f441b583ab0ab64ce42b987cb1f021f2430180710d0218f41678ad5060a002c0ad463d8d0626a2301c9710b070b3c797441392e601c434189b487b303ec02788d907560dac1e8817d23b60e3c16790fd2172160a1b1c3dd04290bbe3408e7085570afc15e89588533198c98e89f48433127c10c40fb81f60dac10a427d878a053c38b850f238503ee07d82158ada013c0d540fb8ada013c5e780fa83671c2c333415b859e46440ad884c833b4df4300415b831a1c6207dc06b24a501566808ce0809f067c747804f033a4004067877d06c61ddc86d817700aa171c1b681cd1a161a0481980fb036606841ec84130d1e1f92027c1b320024d0406781a1033a40cc86d8cf90efa05dc41283630aae056c184804f04fa0a64354857482b7) (ReplayFast.packedGroup 6 0x3a1a133c98725ca1c82132c22512ad003e4d088c7132e211c4a384a1001d096e0de8ea484b31f444a9422b845609b4584422b8e5a3a7a10ccee11dfa131471d41d9834a00ca0e7c9d3107626ba007c55b0e42003a0ccc55709fe16c20cac82b0469045e2ac83c102710406208866f0f8103de07380e9090a06e420384b31f7500ce019808f1fd900ce0808117136614f4047894b01ee03541e680ed241600cc25141559e7e3c4c2368de8822f023c080894b004e265407b80d507861d247c0811705d23e7c4dd4117822e49fa099c15705a90406047856d035603dc06a81010ab60efc0ca8f7d0f0e03b44408027043225ba093c9af0d1226a2080c0f7011e250c076819881ef023c2b681ab01ee049c0808133006700cc2ac898513660f2429e8287136e10843cd833921e500ce04789f100662802099c133020203dc09389b30a7a0f3436a8655040601d42f78287136e055443b8c268267023c07b894a8203023c09380f70266252c0138973130a0f2436289b7225e268c14382e90c6a49fc217810117920aa4156895e81ef08ac07b8421039d03de11581d9024e096431f825b055e14f44ba849b0fce0a4407b425b8a7a156c2388987073e126c2ba8a2b10da1a944c1926502bd0966115808f128600cc4a2422b83b2049c2b682590136047432a84210846080c8148649002e008c2eb84e1070e1c442ff92491fe61c2c35d86eb045509660ec81270ada1b5432a8203205217bc4038075184e118443b86490e161e9c28142578a12265a0ecc12702661b140e7c15f04ae009c1578b6f12dd057e0af847083330abc4a24133824e02f605e91950daa11d42928133100d038e0c680e2832714f44a7415f96de2632099cdcd084a06e2093c127136a1414093815f0ab604cc2b987c9102e3df41e691df234e22240a586450d4a1c3c8ba89b682bf023c4a5412782be049c9b6819306c6009c0cc896e8327049c9b68193039e271c0cc84ff139e07642ad8575093610844df41cf8ab6064c0ec843e8327049c1df855b004e266c0e7814b03263df412c41cf804e266c4cc855b04b6073c10c425b908208d44cb8221884226720e7c0270441049e1df812704b614ec0e78817077e156c5b787030b5e273a12dc25b024e0efc2ad857304ca073c1df855b1efa205c7ba8701112e13942b389ce84cb156c21f825b824e07661df81d8824f156c013899b04b23df440b812709ee225c2b3899c84b31f2421f422187421f5438f82b912ba2184547899282bf023c061808f02be05b210cc2af08e108561a4898483e73f7c4d141d98faa1c7c44041cf8f0e22020ccc3bf0ab621220afc08f0f620e7c2ac83c10b61049e1df855b004e266c4b7853b024e0e844368ca50272057c3e4416d804e251a0afc471068a49a44c940e58292062c71940e38a9a14dc22e86f2811f068407280e3033e023c0c488250ad2057c84a85eb085a40cc210816d023e06640e784a1093e214c15e8aaa839f4d0435285590aea28ac4ee87cb07963e048da8ad28333039404780e3033e20940c4856902be42542f5842d02da4d0421086a51196238439e8509126905b6257887703310396071819f011e06241f8883681c706840e780e3004e05b424f899916de26ca071c0e30342067c0e7802701ca05440ec82bd136614f427f86ab0fb23a3c4c240e581ca231a0e7c1cf01c7009c4b78b6f01c5073e0d081cf03e612840cf808f057a06244d8856b0b9e0fd40c741f3839e0af48ae87c9102e40043d241d996de32b406841cf839e067c0ec81a1120107660138b6f11f9073e0d0819f119640048e2416d804e067c0a8c8c716de232a072c2bd1329038e0d08972816b20ac4bf408f811e02d40d089b4816b023c0cf889511a1023e0cf808f016a068449988ca816b023c0cf83dd12664722047c19f0342023c8198824811f06840cf8027046a1f243ea88170e3e3a3c43a80b5011e03465d289a2816b2e944c9408f868e0af44644071974a3ddc1a3405f8032038c7e580d080ab128424d88e4809f01348114033855e252a013c2dd004e047c02780330d7e017a027c04f0a7a023c01982dd004e047c450894e809f0b74013806509fe023c16e84a70066009c0328557023e013c2b9403385ba009c03284ff006601c402a82dd004e054417482af071d00ce16e802702a201c402a80b5055e26ec4278032816b25fc49b897280e30b74013806509fe0b7402a802702a201c40d2838f056218a2038c1a505ba009c03281510792470c0a583ab011e138c038890b06ba0c94562405585ba023c05a84a7004e054403284e301ca0abc02a8970816b2de4047c2dd004e01942ab811f011e02d44a889430ffa255a05ac08f267202d2047c2dd004e019408f808f02a2056e1ef8950811f0b740138151011e02d429d8133055e25e20a9c0db22b502d616e802700ca01740a8408f834a023c33c936c811f0b74013815100ca138c86c86210c3501c61e491c30c42053c464405f80ca1e740a8405d87920a1a027c7c9102e1fda013c05f004e013c02e8943074201c435f873d12ad01c6253833b1291017602f804f00ba06944a5405d80be013c03882ef0e8e252c02f8027028e013c35f895709fe1aac9b483f300b901c601386c5009e009c02f8943016a255c45f894f0532086202fc02700be01c40a9808f0c96))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2440b800f00ba0f5412980b50b3e0c34025816d0df905ee4d1805d001e094c9b685590ae61f241e89299102e019c0adc1a104b1054e02e856d2061020e22c90cc80cb18dc23982532546494202ec11f00ba0684271808300c9047e002817a8107056c0a981b100ba047c07f808283630adc0d8800f00ba1fa44dd41b1856e03fc007858d079612944d94153879600140a9800e82b7068402ec00500b9020e00782ed0b19017602e8945001e163402e815b0f3a1afc5d382850106251a0a9c1cf0b1901760a9800f0b1a017423889910a7e0e9a02ec1b100b9066631c864e80bb003c2c6815300ba11c4176891080bb18a402e41538332054c0bd81d503b32e9c00741d589c601920a9c00f0b1a054c2c683c9039f18a414341b184661d3440f800f225616320ccc199001e0f340d8858c8333066499c805d801e01742c641998ada06640dbc679035506c6457828683334db41ff800e80cf019c007418f84a60eb47d287590a5d05ee2c6800e82bf15442b58139a44a15c207ac0ed08e9038e1bf84f88137201c36a408396de252a032c15f130900160d2819f001e00144a583cd01060a1c0328421136d020e29e80e305d1019600281a50672067c4a58559001e15cc3e481b70429001600780050136020c032853901ea064c31c861681eb0efc2ad800f073e0d544408b6f25d21e1c06a867d02f5019604183bf000a03d40078287044221f403286a30e2103d604183bf0ab600140d2800f0ada0e7c1aa8881033204e43c3881708420f8c12890d90c8a1d543f8842310c9020e002819f001e020c1e082870842254a002c19f001e001407a818f0326015e31c8fe700ad064e29e934109be4db20c7c3bf11021e1c0078b6f02f618e47f3878282f74db43cd87f281eb003c0cf800502f6063c14482530caa1b548dd83d5100e1c4410280f5104220020c7c00f033e00140bd8471077e0a1c0328257036105ee1df855b073e0d54440818f027205ec3c34005929a14241e0893712ae12440c9894f050e473424d89490c7600140328946836f205c7e481f28107064c04187b0831f22043c5878506aa0e7c43789c1027105ee3cd933682d30154433412f8d021a1c37d854f1369038e24889b28187038c37940bb875e47f205ac18b071902462388abc80cb0b74032408f825e0b6a02ac0bb04a900ce023844f0fae132c03481d10b8e2a3420d400f801e023c02a81d90122250c2ad80c3006625fc013896f1186127c5e985748123023c00781d9006601540618027156e2a5c0c789f48067003c01980b500aa07640b48707012219dc48284a1155505a600780b500aa023c4a1855b018615d43e4879b081a25ea061c53d12ed0156007808f004e250c4b7855b00aa0e3c4bf82ed236a25ec409878507b215ca02ac6790065003e0078055004e076406181690a7e1b8c2ad817b0e6a26640c7c3a7039e3e7a0bdc53f0dc6231c1d3817a82d302d400780c3075214fc2d688130f0a0764371886f04f9030e0ec80b500aa030c0b49341139a235c24f855b0aea1f243cd8a210e8d05a60078033016a1c1c04840c383b202d400780550066009c0c786791342235c36287990e8e05a43b484ff06ca0ac406189910f6a25aa0bdc4210e8d003e0ec80550ab602d4013817b0dc6003c46689970e6a26f4176827c801f05ec29f86e303b201542ad80b5011e009c0db87cb1f023e7c00741b78aea15cc250849b09fa09f4467417b83b20154019817b119a27141d787070cf2033c4de853d04ce0a4493d82bb220505ee0ec8055006607540bd88d70d2212842bb87c91efa205c11989911fbe46e44d7417b80660dbc05a8027075e1c1c33c854f0dee46c434581b70bf245f40bd866883ab076411881d511ad08c60ec802704b608c415d895c8463096c25080b50a9e00cc1d787070dee1a0433c80cf00aa14242bb82ad0f921f347be871d046608c44ad425b80661c1c01383af118e142412d41d5857625aa0ded3971c0902f607680bc82db1914378405580aa00cc013816d06de17fc04f824d179211520b6c027016a01540ea816d0066023c4a08421037905b6047816c80ab023c4a68027011e07644a380550d7e0a644ab40558066076404787070cf2033c98f80551bdd0a667cf8813016a023c35f87850ab215d42b9805509fa09f63628746837b06f44a986ab09fe3a8c2e280c3837a0d5c73f40b5818625e4061827d0532156c013896f016a10fa14cc0330cf2076413e80c3019e141414c82ad11850a6629d88c30c4225b213ec08f0186250a118c3570db5030e0618033011e009c4a8827d05324ce44cd89d3074e3e7c11889ce853319e49b68707075e271c1e6849f13ba1ab441e89a884fb076406188d0839f08c43a340c384fa0aa41d281cf09a6023c0618224839f09f414c82a90a7600cc04789570ab614140e7843e8553023c01382a90752134c4a342a9804e268214cc27d03b2023c22588be839f18840e787c884fb0764154827d0a0a00cc33c80cf0e0e14ec31082ad131218b414c42ad8e0e0ebc8fe81830b4109f60ec850504f90aa60ec80330cf2033c383808f05524c742828df88553076404788be8533127c6f7425b9182466c12d41cf9322073c1b29268852319e438389bd016e37e213ec0270066231c38383af11221b5c4648365250223048cd81bd06ae) (ReplayFast.packedGroup 6 0x8d41868055034a054c04384e3033e019402b802101fe1e3c1d1806705d21a7481b88150e3e026c187870b024a36bc08f82270e4602e40b2807b1cd102e605e8e4f1e66014420f407b80f61ca4908409b85b60b8c1f04067834a054c1d180570f1e067c03280550bd2052c0b2883f05b60b8c06083e1023a1e1c3c480d51efa3e040c890370d0a09b2032c1a500ce01940b98361068a067c1b6822301360acc110409b842a099c1568293029e1abc0f0877b0e9a314a033c0650042094c32a86d52376026c0d2870b07aa492485c406582f205fc0c181a50ace0194033842b085a10840468497023a03ac25b91b302ce13d416c86b8811b199411e913c80cf09ec08e85670856108424b8263096a13d405c87f080cb05e40bf8183034a067c2b3834500ae0084062808d0c2a18cc32c865f00121084372842b0b261804131836d06ce08dc25a806709ea0194352832d01aa0b1429c8bc10329023614080c1085a023407540c5884200840cc80c51f5a034c0b640c5823a125c3f8408d896e46cc098837f04fd021e091808d107e12dc046808702fa046c8d98131114a0dfc36c828280af015c0628421034a05ca062c2ed00aa031409e805701ee069407480ed01ea0ec43ac819f0042102c2048b890052056c0b488fb00aa031409e80e900ae102c0148021076203d407b8b89033e1d6407681a50812056c0b4816b02ae0c1c210823505e219cc16a800f0e163c3a0b5d391260905a61b08179260a147474983db0129056e185830302f21a6425c9304827b04740bb81230c264c1485b851d063e3f3a07ac055028604f40918169023902f617780bd00420b440ad81a50f1e08cc07a822102d60abc12883bf07ee0c9411883f91f1e05b41ac887d04450c960a381b305820d3c633801a8367051c1d8836121de071c159822281eb0e8c0b5818701ea480a0c3c34f06b20b04035822281eb1e247c085150c2a03d20b5c3e90275056e0d2823481eb008432a81b2817b0bbc0d2823507ee0bb4128815b07ee0c3419282ed04a20e8c05e87890572088c0358a8f058102f61fb830d01ea3e040c382990abe02f41188543095a14543b8861508ae05ac3d9432582a604ec43c878906233e0434486c504610c3601082d085df067c14342ed818a18e424342eb88a640720e2c26f0389001600284e88043001401042e9800a2bea171c00515d50b6e0028cdc85ab001474c42d3800a249a168c00513b10b26002850a858f001456342c1800a26b2156c00516150aa60028a2c853300144ea4293800a2c92148c00514490a1e0028954850b0014513427d800a2852136c005141d099e0028a1e84cb001454d425b800a2bfa12cc00515e5095e0028aa284ab001455a4251800a25f211ac005137108ce00289ca846300144e84225800a2352111c00512d10886002898e842b001456841f38d3a19fa0ecc633256d075e0548115251901e600e846100f107567fe80510ff1073e00281a7164d072e36f86e1005906c64ac80b712c50666385866a832b00145048a15141e0a4c519419383ae09ac1368dc482f73f4c2e98f8482e700140a989b882db00144e1415b800a145a0a9c1a7027600145b789d4827700144cf412f825e28343418a10825f1a140e54127824e14445ea8f030d963d92093c6810f8e2f547a986d11e09034e16480d3024e20a421c8f1c824f11149844125800a1a74434411f800a13a4579835714e1045e15b835501210346111810b022634da05ac00512360d54496407180e22a0c3428a5a80e31a0c3438a5e80cf00145798b27163a287c585854522b10196002809115be2b1c57285450a3101762b28536804f0f0409d4013800a05ca007cb13000b0174007802721c2003c002802700ba004c7f6400f80ba003c08f806700ca1af40d0887f078e251a032c067023e26541e0806510fe0a1a032c067132a0f0408f800f00ba13fc14385390a76064c239899b00ca1a0434d899280cf019c27f811e80cf001403380b5022e047c2ab805d001e094c03883d101a214fc2b987c9102e4a645d281a112910346007805d07a2047c0d080d080e3047c17689bb00e226ba08bc153016a019c02e800f0342047c1ea82ed01a3017412988d712ae4a643e486b1058e27340cc89c4816b019c0ec80b5001e0ed408f863716de04bc36b89a280cb0ed42a78064816b003c0338ba7001e0ed4033854f00ba02d4032cf910a521a2c10f8064816b02d408f8b6f023e01744d986b10f92205c74788a7129502d60a8811e80cf019c99c85590ae61f2c7c087c9102e02d47ef8126816b019c99c805d001e047c05a839f0782045c17583530c8a4a8c0bd40b5a67215642b987c900ba02d44da836524d206844a840b580ba08944dd836524d20684132406780ce02d408f8b6f024a03443e44125846a19e44da40d180ba003c12984e3102e03441e8929902b502d608f805d00ce138c0a983af001e094c7c886412396494420a81250bba1a7a033c05d00ce4db405a87470aae15cc3e487cb102e3e045d2800f02da0e7c1e0811705d60d4c322817b2546049a0bdc965032a25aa0b6c0b526da019c3a385570ae61f2c3e48817174a3e040bd816d024d05ee0338747136a06544dd416d9f0201741b29269034216da05ac11f16de4db42ac85730f92205c08f8ba502f64db42ac8573023e)) (q (ReplayFast.packedGroup 6 0x4c02e800b00a62f5c2e585ef014e038411780f1025b04b409540f18016172c0298bd70bde029c113802f00ea00a4078800b0b96014c5eb85ef014e05ec113802f00ea00a405782511792004c4018565080e038411780ff0a4e09543c882fb0bca0a6c7db92cd024d0956296800b030a13b48ce8e6d024d094600580530b96089c2938bd70bde029c017824f892e43fa113c0ff00a62f5c2f780750b96002c11380a90052093c23f8cd9058a12e424b85a8849f03fc822422781c208bc0298bd70016172c2f780a701a2243c2938227020e044c3698e1a844f0384117805317ae002c2e585ef014e03444878527044e1b4c0fa422781c208bc0298bd70016172c2f780a701a2243c293810b0da634fa10fc10b1a61085626682c483a7074c9af420d9a96044468d41fd825a0b12087cd21270a03cc2838188821348d4084810f1b6107e66a5810b1a5d07ce0f98a3f057a29b20f9c2bb057e2a92069c0d308aa03ca0f8c46b2049061e0c3854b00f5078602a8224836b18c40da81cb257d077e6ee81111de9074e089810d1ba9042608481051a39072607b8dd308ce37520e0c3f901e506de2b1870516d904e68b286350e561c1435b854b0aca04e205cc0bd1d2602e45f941b3836e3d9c0d98f70836f06dc36086cd1ebd06de7b486c31ea906ce3638f5c834315841e68f7d102e477c38088a702961a943c08824809f105c20e804f16d9063e28e8a16810b158c042418982ae271a0b6c46d08d638fa047c08f10d503ce0b681a91362069c46680f3138a04de8b281b281e703cc4d881a902d903e67c281fc81e705b407980f9119a0adc4c382bf12c220b415e89a5254a25d207cc1a702d903ce0d1894c80730f0401c40bb88362a4420c4067841a070413787530fda168a00dc54d039600b40da8fef0af100160d280050036094c0d081a5079e08941d682871ef607e4033809d0642074a033c1f904a60f3c1d68067031e02fc07c401b8036069407982248037088c00d81370441006e0c4801b034a08941f3836f03420a1c06d8bc10eea18e435280bb0c8a16d437f86ab05ae46a441a4189826e006c0d28225034206243838287044232c43a48f81027606dc168413786de094c0e48b430f5607b409b8300839306940cc41b78f1e3e7a0c4c1a500f5006e00d80ff075a20f40cc401b834a0892002c2c1031208940098199001e001434282590fc21574098825a800b06640078005046a1f84286801a833306840c4c22500260a1c160813b01760f3441c82cb06962ebc5e08235103a036c3bc822106360f4412781df074a3dec06241298e0a1d4208fc5910c0102de0b286b305ae42540f9400f85a206640078091016e1af411180f3856a088205bc199001e08d415f82228123031415d8222801f0b440cc800f0122400405b40bb8d5a0b0205bc1890c6a154407f87e90ad604c422c927f2186047c91290bb06b6013494a8f731f6e4b248f94091833203fc16881b7001f07840cc80ff001e0dbc0d5400f83320b440f08379001e02dc07f80cf002602ec3838ddf01220ac412b834b04c902de07f80b6801f066416881e106f2004c1d7870707de0e2405d80ff04c22e9c5c88637097a0ddc141851d0a3603cc93e82f520a64a6c7168fc50392453400983dd03e2003c04882151c160a3409483150eea09f210ac10701b60a2c6b3828505520fe41484091858e0d2c04841299a8e044c710400f82ee08fc1c5800f042a04a471486d31c5504a60948ed2842b398c3698e6483e308140f88215047e0e2c0078e3d1dd23aec77f8f050baa14aa10ac1071b0107c670a800f071603420f0c199027b03fc0d08131104a004c09e8b6f027506ce15e80c483330b440108224816f055c05b8254832b04c40d541918b22357a0c3c54b004101762a4845900b902de11280b7046505ce2f091c082d73fd49c441698892057e2998051127505762a3876082b717e426c4157816e031201cc3a100720f82098c1a3026104f60d082348263068411a819f2066089415b8220824b067c112411f8fd2057a08dd28d1105045e7fe862b083103de7718ef108d2376207ac36116f503be27d9244804f1aac013409b8d0a0e8c3ab82e701361e22074ca1311190316062894303460942062c0e9118609440d489730556158412881a912e60314382897f0fc225c499180ef12da0f341b387e307fa0d544b740ef84a206a44b980e9056e230a074c1a704a10316074897301de25bc0628b6f12f50316062825081df094407780c58aaa09442b18b6d034e033c461897901ea031404f8d2c81eb25e412881a71186158c5b6897712ea12742838f3c81df09444bd80ef034e230a077c0e912e61aac8978bc112e2036c4b682bf03e103a60d48250818b094406281a912e503164ac835904a2068c4a183bf1f1e0ee44bf40c18c9e0f4a05ec549104e2f9a05cc35b1ee502d62a490c2806f00dc68083950706002430a8b9c813714348bb408784a60f548b14067875a41ca002c235000a0b8c1a7801305a5001611a807b016a00141a281ab00ce045a03dc0130449019e1ea81ed02ba4aec93c879505ae03bc8cc8429043d01960da865280af16f42e1866a80ab069411a8055033e01941e0802105a20a1c1d185610fc20b0402b8221030e0ff202bc5610fc20b041d183bd036643e41184055834a) (q (ReplayFast.packedGroup 6 0x23746cc84110cba036c0f082130d06294a11ec23d0226386407980fb1c2e431c70d423d9a7a34ec06080ef1a72431c69f42379b6636dc0cf8db8835737846f4819f1bcd06660d48004812344748d24005835603fc0cc8237047a06ac11091b903560014048423d827a0a1a11bc1ab000a0ac406241bb846e08f40dd413784b6097413281370d0e29ba132ca57057a459451b425d84b60afc15d825d0d0e4594549425d85760afc8b28aa6835703fc09e81aa84b701c415f887084b315947b990a483c303fc0f082b7057e293a09ec1a30279095e6ed8df50da637ea12aca65057e2c1a128cbf30cba2fba117c5472122475c09482f90a41089e2b18fe0834306843c34215818235e2103c20711ce279410a82bf143508560d482a8840f069c15441fd8d0224ec03841ed8a8e0bfa0f4cf2b01823d420f0cacd113624aa013c55d004d07761b983ed01de030476182071d19073e21985f4839710cc16441c38866100a079c43d01e5067e21d80f282f71274079416d8a0e03ca0a8c43901e504fe21b80f2825b0fec079412b888603ca08ac50101e503ee22380f281e3111407940ef888203ca04dc355013503b61e080ee81d7195433740e9891a03a2053c1cb014d039608a888a81c3073c49740df8b7a0baa028c0510836107426682f6819b0e8c1f089890f1215147ad40c39c8a05b46df40c1886a03ca057c4af00e642540ac80c280bf10b432b80b101f9008e0c5805c8027014c2e5800b00ea17bc5eb80a70046017c7db8013023a030420f80af026603aa057c05f1f6e2f2416785cb00a6030420f80af0046002c5eb85ef014e004c08e80e1045e01d4293813301f600a4199876504ba0e6c06f81268183002c0298bd70046172c2f780a700260474070822f00ea149c2cc84810cca04b424990ce815f002c0298bd702f6008c2e585ef014e004c08e805f1f6e038403a8527005a02bc060859908fe12e429b849309021992060c22f00a6172c20f80c117920a3c99f40c18b96014c20f84b1001609cc198827708ee182c2c3874a815f17bc2e5802d0016014c5eb8023014e004c08e805f1f6e01d4293852d08f602b4014848f0cca172c029841f0ed203043b290b68027017c7db80230026002c0298bd702f617bc03a85270b9608942b280af17e6107c33284990a5a182401682d708c200a40608765066a14d404a81dc81830b5c2e58053083e11dc99f858703ba41fc1998094815f172c06080af002608942b2805310062f5c01180e1045e149c2478571070a049a060c0af002608942b285cb00a6200c0058bd702f6038411785ef014e166c30391dd025a0302057c013044a15942e580531006002c5eb85ef083e193401684b10fe9017e01180130016014c5eb80e10b9617bc05381ed015e039420f80cd0c0e017c11288030aca0e4202fc5cb00a6107c0cf811d0ed209ec07d81470c86070c02f40cd8b96014c0058bd702f6004c01180af01ca03842f780a7019a04743b4827b08422f5c2f780a7023a067c20f81ed00be4792066c00b0b96014c5eb817b0026008c05780e50a4e08942b280ed04f60332076c0231afe004c11285650b96014c401800b17ae05ec01180af01ca107c070822f0bde01d401484b30a6e1824016842111a603b41be937109520542076cfbd054e2f241c084a881cb2f5c2f780a700ea120408e8619044a00a42b28733097205845f940af8016172c029852717ae038411786650bde029c05781dd01e2200c2b280ed030a04ac24780e482572f5c2f780a7030a15942478d5681db002c2e580530a4e2f5c0bd80e103da199405781dd01e2200c0d1807501d903c600981e0815f002c2e5805317ae17bc05380e1045e05ec0098527004607b4332829d052e01d461585e5030a03c40cf811d0842017c23f80ae81e32f5c03a82251006068c076c421015f124c24792b902dd008e01185cb00a6002c5eb8013053e02bc14a80f1229a116c2f7802d060203b425c805d044902be01180f1229a002c0298bd701c208bc2e585ef014e11f4162812d0601008e005805317ae05ec21080f10016172c029852717ae0384117914d015e04fc2f780a700ea0b1401180e7025600a2011c00b00a62f5c29380e1045e004c078914d027e0b1403a81e90046467425d8675024d07a63ee8224827f11f40f440af81e24534005805317ae149c057849703fa11f433240af80a62f5c0788fb704a20cbc3b2914d0026002c070822f00ea149c01480af0c1604fc12a8bc8832f13b42788732827f02a404a8e950a92039c11240f18016014c5eb80f1042a002c0298bd701c208bc2e585ef014e0614070822f0016014c5eb80f100ea149c0cb82c5095e132c259816f066e049a078c0130a8e089407680530026151c11280751f6e04cc41140138016014c5eb80e1045e172c2f780a701fe089c01780f1083e004c09f825721c60b1209fc01300ea014c07885cb083e002c0708bd70bde029c11780ff044e00bc09f8fb7026640fc25884cd005a125c0c28cff04f2182a09fcbd7053e19bc12b8185027e0c0212bc197058a151c00281aa802703c42e58053083e002c5eb85ef014e03841178227005e03fc2938bc923ca004c4018257053e4b840a3866f09b5095e0cb8feb00163edc3b2860b04ab0bf4093425185360ccc7db40f18016014c5eb82511792) (ReplayFast.packedGroup 6 0x3046c540d1826e2462035c06b01a232e407d8b5481a304ac0778b5c80d701ac5ac40cd919e0314672861d02da24f2064c361059e000405e816501ea43bc0d38ad9067e04a475640bd8042158c0a384af09b603d401990c08167068494b40919e920304798407f84de031203dcedf1dda03cc6bb407780ee3c5a018c03104021d7a03bcd9901e63ce203ac0c102a23682035ccb501e23332032cf451ec203bc7ab406182a204ac78f405795520c2497c860080ab03dc0f881c88097012c7fa80488097151c0ca404980923c9c79e81511b4d01260248f1b0256363a024c0c101e6367201cc37d21dd008601081a70042151c28e81650a3613d40c3854906c2045c01c80d304ea06140d486a50c26068c29180490042151c28e81650a3613d40c3854906c2045c01c80d304ea06140d486a50df2068c167851f0e4a417c1be8389033a2fe406788f117820354059842d109901260a18361059e01d403f884d0c4634cc18283b1019e02444784039804215f40c3854702ca147428d84f50a920d84167817d1d5a0df41d8872515b20c2413a909b0cd5008603d86130a3e10b40108c2701ce048c42680f4804310b40c381a50e16212c0b2861306c2146c24b8021212a0cfc2a98ab10b321e9a010c42d0856184c0c386b3064e015c0328553028e19c2007c0e5021d0016002800f00aa0312007c04b001e0b04010813b00f600e4110823500d60ae4111403980960abc11a4021809608d41aa804b046a0b74024815300420b441e083a107c200e43c48311046501260308224801f0c3c007804b046a0d3c03b828707760e841308a8f1f1e1e1c3c482311efa3e046299197053201241194077824a018602582bd046901261cc804907e1012e0d2800480934d5c3954005800a089201ecfef2629009677681111bad008e15580c50576257a00dc01b0272008a00dc01b004a008c00d813d01fe05dc0bc8421104a1aac0308049007900960bb80248037008c210804b003600940c18ed900ee042c71240778306384a025c0ff0046108441286ab009601840c181df00ee044476c86d31bf901de76c86d31e8501868168d9b021a37b2025c0ff00461084412804b02161aac79d404b81fe008c21088250d5638a479d801b022237da00dc01b009302a4002802301fe012406485490c72430c863824e809300145f780ff018e169c32f80bc8037001401180ff0842209409e81d7208a00f4026804906e2006c355806102263c6472f8f3b0096391a030cd511b4a35346c6804b898204f401180ff00c1006e00d904505ea033c2d3804b0aaa402c32f8f78803742e4203842301a6037420285fb0aca11642e7801a80c309544a8814f0842209201ed29b05ea02a408d842102dd00d621581b4804b0094002802300ee042c48780350bee04d4068837105ba05fc0fc8179020e04f485c844d023e360c0d7828b00c2033439b8fd50e76130401e91150f1a1ef43cb81cb0386035c2c081eb0d5e16cc1038d9b045e366209ac6d10d9636643c98d9a819b243c03b817902fe0dc4083858903f100d6487810b005e01dc0fa90b9023e084c2ea8bd90f1a1f7c0e786d30d9a16ac0688d9915163812012c90f006a01dc69f80250da60342012c025006b00d403b90b9023e0c5c32e8d43054a0a344ad4025868a00d403b802f01fe34fc85c811f0baa04f4002802302f205fc069810706e204d438280cd1a8216940e787df0f1a00946a3813988421aea066c6150cb6043c6a182a5051a292446e8a53079a033209ac6690cd6063c02b8a8902c21a3c42b4035826a034401a90b9058500d603b817f121e00bc2f890b904362a2c6a286c3006a0c5a09ac077041e42e469a411f9a6a042c6b44107843e353a03bc6f50332041c09e8076821f120412d407780ee243c08980ff11ba0c5c0878e1b0d9a1b1c70f833d1c41043e7b1865d1c0e17b4108914b148d00d6002890f0d02066469f8d471a5e130c01a86bb1276078201ac65d20b5008e0118199000a03fc01a810f026a05ec03485e122223f440f98181023e132209ac10f006a008c07f93210bc218042dc8181037a0312087c0350046001409a9385027200bc86386ed0bc209743008fd10302043a09cc10d01e6431c6f041358226044469180c1218e347a01ac023217204e40178497006a04d40898d2301de349209acde71a4203ec6f44035833204440868d911ad2084c6cb8d930da6074c0bc817f06e2353c10682dd00c6048401a82710eba3f5409a4139a172008c0028199027a03fc0c180692642028440c8047020604e411b81111c2e20bc0cf8e1a827303fc03480a1008e44fc24b8fd1027206c446c81ab02f6298c4108a6c8207042c08181aa8273094c15282a305e62212011c13901fe04f40119207019e4114026804b047a034c92e834d01fe04e4011823d208a013406985b92219008e07f8139047a00142a48023009a430c5f7825b8cbe034a011c0ff0272001409e806f0a9208f40549053005200042418023097212cc376843101a6163c302423d80823ed209cc0ff0272010488c4139800a066409e823d0216041c07f8b5516ae04e417a825b01a6360c37a88dd01b620142f0825d03c2070456582bf14990976840853284b70bd4026848d01960964056815c8273041c0858b550aca03fc2a491950ae242ec5f781392172)))) (q (q (ReplayFast.packedGroup 6 0x38c042851f0a7209d4034851308a22cc4184802103ae011401288cb117e0fa446b4025804a0d541a589a280970d2c1aa8b0c804b009452881110182374a022c04500962be45768af515fa05ec1a7816d1dd9012e4ca89930a2a0e8c11440459232244c48e846f1229004609e817d028600fc2108010807f12bc0944011804210ac30a8009027a05dc0be810d006a020c04580c90022038c042860f0cd2195487383db048a1e4c35c86430cf6025482683090095004609e8177021a032401f80110b82217434c403f8c2a002403f842b027a05dc010803f00d200040a1817d021a00d4083812709de1ae4230876f10e600a462b8093008a43ec0ee8112820f041c0f480ef027e3c8a0a1c13d02ee18542e18009212e029e93185eb014d04f601a80e5019204f421080211f5a050c035814f016e12bc00080130e6642e47e9924d058a054601788c0829f284c8c28a870002065a0a1c0c90cbe03dc07188548027092c009824c80f701ec0a181510429050e6ba812b1dc104f6069865f0842012206bc69d10e201da01ac42102f205fc0c1802101ae01ac069810d019200d405b9263095e03a4577822d0bd61a3c0fd8fee806b034c03580c914263f7423c803481af060c064865f0cb203dc071816b009101de03b80d71b460544791413b819e02ac7bc41378bd604da09ccf4f1e52030479f4137a5f2049a09aca6f16420d440108b06800b150400240b38166001205ac0b5000904ce1288004825f07b40024129a1820012092c2270009048e12c8004823f0ee40024117826e0012089c1fd000902e605c8004821f06dc002404f809e001205dc0bb000904360948004821705a40024085810a001202ec05d000903e6864800481ef161400240f58a660012074c93b0009039e5f9800481c72db400240d197de0012065cbe7000903262b18004817b159400240b78a8e0012054c705000902463848004811706a4002408383460012040c57f000901fe2be800480e315ec00240658a92001202dc12b1e9d015e7e88004807f11642b381b48063201400a90a8804703143fd88ce8043022c00a8165000a02040188183012605f4023804500823f4401080230e0a015c167830901920df41d8803f21363fca02ccdf100fe3d3a02bc0310306022c0498023008201140408005035203942b380b700ae0a04215826280af1a74068810b018a09a412b40238042022c0188047000a01047e8804502fa024c0c180810352039432f8705050210ac02b80dd0c02034401180c5019a06f40608be08043022c0188047000a0104022817d0126060c04081a901ca04c42b381650afe02142a580210d4a1ad402c86010b72016c5648fd107aa19547ce8b5101aa1a74073809100ca380403f8eae80cb2f04097405ba17a07fa02cc04b1fb207fa025c69d01ee085c03840318116020400281a901ca159c0b2803117de15fc042854b0042012c06590611f0a2a1c1b3832b01ee19b40384031810200142b3857d0002016c018806b01a6020c29b8a13091e1992018c0050ace059402d84f50d6610ac000857d0116005404081a901ca197432f8705006e1f4c13a8083058a00b40ad816b0b7e00c406883611f4e4c9a018c0d7121e389c6d18f571d420164018405b8116005400b8081000a06a4072813102ca14b425a80650cba197c613870500be10ac27580fd005a056c42885bf0b7616f4068807701ae368c7ab8e611d42016c0898031843a00c2032c52d000a022c00a8017010206a4072813102ca034c07184eb150e019461380fd01a61c1405490ff01d102a61ea853100020edc1918e970685019625a80d3256a01347c284970e0a196c0178281123203141ce8064811710b405e836102ca02a4002808b096e00a40c784b50162038c0be80f50191038e1b082cf0102059406984eb01c603e2054c005017a1be41b082cf011612dc014808101ca159c0b280a1030a02a4069819d01eb13ac07140a986c207540018f85022e02a43678bf3232a203205ec0050116063c382808b096e00a4002818f096a14b40d480e5017a197461384e10162197c054926d159102f6040869d0116147429684b7005200140c780bd0ff202fc05492c909d603d4093808101ca246400281a906ce008a07acbf30d3a03d48c28065021609ac062410b9d4e38140778ea081eb196c05a40bd8102022c20c808109d6034c0c1869d024d022e216808b017a06340c58028811700142b3816509ea1acc04081a901ca04c45f7857f08320084065817d01ea022a083cf411e2e067c79c408b82ce2fbc2b3857f0a9614e404540f79ece3d740778f4c811710ac31186690cd6191424b861504c6033c04588f105be2cdc46b40f5800a03940d48bef0ace15fc0408419019605f40b38165085a028428f84f50d661a94215813102b617f4311864d0992309c06a8bc111e1039e34e8f271eba37e47258919098a0622065c04b01a502f6002856702ca13d4359842b085a02040d480e50afa000404184ef0832117c230802d0052032c309816702fa034c2df85bb0b72056c0c0870501ba034406b4081800a04cc2168001010200a40c6846102b902060028001017a499435a854702ca12bc2b3814502be066c8608081030a1d0c1b3913b00d503960d3800481af035c03b40dd84560312058c65d0cbe02c40ad40d78256) (q (ReplayFast.packedGroup 6 0x10c201acde3027e37c200bc0e50cb602a432f807f002e01a44498035009e4c8411d802b02fa10c426e8136806b005c01a8806809f01fc32f80a90cb6005c449802d00d202a403f843102e6013c10184d7030604da027c053009e010482240538106134489f401781a63f4c5098e911f5a3d1c0858017002a080c403843102e6013c04180fc809f21141be8f9c805b0394016802b0097011c034844f014100ae008802b005a03940258421016a4a34990803e809703940168421003900fe14080dc806b00b485c8421004100ae016818301ca01a421080a10082012c01f8dd300ae00ac706801100aa00d476f402b81ca00b4210804b007e060c0bb8e53004242e475884e3010605f471b802b06323ba463a8c73260e01fc775402b80c64c8473d81ad024201a405080411ba600ac200873f0e8a1c4c3b180a51c1a44fc24b82891dca17640f5403f811605f4016803f08420084271816d026a0d641a78a648097012c21080c101ca01a401680a10082008485c932102fa00fc0bb8057002238140278e311c6a030c189820914c5013e06084c105c2013c6e881c51d91013e10489648097108406080e500d200b4050804102fa00fc0c180570022015471c84c1138d00d608288ce803b005c00e80a0805b00b404f80210112024c0c1817d0106022c064810f007600440008035083a3e140e887d7048a0c241c584b70bc600a405580bf011e037c7f983da806b004405a802d82fa027c04980bb007e00840c1808b006a00b4025804f004a415c19e8e24809f014c776804f1365014e01f8052809705f404f8093017600fc01a802d0096014e0b689c68097027c01a810d02fa024c05d803f005a0044010808902ee060c04580e50192012c309802507ca00a4067818d00a63fcc2308fb700da342c8d2849700b204fc6f18ec11d163c7c0338f2080b3016474e406d8b9219ac34c807f201d014e4058665092e4692025c69d009621c40278219138d013e1aa88a88097041c77e8e491cc208fc11c8ea11da20b841898ae8806b00440be809f012602ec01f8183011603944678035021a012c67280cf07ca1a7448c8f2308ce3d5a025c10d119e00fc01080c100961a7448c804f1dcd012e008802507ca033c025403582fa00fc04f80210306022c07280351dbe3c44027c16d124a0d3c495404b818203bc794846b1bc900ee045800a806b0264016809f03822342016c09f08ca003404c8093040a00440bd802d047e090411c809d1c0a06b401a812d038200ec1308bed16ca0a040ba929b251a075c05580ad02761d3c051827f054205241da804b1c1e38e40bb82e51ca9012e0258e191d8a3904170828b1575012e36586d10d3a3d347a5807f09dd00ee04f8011040a024c04c8465001a05ec016823f048200d40e08021019e06f402a8aa103320d3c553403588ca3b7c01a8de10502055a01acf151c0a09ac0d6929b251a075c09d80a31c2e052471f803b037e05dc3a782e51cb100b604f817b08ca00340088035092e012c0278ce5033e00b2027c09f006a1194006804b0262125c0108053009e027c0bd8f1109a208ec3698ede80a7026423280cf04c24a34051929b013e05ec0498205025a07040cf89511c32036406d804f1d8a06bc2ea81e70eba3ea438981751c0a071c0a48e4102421cc2027c65521cd012e008809f08ca00340bd8035092e0264049820502aa04e47898e1b25364a34067812d0382028c098895100963b1c56c813b1c0a299c0a481ad0e9e390c0bb82e51cb9012e06d80d9013e3c4c1308021040a06bc0258e0502ea1d3c3c6870d03c6079c0a685db1cba13cc7a1404b84763bbc0bb8e5d062626a201ac0110cc900b60818e16804b00940058011005a013c7fa92f300fe0134749402d805a178401286010042004401a87ef00fa094c7db40358022178401286010c26008401680e5006a07341b68593085a00dc014846100a6061430f806d009613ba036c0850eda02c2029c42d006e03242768537009701fc0244045892e00ba01ac36d04863edc0f780b5019e4c9c408402d8bc20094300836d021a184c00580c90a26024c0448099006e00a4230817d02ee0c2413a86990ffe403a012c5fd0b7e16ec2f08021048a0094072817f02f24c4c99680850cba12fc67488ec804b00842fe90b90b7616fc5218d33155217f40728171010a197424a82a311d9002e00880f7021a002c32e8025006a03a4016868f0b7a12bc05b80c90bc2217a016c03501d2002c0868025016e12bc06480e5002208b404b8073071602bc01680370b9a1bbc162804d005e0a0406288c703260d5446540358016043401281450d8a1bba012c0c9007e03d40b881470a424252005c00b007e05f4069400b804a04342e3802d001605dc03481d1014d00b60648179212a17ac3c9836120c1002e01285c709aa12bc05b80c9030a058c0ac84f3006a002c7f18053015e06340978537084e118c016868f0026076a01ac02509aa171c00880350d1e342c215832700d900d6257802509aa06140648165049a42e492684f30296043405b808301ca025c46080af006a103c026806b058a042475a8a550096026c4af403589aa12bc210812e804b1b1407480f5019210b421081b9000201e40854011827a05f40a1803f02ee043401a80830116039430a80c90856004432f86590102) (ReplayFast.packedGroup 5 0x2f40028825022a00440698035009e00749909085068201a402c8017024e04dc0dc8c3b099d004602b8ed90bc2012430080170b7e00fa001c0e5001a002c863804b00d6004493f80e50096007c86388250002045409386c9000601c40c2825f0b2e116401e401181ca012c863800b1fa61ea405e8083000a0084093800309960614097825f0032133c01c8054801f004400740218e820644543841a8023431c072804b00d6002c008801f8e82064402881848023431c712400f801600340728807001e3b6437685e10c0216fc1058150801f034c8428e24801b002c006801100ca03941ad8f730172034400780e6801b002c006801181ca0bd421888050b1e3c2406981d70082048a006c08301ca002c0328639017e031c05e80f9000200340c5802900d201bc035865d2175003605a8459017a007c0808a8c801703242108025001a0194000800b0022013423d80bf110e10b40144011801a0044065400b804a108400680c901c60244005802d00ca00440108e931f0a0324071809101ca488c026835b25e6465485d84c711d9003621080250076105c24687a31fea008412281b3024e024400683d703b20dc2006c025084200ec3d18ff50042105c12281b3015200345098007091a039402288cf018a187446b4045808a1992012c02d0842012403f8011016a0434098803b0842039407c808b005a034c00080250cba10ac216869d01ae00dc03b8919022e0adc2fe805b00ba13b40bc82c500f61b44487405d81921c3c27a805f0f59016e072842d006e0004016801109e613bc9838461005e243c067811b02da06ec4c540598362230202ac2cf100e16748ea402b86b2009a003c00707ee01d401580f31b29001e003805500b2018402e806508b2032c05a804d00b64bcc3b086ed026501866738ca30b7a164a02ec05900ba018478a405d80b2015402e805b80b63cfa02ecfd32152013414080c5045604ac0de405980aa36246d485bd00b23f4c20d8d5d009a349c1408269018901662de8b63000e02f422c80cb009a107409280d10cba216202ac0551b4203bc6ca405581e203ec79b401f81960174026841d0b22163c00f84ba80a302f4028405380a63afc0798d6880a703040958d66809f3d54793813f1e79010e00b866880573c7c03a8f36802f00440158011100e005c32f807100fe000403580d31fa6284c7d684cb1fde0b14304811d005e0794123883511821aac3508c431ac100ae40380170dd6197c038807f0c2a0004034889308623dcc2ca92f9099e00240158203009e060c021404f82323dfc7da402b8a6e066c09484610281005e32f80170b1e170c06980690056))) (q (ReplayFast.packedGroup 4 0x2c04580e51049000e07280050116000c04180070aba1aac453881d0f720b34468400791c61f6c47340038002000c2ff809f01a6101c04188cf117e00142a2800300020f3442d83a7018a21f44634005800600042ff809f01a6047c04580e10aba0f048ba80ed103624f47c08407010623a4059802310fa2472001c08b1196000c46083a30055000e08f88d68003002c0068003030605fc00280d30002034407c80b70f510006001818300160034045817f000a01ac069880701ca02a40388001000e002406585c308f2196c399800f048e126403784310b2e00f430285d101d623b2007cc0317a1002631c80ca800f0394412801701a63f4c14080c5022a08aa002c0e5100a1bb42f08015017a0014004865f0cba001c065802f011a080c018812f05020332004c0d100620122001c08b0016000c007880700123f4c0188249008e177c1a040098006003c05e800b100e00340328e93172a116406886150c4a197c004800104960e140198126801f000c005800d017a015c002800f01a60d042cb858f0bce05cc02186fe801f03944128ed90dda012402b80e5002e00bc467811519c9000e006800b001e000c4038019003a3b642f0801100f61804029812b018216fc1048d54803b039440380d32642206200cc0e5000600340058057001e) (q (ReplayFast.packedGroup 2 0x35406d89a3010e2612003c0010106022c0028003017a252c3558bc101aa036c8ca89848003047c0418001000a001c04f85ff01a6004c1a2836706da00240138375073e0c744c940098e2a009a003c00500060afc04189410116001400180ff057e006c15582b712b62dbc1ea8f7b12ba07dc01b87c4800b) (ReplayFast.packedGroup 1 0x106022c000894b0116000400389b30006047c4dd4003879a0014355808b0006216c5e0912f018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35578 : (runProg 6 (evenMask 217) (s35578,get4 s35578 0) p35578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h63 h64 h76 h78 h80 h99 h103 h104 h108 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,Z5224,Z986,Z986⟩,⟨Z1735,Z6244,Z1735,Z1735⟩,⟨(R Z2678 u124 124),(R Z7035 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z165 u12 12),Z4255,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1144 u88 88),Z5398,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,Z6512,Z1969,Z1969⟩,⟨Z2946,Z7516,Z2946,Z2946⟩⟩,⟨⟨Z354,Z4802,Z354,Z354⟩,⟨Z1353,Z5645,Z1353,Z1353⟩,⟨(R u60 Z2250 60),Z6684,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7717 u64 64) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5102 u14 14) u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1486 93),Z6050,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R Z6838 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,Z5268,Z1003,Z1003⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6352,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R Z2758 u56 56),(R Z7150 u104 104),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z190,Z4374,Z190,Z190⟩,⟨(R Z1195 u88 88),Z5447,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,Z6550,Z2048,Z2048⟩,⟨Z2997,(R Z7549 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z408 1),Z4839,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,Z5732,Z1385,Z1385⟩,⟨(R u109 Z2316 109),(R Z6723 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3341,(R Z7750 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5125 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1502 29),Z6090,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6864 u108 108),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4131 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z5320,Z1035,Z1035⟩,⟨Z1835,Z6392,Z1835,Z1835⟩,⟨Z2780,(R (R Z7265 u104 104) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z285,(R (R Z4752 u14 14) u78 78),Z285,Z285⟩,⟨(R (R u24 Z1223 24) u56 56),Z5521,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2151,(R Z6614 u104 104),Z2151,Z2151⟩,⟨(R u60 Z3054 60),(R Z7590 u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z495,(R (R Z5057 u14 14) u78 78),Z495,Z495⟩,⟨Z1411,Z5962,Z1411,Z1411⟩,⟨(R u45 Z2334 45),Z6743,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3425,(R Z7805 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z906,(R (R Z5151 u14 14) u78 78),Z906,Z906⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6142 u108 108),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2553 113),(R Z6924 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4165 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5353,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6432,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z7380 u108 108),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R Z324 u39 39),Z4772,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1321,Z5557,Z1321,Z1321⟩,⟨(R Z2188 u108 108),(R (R Z6650 u64 64) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7690 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z5078 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1442 76),Z6010,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6804,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3503,Z7834,Z3503,Z3503⟩⟩,⟨⟨Z941,Z5196,Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),Z6194,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6993 u104 104),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z991,Z5230,Z991,Z991⟩,⟨Z1750,(R Z6264 u104 104),Z1750,Z1750⟩,⟨(R u113 Z2713 113),Z7101,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4290,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1148,Z5420,Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z6522,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2965,(R Z7523 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z360,Z4815,Z360,Z360⟩,⟨Z1357,Z5657,Z1357,Z1357⟩,⟨(R u60 Z2259 60),Z6694,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u120 Z3310 120),Z7725,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5106 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),Z6062,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),Z6843,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3615⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3990,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1007 24),Z5283,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u99 Z1800 99),Z6364,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2768,(R Z7156 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z4422,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z5459,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2056 u56 56),Z6558,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7555,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4849,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5754,Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z6728,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3355,Z7754,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5131 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1509 29),(R Z6098 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2525 49),Z6869,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4138 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1039,Z5329,Z1039,Z1039⟩,⟨(R Z1839 u35 35),(R Z6400 u64 64),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u63 Z2805 63),(R Z7275 u108 108),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4756 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,Z5532,Z1254,Z1254⟩,⟨Z2159,(R (R Z6626 u64 64) u104 104),Z2159,Z2159⟩,⟨(R u60 Z3061 60),(R Z7607 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5061 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1415,Z5978,Z1415,Z1415⟩,⟨(R u109 Z2357 109),(R Z6747 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R (R Z7811 u64 64) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z921,(R (R Z5159 u14 14) u78 78),Z921,Z921⟩,⟨(R u29 Z1567 29),Z6150,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),(R Z6952 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4171 u14 14) u78 78),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1107 24),Z5358,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1937,Z6440,Z1937,Z1937⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z7396 u64 64),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4782,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1330,Z5589,Z1330,Z1330⟩,⟨Z2212,Z6658,Z2212,Z2212⟩,⟨(R (R Z3182 u61 61) u64 64),Z7695,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z555,(R (R Z5083 u14 14) u78 78),Z555,Z555⟩,⟨Z1450,Z6018,Z1450,Z1450⟩,⟨(R u109 Z2421 109),(R Z6810 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3545,(R Z7842 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z960,Z5203,Z960,Z960⟩,⟨(R u80 Z1644 80),Z6212,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2614 113),(R Z7010 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z995 24),Z5245,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1755,Z6274,Z1755,Z1755⟩,⟨(R u113 Z2726 113),(R Z7121 u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z180,Z4322,Z180,Z180⟩,⟨(R u24 Z1158 24),Z5425,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6530 u64 64),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2989,(R Z7540 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u24 Z369 24),Z4824,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1363,Z5670,Z1363,Z1363⟩,⟨(R u45 Z2299 45),(R Z6706 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,(R (R Z7741 u104 104) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5113 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1494 93),(R Z6074 u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R (R Z6856 u104 104) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,Z5301,Z1018,Z1018⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6376 u108 108),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u120 Z2772 120),(R Z7180 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4518,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1204 24),Z5474,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2115 109),(R Z6566 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z3018 63),Z7578,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z455,Z4859,Z455,Z455⟩,⟨Z1401,Z5800,Z1401,Z1401⟩,⟨(R u109 Z2324 109),Z6732,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,(R Z7762 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5138 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z6116,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),Z6890,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4146 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z5334,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1854 99),Z6412,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z7312 u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4761 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),Z5537,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R Z6634 u108 108),Z2180,Z2180⟩,⟨(R u60 Z3068 60),(R Z7615 u108 108),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5066 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u60 Z1422 60),Z5990,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2363 109),Z6777,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3489,(R Z7820 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z926,(R (R Z5173 u14 14) u78 78),Z926,Z926⟩,⟨(R u93 Z1581 93),Z6158,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),(R Z6963 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4194,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1120,Z5368,Z1120,Z1120⟩,⟨Z1947,(R Z6448 u64 64),Z1947,Z1947⟩,⟨(R Z2916 u61 61),Z7495,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u103 Z341 103),Z4788,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1343,Z5601,Z1343,Z1343⟩,⟨(R u99 Z2233 99),Z6668,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3198,(R Z7707 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5090 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1461 u124 124),(R Z6026 u64 64),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2457 u16 16),Z6815,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3555,(R Z7852 u64 64),Z3555,Z3555⟩⟩,⟨⟨Z969,Z5211,Z969,Z969⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6220,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R Z7016 u108 108),Z2628,Z2628⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z5259,Z999,Z999⟩,⟨(R Z1760 u97 97),Z6286,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2743,(R (R Z7145 u104 104) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u76 Z184 76),Z4334,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1190,Z5436,Z1190,Z1190⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6542 u108 108),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2993 u124 124),(R Z7544 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z384 80),Z4831,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1380,Z5718,Z1380,Z1380⟩,⟨(R (R u45 Z2312 45) u61 61),Z6713,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3328,(R Z7746 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5118 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1498 93),Z6082,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),(R Z6860 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4122 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,Z5315,Z1025,Z1025⟩,⟨Z1831,Z6384,Z1831,Z1831⟩,⟨(R u120 Z2776 120),(R Z7240 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z270,Z4546,Z270,Z270⟩,⟨(R u24 Z1212 24),Z5512,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2128 109),(R Z6606 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7583,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4874,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1407,Z5954,Z1407,Z1407⟩,⟨Z2329,Z6738,Z2329,Z2329⟩,⟨Z3413,(R (R Z7800 u104 104) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5143 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z6130,Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z6895,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4154 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z5342,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6424 u108 108),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2867 120),(R Z7354 u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z305,Z4768,Z305,Z305⟩,⟨(R u93 Z1299 93),Z5545,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2184 u108 108),(R Z6642 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7625,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5073 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u60 Z1431 60),(R Z6002 u108 108),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6799 u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3496,(R Z7825 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z932,(R (R Z5185 u14 14) u78 78),Z932,Z932⟩,⟨(R u93 Z1593 93),Z6178,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),Z6987,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3767⟩⟩,⟨⟨⟨Z147,Z4227,Z147,Z147⟩,⟨Z1139,Z5380,Z1139,Z1139⟩,⟨Z1956,(R Z6504 u104 104),Z1956,Z1956⟩,⟨(R u113 Z2933 113),(R Z7500 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4797,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1349,Z5623,Z1349,Z1349⟩,⟨Z2244,Z6678,Z2244,Z2244⟩,⟨Z3208,(R Z7713 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5095 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1477 29),Z6036,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6832 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3575⟩,⟨⟨Z980,Z5216,Z980,Z980⟩,⟨Z1723,(R Z6230 u64 64),Z1723,Z1723⟩,⟨(R u120 Z2661 120),(R (R Z7021 u64 64) u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,Z5226,Z988,Z988⟩,⟨Z1736,Z6252,Z1736,Z1736⟩,⟨Z2681,Z7082,Z2681,Z2681⟩⟩,⟨⟨(R Z166 u12 12),Z4258,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1145 u88 88),Z5401,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1971 u104 104),Z6514,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u60 Z2958 60),Z7517,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u24 Z356 24),Z4803,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1354,Z5653,Z1354,Z1354⟩,⟨Z2253,(R Z6688 u64 64),Z2253,Z2253⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7720,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5103 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1487 93),Z6052,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2491 49),(R Z6840 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3978 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,Z5271,Z1004,Z1004⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6358,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u120 Z2762 120),(R (R Z7151 u64 64) u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z194,Z4378,Z194,Z194⟩,⟨(R Z1196 u88 88),Z5449,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6552,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z2998 u124 124),(R Z7550 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4840,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,Z5736,Z1388,Z1388⟩,⟨(R u109 Z2317 109),(R Z6724 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,(R Z7751 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5127 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1504 29),Z6092,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2522,(R Z6866 u108 108),Z2522,Z2522⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4134 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),Z5321,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1836,Z6394,Z1836,Z1836⟩,⟨Z2785,(R Z7266 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z286,(R (R Z4753 u14 14) u78 78),Z286,Z286⟩,⟨(R (R u24 Z1224 24) u56 56),Z5522,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2152,(R Z6616 u104 104),Z2152,Z2152⟩,⟨(R u60 Z3055 60),Z7591,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5058 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1412,Z5966,Z1412,Z1412⟩,⟨(R u45 Z2335 45),Z6744,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3427,(R Z7806 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z907,(R (R Z5152 u14 14) u78 78),Z907,Z907⟩,⟨(R u29 Z1564 29),(R Z6144 u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z6946,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4166 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1096 24),Z5354,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1917 109),Z6434,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7381 u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z325 u39 39),Z4773,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1322,Z5575,Z1322,Z1322⟩,⟨Z2189,(R (R Z6652 u64 64) u108 108),Z2189,Z2189⟩,⟨Z3158,Z7692,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z5079 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1444,Z6012,Z1444,Z1444⟩,⟨(R u109 Z2409 109),(R Z6805 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,Z7835,Z3505,Z3505⟩⟩,⟨⟨Z957,Z5197,Z957,Z957⟩,⟨(R u80 Z1638 80),Z6196,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2605 113),(R Z6994 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z992,Z5233,Z992,Z992⟩,⟨Z1751,(R Z6268 u108 108),Z1751,Z1751⟩,⟨(R u113 Z2714 113),(R Z7106 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4314,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1154 24),Z5421,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1975,Z6524,Z1975,Z1975⟩,⟨Z2978,(R Z7524 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u24 Z363 24),Z4816,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1358,Z5658,Z1358,Z1358⟩,⟨(R Z2264 u12 12),Z6696,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7730,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5108 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z6064,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2497 49),Z6845,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3618⟩⟩,⟨⟨⟨Z35,Z3991,Z35,Z35⟩,⟨(R u24 Z1008 24),Z5292,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z6370 u104 104),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2769,Z7161,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z4426,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,Z5464,Z1200,Z1200⟩,⟨Z2083,Z6560,Z2083,Z2083⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7556 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4852,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5759,Z1395,Z1395⟩,⟨(R u109 Z2321 109),Z6729,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,Z7756,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5132 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1527 93),Z6106,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2526 49),(R Z6873 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4139 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1040 u88 88),Z5330,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1844,Z6406,Z1844,Z1844⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7277 u64 64) u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4757 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1255 29),Z5533,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,(R (R Z6628 u64 64) u104 104),Z2170,Z2170⟩,⟨(R u60 Z3062 60),(R Z7608 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z512,(R (R Z5062 u14 14) u78 78),Z512,Z512⟩,⟨(R u60 Z1417 60),Z5980,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2358 109),(R Z6756 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3463,(R Z7815 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z922,(R (R Z5160 u14 14) u78 78),Z922,Z922⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6152,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2558 113),Z6956,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4182 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1108 24),Z5363,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1940,Z6442,Z1940,Z1940⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z7490,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z334,Z4784,Z334,Z334⟩,⟨Z1335,Z5593,Z1335,Z1335⟩,⟨(R u99 Z2229 99),Z6660,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3195,(R Z7696 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z557,(R (R Z5086 u14 14) u78 78),Z557,Z557⟩,⟨(R u76 Z1451 76),Z6020,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6811 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3546,Z7844,Z3546,Z3546⟩⟩,⟨⟨Z962,Z5206,Z962,Z962⟩,⟨(R u80 Z1648 80),Z6214,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7011 u104 104),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z996 24),Z5247,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1756,Z6276,Z1756,Z1756⟩,⟨Z2731,Z7122,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z181 76),Z4326,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1161,Z5432,Z1161,Z1161⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z6532 u64 64),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2990,(R Z7541 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u24 Z372 24),Z4826,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1368,Z5693,Z1368,Z1368⟩,⟨(R u45 Z2303 45),(R Z6708 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3320,(R Z7742 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5115 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1495 93),(R Z6076 u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),(R Z6857 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4003,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1019,Z5305,Z1019,Z1019⟩,⟨Z1818,Z6378,Z1818,Z1818⟩,⟨(R u120 Z2773 120),(R Z7207 u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z244,Z4526,Z244,Z244⟩,⟨(R u24 Z1206 24),Z5475,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2116 109),(R Z6568 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3041,(R Z7580 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z459,Z4861,Z459,Z459⟩,⟨Z1403,Z5805,Z1403,Z1403⟩,⟨(R u109 Z2325 109),Z6734,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,(R Z7767 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5139 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z6118,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2530 49),Z6891,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4147 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z5338,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,(R Z6418 u104 104),Z1860,Z1860⟩,⟨(R u120 Z2820 120),Z7343,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4762 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1287 93),Z5540,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2181,(R Z6636 u108 108),Z2181,Z2181⟩,⟨(R u60 Z3072 60),(R Z7616 u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z5067 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1424,Z5992,Z1424,Z1424⟩,⟨(R Z2381 u78 78),Z6795,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3491,(R Z7821 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z927,(R (R Z5176 u14 14) u78 78),Z927,Z927⟩,⟨(R u93 Z1582 93),Z6160,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),Z6982,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4206,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1127,Z5373,Z1127,Z1127⟩,⟨Z1948,Z6494,Z1948,Z1948⟩,⟨(R u113 Z2921 113),Z7496,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4789,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1344,Z5603,Z1344,Z1344⟩,⟨(R u99 Z2235 99),(R Z6672 u64 64),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3205,(R Z7709 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5091 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1468 29),(R Z6028 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6817 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3559⟩,⟨⟨Z970,Z5212,Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6222,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2648 60),(R Z7017 u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1000 24),Z5261,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1761 u97 97),Z6288,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2752,(R Z7146 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R u76 Z185 76),Z4350,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1191,Z5438,Z1191,Z1191⟩,⟨Z2041,(R Z6544 u108 108),Z2041,Z2041⟩,⟨(R Z2994 u124 124),(R (R Z7545 u64 64) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z390 80),Z4833,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1382,Z5719,Z1382,Z1382⟩,⟨(R u109 Z2313 109),Z6714,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,(R (R Z7747 u64 64) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z5120 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1499 93),Z6084,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),(R Z6861 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4123 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,Z5316,Z1029,Z1029⟩,⟨Z1832,Z6386,Z1832,Z1832⟩,⟨Z2777,(R Z7241 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z276,Z4554,Z276,Z276⟩,⟨(R u24 Z1213 24),Z5514,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2133 u97 97),(R Z6608 u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7586,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4883,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1408,Z5956,Z1408,Z1408⟩,⟨(R u45 Z2330 45),(R Z6740 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3417,(R (R Z7801 u104 104) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z883,(R (R Z5146 u14 14) u78 78),Z883,Z883⟩,⟨(R u29 Z1554 29),Z6132,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),Z6899,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4155 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z5345,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z6426,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2868 120),(R (R Z7370 u104 104) u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z308,Z4769,Z308,Z308⟩,⟨Z1304,Z5549,Z1304,Z1304⟩,⟨(R Z2185 u108 108),(R Z6644 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7629 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z5074 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1434 u12 12),(R Z6004 u108 108),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2386 45),Z6800,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,(R Z7830 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z933,Z5193,Z933,Z933⟩,⟨(R Z1604 u127 127),Z6180,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2590 49),Z6989,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3771⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4231,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1140,Z5384,Z1140,Z1140⟩,⟨Z1957,(R Z6506 u108 108),Z1957,Z1957⟩,⟨(R u113 Z2934 113),Z7512,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4799,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1350,Z5633,Z1350,Z1350⟩,⟨(R u60 Z2245 60),Z6680,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3209,(R Z7714 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5096 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6038,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u80 Z2471 80),Z6833,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3578⟩,⟨⟨Z983,Z5217,Z983,Z983⟩,⟨Z1725,(R Z6232 u64 64),Z1725,Z1725⟩,⟨(R u120 Z2666 120),Z7024,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z5228,Z989,Z989⟩,⟨Z1737,Z6256,Z1737,Z1737⟩,⟨(R u49 Z2682 49),(R Z7087 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z167 u12 12),Z4266,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1146,Z5410,Z1146,Z1146⟩,⟨(R Z1972 u104 104),Z6516,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2959 60),Z7520,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z357,Z4804,Z357,Z357⟩,⟨Z1355,Z5654,Z1355,Z1355⟩,⟨(R u60 Z2254 60),Z6690,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u120 Z3304 120),Z7721,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5104 u14 14) u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1488 93),Z6058,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2492 49),(R Z6841 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3979 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,Z5272,Z1005,Z1005⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6360,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u120 Z2763 120),(R Z7152 u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4382,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z5455,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2054 u39 39) u56 56),Z6554,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2999,(R (R Z7551 u64 64) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z421 1),Z4842,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1390,Z5738,Z1390,Z1390⟩,⟨(R u109 Z2318 109),Z6725,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,(R Z7752 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5128 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1505 29),Z6094,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2523 49),(R Z6867 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4135 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),Z5327,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1837,Z6396,Z1837,Z1837⟩,⟨Z2787,(R Z7267 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z289,(R (R Z4754 u14 14) u78 78),Z289,Z289⟩,⟨(R (R u24 Z1226 24) u56 56),Z5523,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2156,(R Z6620 u104 104),Z2156,Z2156⟩,⟨(R u60 Z3056 60),(R (R Z7605 u104 104) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z5059 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1413,Z5974,Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z6745,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3428,(R Z7809 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z908,(R (R Z5155 u14 14) u78 78),Z908,Z908⟩,⟨(R u29 Z1565 29),Z6146,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z6948,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4167 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1098 24),Z5356,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1924,Z6436,Z1924,Z1924⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7386,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z329,Z4775,Z329,Z329⟩,⟨Z1323,Z5579,Z1323,Z1323⟩,⟨Z2199,Z6654,Z2199,Z2199⟩,⟨(R (R Z3179 u61 61) u64 64),Z7693,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5081 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u76 Z1445 76),Z6014,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6807,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3506,Z7840,Z3506,Z3506⟩⟩,⟨⟨Z958,Z5201,Z958,Z958⟩,⟨Z1639,(R Z6202 u104 104),Z1639,Z1639⟩,⟨(R u113 Z2612 113),Z6995,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z993,Z5240,Z993,Z993⟩,⟨Z1752,Z6270,Z1752,Z1752⟩,⟨(R u113 Z2719 113),Z7118,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4318,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1155 24),Z5422,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1976 u104 104),Z6526,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2979,Z7525,Z2979,Z2979⟩⟩,⟨⟨(R u24 Z365 24),Z4817,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1359,Z5661,Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R Z6698 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,(R Z7731 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5109 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R Z6070 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z6846,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3994,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1009,Z5293,Z1009,Z1009⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z6372 u104 104),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2770,Z7165,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),Z4470,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1202 24),Z5466,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2084 45),Z6562,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7559,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z5768,Z1396,Z1396⟩,⟨(R u109 Z2322 109),(R Z6730 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,Z7760,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5133 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z6108,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2527 49),Z6876,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4142 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1041 u88 88),Z5331,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u99 Z1847 99),Z6408,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7285,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z296,(R (R Z4758 u14 14) u78 78),Z296,Z296⟩,⟨Z1278,Z5535,Z1278,Z1278⟩,⟨Z2171,(R Z6630 u108 108),Z2171,Z2171⟩,⟨(R u60 Z3066 60),(R Z7612 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z524,(R (R Z5063 u14 14) u78 78),Z524,Z524⟩,⟨Z1418,Z5986,Z1418,Z1418⟩,⟨(R u109 Z2360 109),Z6762,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3465,(R (R Z7816 u64 64) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z923,(R (R Z5163 u14 14) u78 78),Z923,Z923⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6154,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2574,Z6957,Z2574,Z2574⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4183 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),Z5364,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1943,Z6444,Z1943,Z1943⟩,⟨Z2893,(R Z7493 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z336 103),Z4785,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1341,Z5596,Z1341,Z1341⟩,⟨(R u99 Z2230 99),Z6664,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3196,(R (R Z7705 u104 104) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z558,(R (R Z5088 u14 14) u78 78),Z558,Z558⟩,⟨(R u76 Z1453 76),Z6022,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2435,Z6812,Z2435,Z2435⟩,⟨Z3547,Z7846,Z3547,Z3547⟩⟩,⟨⟨Z967,Z5208,Z967,Z967⟩,⟨(R u80 Z1651 80),Z6216,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2616 113),(R Z7014 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,Z5253,Z997,Z997⟩,⟨Z1758,Z6280,Z1758,Z1758⟩,⟨Z2734,Z7126,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z182 76),Z4330,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1186,Z5433,Z1186,Z1186⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z6538 u104 104),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2991,(R Z7542 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z380,Z4827,Z380,Z380⟩,⟨Z1369,Z5708,Z1369,Z1369⟩,⟨(R u45 Z2305 45),(R Z6710 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3323,(R Z7743 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5116 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),Z6078,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),(R Z6858 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4006,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5313,Z1023,Z1023⟩,⟨Z1829,Z6380,Z1829,Z1829⟩,⟨(R u120 Z2774 120),(R Z7219 u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z247,Z4530,Z247,Z247⟩,⟨(R u24 Z1207 24),Z5476,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2121 109),(R (R Z6602 u104 104) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3045,(R Z7581 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4866,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1404,Z5809,Z1404,Z1404⟩,⟨(R u109 Z2326 109),Z6735,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,(R (R Z7797 u104 104) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5141 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),Z6126,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),(R Z6893 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3716⟩⟩,⟨⟨⟨Z87,(R (R Z4150 u14 14) u78 78),Z87,Z87⟩,⟨(R u93 Z1076 93),Z5340,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6420 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z7345 u104 104),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z300,(R (R Z4763 u14 14) u78 78),Z300,Z300⟩,⟨(R u93 Z1292 93),Z5542,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,(R Z6638 u108 108),Z2182,Z2182⟩,⟨(R (R u60 Z3074 60) u64 64),Z7621,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z5068 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u60 Z1426 60),(R Z5998 u104 104),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2382,Z6796,Z2382,Z2382⟩,⟨Z3493,(R (R Z7822 u64 64) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z930,(R (R Z5178 u14 14) u78 78),Z930,Z930⟩,⟨(R u93 Z1590 93),Z6162,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),(R Z6984 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4210,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1128,Z5375,Z1128,Z1128⟩,⟨Z1949,Z6496,Z1949,Z1949⟩,⟨(R u113 Z2927 113),Z7498,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z343,Z4790,Z343,Z343⟩,⟨Z1347,Z5606,Z1347,Z1347⟩,⟨(R Z2238 u108 108),Z6674,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3206,(R Z7710 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5092 u14 14) u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1469 29),Z6030,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6829,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3566⟩,⟨⟨Z971,Z5213,Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6224,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2651 u56 56),(R Z7019 u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1001 24),Z5262,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1762 u97 97),(R Z6292 u64 64),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2754,(R Z7148 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z186,Z4362,Z186,Z186⟩,⟨Z1192,Z5441,Z1192,Z1192⟩,⟨Z2043,Z6546,Z2043,Z2043⟩,⟨(R Z2995 u124 124),(R Z7546 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4836,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1383,Z5720,Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z6720,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R Z7748 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z776,(R (R Z5121 u14 14) u78 78),Z776,Z776⟩,⟨Z1500,Z6086,Z1500,Z1500⟩,⟨(R u113 Z2517 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4126 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,Z5317,Z1030,Z1030⟩,⟨Z1833,Z6388,Z1833,Z1833⟩,⟨Z2778,Z7246,Z2778,Z2778⟩⟩,⟨⟨Z277,Z4562,Z277,Z277⟩,⟨(R u24 Z1215 24),Z5516,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2136,(R Z6610 u104 104),Z2136,Z2136⟩,⟨(R Z3049 u124 124),(R Z7587 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4887,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1409,Z5958,Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R Z6741 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3422,(R (R (R Z7802 u64 64) u104 104) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z894,(R (R Z5148 u14 14) u78 78),Z894,Z894⟩,⟨(R u29 Z1555 29),(R Z6138 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),(R Z6900 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4162 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1088 93),Z5347,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z6428,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2871 120),(R Z7371 u104 104),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z321,Z4770,Z321,Z321⟩,⟨Z1307,Z5552,Z1307,Z1307⟩,⟨(R Z2186 u108 108),(R Z6646 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7631 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z5075 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1440,Z6006,Z1440,Z1440⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6801,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3500,(R (R Z7831 u64 64) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z934,Z5194,Z934,Z934⟩,⟨Z1606,Z6182,Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z6990,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3774⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4247,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1142 u88 88),Z5388,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,(R Z6508 u108 108),Z1967,Z1967⟩,⟨(R u113 Z2939 113),(R Z7514 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z347,Z4800,Z347,Z347⟩,⟨Z1351,Z5636,Z1351,Z1351⟩,⟨Z2247,Z6681,Z2247,Z2247⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7715 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5097 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1484 93),Z6046,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2477 80),Z6834,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3585⟩,⟨⟨Z984,Z5220,Z984,Z984⟩,⟨Z1733,Z6238,Z1733,Z1733⟩,⟨(R u120 Z2667 120),Z7025,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z990 24),Z5229,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1749,(R Z6262 u104 104),Z1749,Z1749⟩,⟨(R u113 Z2708 113),(R Z7099 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z172 76),Z4270,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1147 u88 88),Z5418,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1973 u104 104),Z6520,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z2962 60),(R Z7521 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u24 Z359 24),Z4814,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1356,Z5656,Z1356,Z1356⟩,⟨(R u60 Z2256 60),Z6692,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u120 Z3305 120),(R Z7722 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5105 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),Z6060,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2493 49),Z6842,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1006 24),Z5280,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u99 Z1799 99),Z6362,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u120 Z2764 120),(R Z7155 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4395,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1198 u88 88),Z5457,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2055 u39 39) u56 56),Z6556,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7554,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4844,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5745,Z1391,Z1391⟩,⟨(R u109 Z2319 109),Z6726,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3353,(R (R Z7753 u64 64) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5129 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1507 29),Z6096,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2524 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4137 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z5328,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1838,(R Z6398 u64 64),Z1838,Z1838⟩,⟨(R u63 Z2802 63),(R Z7270 u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z292,(R (R Z4755 u14 14) u78 78),Z292,Z292⟩,⟨(R (R u24 Z1227 24) u56 56),Z5527,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2157,(R Z6624 u104 104),Z2157,Z2157⟩,⟨(R u60 Z3060 60),(R Z7606 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z5060 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1414,Z5976,Z1414,Z1414⟩,⟨(R u109 Z2356 109),Z6746,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R Z7810 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z920,(R (R Z5158 u14 14) u78 78),Z920,Z920⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6148,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2556 113),(R Z6951 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4170 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1099 24),Z5357,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1936,Z6438,Z1936,Z1936⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z7390,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u103 Z330 103),Z4777,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1327,Z5588,Z1327,Z1327⟩,⟨(R Z2210 u35 35),Z6656,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7694,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z554,(R (R Z5082 u14 14) u78 78),Z554,Z554⟩,⟨(R u76 Z1447 76),Z6016,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6808,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3528,(R Z7841 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z959,Z5202,Z959,Z959⟩,⟨(R u80 Z1642 80),Z6210,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z7009 u104 104) u108 108),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z994 24),Z5242,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1753,Z6272,Z1753,Z1753⟩,⟨(R u113 Z2720 113),(R Z7120 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z179,Z4319,Z179,Z179⟩,⟨(R u24 Z1157 24),Z5424,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6528,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2982,(R (R Z7539 u104 104) u108 108),Z2982,Z2982⟩⟩,⟨⟨Z366,Z4819,Z366,Z366⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨(R u45 Z2298 45),Z6704,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3318,(R Z7732 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z724,(R (R Z5110 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1493 93),(R Z6072 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z6847 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1017,Z5296,Z1017,Z1017⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z6374 u108 108),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u120 Z2771 120),(R Z7169 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4474,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1203 24),Z5471,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),Z6564,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3009 60),(R Z7565 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4857,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5772,Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z6731,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,Z7761,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5136 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z6114,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2528 49),(R Z6882 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4145 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,Z5333,Z1042,Z1042⟩,⟨(R u99 Z1848 99),Z6410,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u120 Z2817 120),(R Z7291 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4759 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1281 93),Z5536,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,(R Z6632 u108 108),Z2179,Z2179⟩,⟨(R u60 Z3067 60),(R Z7614 u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z531,(R (R Z5064 u14 14) u78 78),Z531,Z531⟩,⟨(R u60 Z1420 60),Z5988,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2361 109),(R Z6771 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3488,(R Z7818 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z924,(R (R Z5172 u14 14) u78 78),Z924,Z924⟩,⟨(R u93 Z1580 93),Z6156,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R Z6958 u64 64),Z2575,Z2575⟩,Z3761⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4190,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1114,Z5366,Z1114,Z1114⟩,⟨Z1946,(R Z6446 u64 64),Z1946,Z1946⟩,⟨(R u49 Z2895 49),(R Z7494 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,Z4787,Z340,Z340⟩,⟨Z1342,Z5598,Z1342,Z1342⟩,⟨(R u99 Z2232 99),Z6666,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3197,(R Z7706 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z564,(R (R Z5089 u14 14) u78 78),Z564,Z564⟩,⟨(R u76 Z1456 76),Z6024,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R Z2456 u64 64),Z6813,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3550,(R Z7848 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z968,Z5210,Z968,Z968⟩,⟨(R Z1654 u88 88),Z6218,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z7015 u64 64) u104 104),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,Z5258,Z998,Z998⟩,⟨(R Z1759 u97 97),Z6284,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2742,(R Z7129 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z183,Z4331,Z183,Z183⟩,⟨Z1187,Z5434,Z1187,Z1187⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6540 u104 104),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2992,(R Z7543 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z381 80),Z4828,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1370,Z5710,Z1370,Z1370⟩,⟨(R u45 Z2306 45),(R Z6712 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R Z7745 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5117 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1497 93),Z6080,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R Z6859 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4042,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1024,Z5314,Z1024,Z1024⟩,⟨Z1830,Z6382,Z1830,Z1830⟩,⟨(R u120 Z2775 120),Z7238,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z263,Z4534,Z263,Z263⟩,⟨(R u24 Z1209 24),Z5479,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2122 109),(R (R Z6604 u104 104) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7582,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4870,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1406,Z5845,Z1406,Z1406⟩,⟨(R u109 Z2328 109),Z6737,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3412,(R (R Z7798 u104 104) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5142 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1552 u78 78),Z6128,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2532 49),(R Z6894 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3718⟩⟩,⟨⟨⟨Z88,(R (R Z4151 u14 14) u78 78),Z88,Z88⟩,⟨(R u93 Z1077 93),Z5341,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z6422 u108 108),Z1871,Z1871⟩,⟨(R u103 Z2829 103),Z7351,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z302,(R (R Z4766 u14 14) u78 78),Z302,Z302⟩,⟨(R u93 Z1293 93),Z5544,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2183 u108 108),(R Z6640 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7622 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z5071 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u60 Z1428 60),(R Z6000 u104 104),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2383 45),(R Z6798 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,(R Z7824 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z931,(R (R Z5181 u14 14) u78 78),Z931,Z931⟩,⟨(R u93 Z1591 93),(R Z6166 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),(R Z6985 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3765⟩⟩,⟨⟨⟨Z141,Z4219,Z141,Z141⟩,⟨Z1138,Z5376,Z1138,Z1138⟩,⟨Z1950,(R Z6502 u104 104),Z1950,Z1950⟩,⟨(R u113 Z2928 113),Z7499,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4792,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1348,Z5608,Z1348,Z1348⟩,⟨Z2243,Z6676,Z2243,Z2243⟩,⟨Z3207,(R Z7712 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5093 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1473 29),Z6034,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6831 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3572⟩,⟨⟨Z979,Z5215,Z979,Z979⟩,⟨Z1712,Z6226,Z1712,Z1712⟩,⟨(R u120 Z2660 120),(R Z7020 u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1002 24),Z5263,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1763 u97 97),Z6350,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2757 u56 56),(R Z7149 u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z187 76),Z4370,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1193,Z5444,Z1193,Z1193⟩,⟨Z2045,Z6548,Z2045,Z2045⟩,⟨(R Z2996 u124 124),(R Z7547 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z406,Z4838,Z406,Z406⟩,⟨Z1384,Z5723,Z1384,Z1384⟩,⟨(R u109 Z2315 109),Z6721,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,(R Z7749 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5122 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1501 29),Z6088,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),(R Z6863 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4130 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,Z5318,Z1031,Z1031⟩,⟨Z1834,Z6390,Z1834,Z1834⟩,⟨Z2779,(R Z7249 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z283,(R (R Z4751 u14 14) u78 78),Z283,Z283⟩,⟨(R u24 Z1218 24),Z5519,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2150,(R Z6612 u104 104),Z2150,Z2150⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7589 u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4892,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1410,Z5960,Z1410,Z1410⟩,⟨(R u45 Z2332 45),Z6742,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3424,(R Z7803 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z904,(R (R Z5150 u14 14) u78 78),Z904,Z904⟩,⟨(R u29 Z1556 29),(R Z6140 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),(R Z6909 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4163 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,Z5350,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6430,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2877 120),(R Z7375 u104 104),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4771,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1309,Z5554,Z1309,Z1309⟩,⟨Z2187,(R Z6648 u108 108),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7689 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z5077 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1441,Z6008,Z1441,Z1441⟩,⟨(R u45 Z2395 45),Z6803,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,(R (R Z7832 u64 64) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z936,Z5195,Z936,Z936⟩,⟨(R u24 Z1611 24),Z6192,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2603 113),(R Z6991 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3793⟩⟩,⟨⟨⟨Z164,Z4254,Z164,Z164⟩,⟨(R Z1143 u88 88),Z5397,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,Z6510,Z1968,Z1968⟩,⟨Z2942,(R Z7515 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z353,Z4801,Z353,Z353⟩,⟨Z1352,Z5638,Z1352,Z1352⟩,⟨(R u60 Z2248 60),Z6682,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7716 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5100 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1485 93),Z6048,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6837,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3589⟩,⟨⟨Z985,Z5223,Z985,Z985⟩,⟨Z1734,Z6242,Z1734,Z1734⟩,⟨(R u120 Z2673 120),Z7029,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35578 ok35578)
