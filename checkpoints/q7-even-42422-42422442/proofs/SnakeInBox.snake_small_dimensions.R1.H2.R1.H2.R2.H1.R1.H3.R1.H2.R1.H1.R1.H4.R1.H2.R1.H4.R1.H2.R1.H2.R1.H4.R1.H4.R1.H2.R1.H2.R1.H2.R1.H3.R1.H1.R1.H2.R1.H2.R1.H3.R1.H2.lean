import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s23860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971123422527516) (lf 57349) (lf 57349)) (node (lf 999903581552459926) (lf 8264952088618760306734) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575601) (lf 17181818990) (lf 12953575601) (lf 12953575601)) (lf 16040960235)) (node (node (lf 9731907719) (lf 16107044931) (lf 9731907719) (lf 9731907719)) (node (lf 90673421238059478307651596) (lf 1130531058946473992) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 15973728398) (lf 16443416757)) (node (node (lf 44531361898509) (lf 6641602569237720039448) (lf 44531361898509) (lf 44531361898509)) (node (lf 62126769446929) (lf 1130533259983028262) (lf 62126769446929) (lf 62126769446929)) (lf 14564384981) (lf 3391773)) (node (node (lf 47830836387863) (lf 7896071240443822080028) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581237) (lf 8707601871202370748430) (lf 1581237) (lf 1581237)) (lf 140752589668572) (lf 3490139))) (node (node (node (lf 1597579) (lf 783720904101576748) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 8264961099116549947444) (lf 99517413499013) (lf 99517413499013)) (node (lf 1745093) (lf 140749300170800) (lf 1745093) (lf 1745093)) (lf 7584211051)) (node (node (lf 24740957888517) (lf 8855139796094808195088) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707655931444491223180) (lf 891797948303196180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 64327403610133) (lf 2023641)) (node (node (lf 79724123619464) (lf 8855247886883911794712) (lf 79724123619464) (lf 79724123619464)) (node (lf 1080969475564863632) (lf 1130522266879852612) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 778333) (lf 3457325)) (node (node (lf 100615985488007) (lf 94568603549726) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 118757322850326) (lf 2056381) (lf 2056381)) (lf 1925315) (lf 3309929))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 8855392018564662329398) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1630343) (lf 62129856946225)) (node (node (lf 11610988677) (lf 8264925050528321617936) (lf 11610988677) (lf 11610988677)) (node (lf 131404458762415) (lf 13154607172) (lf 131404458762415) (lf 131404458762415)) (lf 1761367) (lf 17248952513)) (node (node (lf 46732801155093) (lf 8855401009271242670104) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950764785684) (lf 135249057988616) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 6510321749) (lf 3506497)) (node (node (lf 1261056275853246472) (lf 116558836432926) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4094009373) (lf 17181212708) (lf 4094009373) (lf 4094009373)) (lf 15906676901) (lf 3416479))) (node (node (node (lf 4765048839) (lf 1080980471888609364) (lf 4765048839) (lf 4765048839)) (node (lf 7181017131) (lf 8855401042256591503444) (lf 7181017131) (lf 7181017131)) (lf 118760544960648) (lf 141303419314353)) (node (node (lf 96216999387271) (lf 123154966773776) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189365777) (lf 891802896575283236) (lf 26941189365777) (lf 26941189365777)) (lf 135804653068487) (lf 3178761)) (node (node (lf 99516071190661) (lf 7822194192156302082076) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730988573316399126) (lf 17181016076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15101321431) (lf 3293515)) (node (node (lf 10478164998020038606868) (lf 8855247897879028072492) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516143) (lf 17181474884) (lf 516143) (lf 516143)) (lf 15638257863) (lf 734172511369134104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774708756708950046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 7822284274044454305838) (lf 319523) (lf 319523)) (node (lf 565315) (lf 6494001601647080685604) (lf 565315) (lf 565315)) (lf 13429734148749317144620)) (node (node (lf 10268844169) (lf 6420151563962208682000) (lf 10268844169) (lf 10268844169)) (node (lf 130303739125925) (lf 738675560435449868) (lf 130303739125925) (lf 130303739125925)) (lf 184725470322704) (lf 7986896951)) (node (node (lf 44531361882121) (lf 8264916047727113371672) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783057) (lf 882802294390292528) (lf 106114751783057) (lf 106114751783057)) (lf 1777879) (lf 3522845)) (node (node (lf 84023517546404981246148614) (lf 8265096193911231774748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516157) (lf 90169885884436) (lf 516157) (lf 516157)) (lf 876645) (lf 3408225))) (node (node (node (lf 872488965) (lf 864785697394393132) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 7896161325630509187124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 1153040265150922822) (lf 15369543813) (lf 15369543813)) (lf 13503521126143666995246)) (node (node (lf 9731940491) (lf 7084261372214724771856) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 792718756635082774) (lf 1433647) (lf 1433647)) (lf 134704738771155) (lf 2007257)) (node (node (lf 96766755176584) (lf 8264961083723387158552) (lf 96766755176584) (lf 96766755176584)) (node (lf 7717969971) (lf 1130537662727225452) (lf 7717969971) (lf 7717969971)) (lf 12765570287955020955674) (lf 3424565)) (node (node (lf 7895918115861830975622) (lf 7084360459103108497438) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466539) (lf 1153018271696814102) (lf 1466539) (lf 1466539)) (lf 1597603) (lf 3211631))) (node (node (node (lf 13221666949) (lf 12215148598) (lf 13221666949) (lf 13221666949)) (node (lf 3288653833) (lf 123157516910646) (lf 3288653833) (lf 3288653833)) (lf 14430036103) (lf 62129722695729)) (node (node (lf 17043571204107) (lf 8855247882485865283600) (lf 17043571204107) (lf 17043571204107)) (node (lf 131404458746023) (lf 14496235547) (lf 131404458746023) (lf 131404458746023)) (lf 48934106488855) (lf 3162371)) (node (node (lf 46732801122309) (lf 131951596797976) (lf 46732801122309) (lf 46732801122309)) (node (lf 16443154597) (lf 8560081958509419560968) (lf 16443154597) (lf 16443154597)) (lf 1843421) (lf 3195205)) (node (node (lf 10268876937) (lf 8855446048566051340318) (lf 10268876937) (lf 10268876937)) (node (lf 12685058221) (lf 130853024677926) (lf 12685058221) (lf 12685058221)) (lf 1892455) (lf 3441023))) (node (node (node (lf 13355786375) (lf 1008923970718318627) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 123159664394326) (lf 15772000427) (lf 15772000427)) (lf 127557845942408) (lf 1153054011731804336)) (node (node (lf 11745239183) (lf 6715317487938654404632) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622097) (lf 1107975678689460260) (lf 35737416622097) (lf 35737416622097)) (lf 9076798002144061571222) (lf 3244303)) (node (node (lf 117108525670533) (lf 7822203199355556839452) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819292327) (lf 6051207674188580175886) (lf 12819292327) (lf 12819292327)) (lf 14967038111) (lf 3244369)) (node (node (lf 990878240020267148) (lf 8264961094718503436332) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 14496235600) (lf 12953575583) (lf 12953575583)) (lf 16040911015) (lf 954852741401444376)))) (node (node (node (node (lf 1335429) (lf 864777994370547742) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 105564793733166) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1153018272636338212) (lf 1614019) (lf 1614019)) (lf 132507057873069)) (node (node (lf 5033287691) (lf 83572547584016) (lf 5033287691) (lf 5033287691)) (node (lf 103915728511117) (lf 10403037198) (lf 103915728511117) (lf 103915728511117)) (lf 14430150867) (lf 13798700558169410289718)) (node (node (lf 10035389090457605750796) (lf 7084333434206809341976) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132504104607917) (lf 1130522265537675312) (lf 132504104607917) (lf 132504104607917)) (lf 15101272277) (lf 3473695)) (node (node (lf 87421443301511) (lf 8855446047466539712540) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 17181081620) (lf 516147) (lf 516147)) (lf 1925349) (lf 3514795))) (node (node (node (lf 2483134469) (lf 11544059948) (lf 2483134469) (lf 2483134469)) (node (lf 3691372583) (lf 8265105214304626065460) (lf 3691372583) (lf 3691372583)) (lf 1630279) (lf 132507192058031)) (node (node (lf 86321394720901) (lf 6641602564839673528336) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 11007123492) (lf 61026049777679) (lf 61026049777679)) (lf 121510599237781) (lf 1153056760913527000)) (node (node (lf 14161191059) (lf 8265006119719660945432) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 82472499068936) (lf 12282388627) (lf 12282388627)) (lf 1810587) (lf 3391803)) (node (node (lf 1253401) (lf 98966650126366) (lf 1253401) (lf 1253401)) (node (lf 2056363) (lf 108862657576996) (lf 2056363) (lf 2056363)) (lf 7047258181) (lf 3375473))) (node (node (node (lf 1543577607) (lf 963877535526600768) (lf 1543577607) (lf 1543577607)) (node (lf 7046832165) (lf 8855392024062220468288) (lf 7046832165) (lf 7046832165)) (lf 15638143175) (lf 141303419363565)) (node (node (lf 25840603750407) (lf 100065222246416) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781505959783715651750) (lf 15973179502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 103367511432038939215151174) (lf 3227907)) (node (node (lf 99516071190675) (lf 7084261378811794538524) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 6051198665889813790732) (lf 65424633258023) (lf 65424633258023)) (lf 1810589) (lf 3162439)) (node (node (lf 253979) (lf 7822203208151649861676) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 108863462883376) (lf 4362592311) (lf 4362592311)) (lf 7047274535) (lf 878287698908119056))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 16845438984) (lf 1417261) (lf 1417261)) (lf 14765555852) (lf 16577880243)) (node (node (lf 96217938911367) (lf 8855139800492854706200) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288702993) (lf 882796796832153638) (lf 3288702993) (lf 3288702993)) (lf 1777753) (lf 3178773)) (node (node (lf 7822122132367603810436) (lf 7822230220953321111580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 118756785979406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332555800657) (lf 3424599)) (node (node (lf 1302559) (lf 8855301941074556616748) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 127557845188696) (lf 864796144030826654) (lf 864796144030826654)) (lf 1621357445551800420) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 1080971123556745246) (lf 1335431) (lf 1335431)) (node (lf 3557138469) (lf 8855401021365870575662) (lf 3557138469) (lf 3557138469)) (node (lf 1459221260487139394) (lf 1153049058962374692) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16175177901)) (node (node (lf 1155085) (lf 6641530507245635469328) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 747682760227078164) (lf 130304812884133) (lf 130304812884133)) (lf 14430134419) (lf 2023669)) (node (node (lf 97316511015053) (lf 8855220865286147522584) (lf 97316511015053) (lf 97316511015053)) (node (lf 1080969475564880044) (lf 1130534360165761072) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1843417) (lf 3309863)) (node (node (lf 118207768879239) (lf 6641602572536254922782) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 90170020102166) (lf 1564861) (lf 1564861)) (lf 1990887) (lf 3309923))) (node (node (node (lf 9463472261) (lf 11678277678) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 131953475846196) (lf 819750800901554310) (lf 819750800901554310)) (lf 12027736550504384708614) (lf 1080995317913796782)) (node (node (lf 10537279629) (lf 8855211853688846254096) (lf 10537279629) (lf 10537279629)) (node (lf 97318524510375) (lf 11811553307) (lf 97318524510375) (lf 97318524510375)) (lf 8117540287063797563540) (lf 210014640521278)) (node (node (lf 29139004465171) (lf 8265096191712208519192) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140480991253) (lf 9127460872) (lf 29140480991253) (lf 29140480991253)) (lf 2056403) (lf 3375425)) (node (node (lf 48929945329673) (lf 8265006123018195828766) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575917) (lf 129753378816036) (lf 4362575917) (lf 4362575917)) (lf 7852564549) (lf 3277175))) (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (node (lf 1333122667527847972) (lf 117660629778496) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 14564237449) (lf 141303419363505)) (node (node (lf 87420906365067) (lf 105562780467216) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959233624260750) (lf 2097307) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311441748167) (lf 3326211)) (node (node (lf 117110136283283) (lf 86871887822876) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578662) (lf 108861046964236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510338079) (lf 3293511)) (node (node (lf 1269899) (lf 95669054717996) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 17181311024) (lf 4228309039) (lf 4228309039)) (lf 7986798663) (lf 963877532305375248))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 1130500272620437512) (lf 59926403915789) (lf 59926403915789)) (lf 16040648847) (lf 13724904574675183108148)) (node (node (lf 6420178585566483398790) (lf 8264852997332330070040) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695672337) (lf 972868789379727398) (lf 62125695672337) (lf 62125695672337)) (lf 53332287332377) (lf 3326231)) (node (node (lf 7822230220957885309060) (lf 98966515908636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953510041) (lf 7231862345302922264590) (lf 12953510041) (lf 12953510041)) (lf 1585320401457315920) (lf 3342681)) (node (node (lf 10551960982613777399822) (lf 117659287601196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028284) (lf 135255500439656) (lf 175926223028284) (lf 175926223028284)) (lf 1908965) (lf 810737553593761820))))) (node (node (node (node (node (lf 90117) (lf 10940022812) (lf 90117) (lf 90117)) (node (lf 999903581552459918) (lf 98967723868206) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559217) (lf 135256305746036) (lf 12953559217) (lf 12953559217)) (lf 1126030764565946538)) (node (node (lf 10268778631) (lf 16107724912) (lf 10268778631) (lf 10268778631)) (node (lf 90673421238059478307602444) (lf 1130533257969762312) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 130856783495310) (lf 134705544077493)) (node (node (lf 44531361898505) (lf 6715389545532692463640) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751783085) (lf 1130534359494672422) (lf 106114751783085) (lf 106114751783085)) (lf 119311441764505) (lf 3440925)) (node (node (lf 47832447000599) (lf 8855301932278463594524) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482905) (lf 9076536752677232869390) (lf 1482905) (lf 1482905)) (lf 140752589668568) (lf 3539291))) (node (node (node (lf 1597587) (lf 810742494416699427) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (node (lf 1876165) (lf 1153040263674527792) (lf 1876165) (lf 1876165)) (lf 7584210991)) (node (node (lf 9887652990688889487364) (lf 85771570872336) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 10403102742) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 64327135043605) (lf 17248985321)) (node (node (lf 792713258540826760) (lf 98966247473176) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466419) (lf 1130531063107223622) (lf 1466419) (lf 1466419)) (lf 761939) (lf 3359023)) (node (node (lf 118208171532423) (lf 7822203200455068467230) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 127553416003606) (lf 1564851) (lf 1564851)) (lf 1925283) (lf 3244397))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (node (lf 3288653861) (lf 116560447045686) (lf 3288653861) (lf 3288653861)) (lf 15503909063) (lf 62129856913489)) (node (node (lf 11611119757) (lf 8855220860888101011472) (lf 11611119757) (lf 11611119757)) (node (lf 131403519221903) (lf 13288128539) (lf 131403519221903) (lf 131403519221903)) (lf 65426915254355) (lf 17248821441)) (node (node (lf 29139004465157) (lf 117657945423896) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170917) (lf 17180983304) (lf 12148170917) (lf 12148170917)) (lf 6510321693) (lf 3522881)) (node (node (lf 84122774184073) (lf 8265105202209998159902) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 96768163708966) (lf 12953559221) (lf 12953559221)) (lf 16443547845) (lf 3359103))) (node (node (node (lf 9597689991) (lf 14228414548) (lf 9597689991) (lf 9597689991)) (node (lf 7181033515) (lf 117661971955796) (lf 7181033515) (lf 7181033515)) (lf 127556637982856) (lf 1153054011731837160)) (node (node (lf 9731956871) (lf 131951059927056) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688749) (lf 1130512369127571492) (lf 62125695688749) (lf 62125695688749)) (lf 135804116066455) (lf 3326217)) (node (node (lf 117108257235077) (lf 8855211860285916020764) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388647) (lf 7231862344203410636812) (lf 12282388647) (lf 12282388647)) (lf 1843423) (lf 3342667)) (node (node (lf 10478164998020038606860) (lf 98967589650476) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516127) (lf 118760544075846) (lf 516127) (lf 516127)) (lf 15638257831) (lf 774708756306296856)))) (node (node (node (node (lf 1106053) (lf 783715955963707422) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 7896071250339426730030) (lf 352291) (lf 352291)) (node (lf 581699) (lf 7305703376888051138596) (lf 581699) (lf 581699)) (lf 1639371844329750572)) (node (node (lf 684626317392527492) (lf 6641512492847125954576) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511141) (lf 1130494775330652172) (lf 103915728511141) (lf 103915728511141)) (lf 1513271053890756624) (lf 7986798679)) (node (node (lf 44533509398541) (lf 8855211858086892765208) (lf 44533509398541) (lf 44533509398541)) (node (lf 132504104607919) (lf 1130512369932877872) (lf 132504104607919) (lf 132504104607919)) (lf 14564384921) (lf 3359007)) (node (node (lf 87421443301523) (lf 8855392004271011168284) (lf 87421443301523) (lf 87421443301523)) (node (lf 499763) (lf 96766955749396) (lf 499763) (lf 499763)) (lf 942181) (lf 3440993))) (node (node (node (lf 1409359877) (lf 864785690951942188) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682161262724) (lf 8265096207105371308084) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 15369674949) (lf 16175194347)) (node (node (lf 95118293049483) (lf 7822131135164449013776) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189316623) (lf 891797948437413910) (lf 26941189316623) (lf 26941189316623)) (lf 119311307530389) (lf 2105577)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 76974940848136) (lf 12282405043) (lf 12282405043)) (lf 1827037) (lf 3359031)) (node (node (lf 7896026205551489900690) (lf 7822230222052832739358) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466523) (lf 91270471270436) (lf 1466523) (lf 1466523)) (lf 8929278100447367282850) (lf 3244399))) (node (node (node (lf 13221798021) (lf 12214362166) (lf 13221798021) (lf 13221798021)) (node (lf 7046832167) (lf 131953610063926) (lf 7046832167) (lf 7046832167)) (lf 14564253893) (lf 62129454063665)) (node (node (lf 17043571204103) (lf 98965710602256) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403384938639) (lf 14496784472) (lf 131403384938639) (lf 131403384938639)) (lf 65426915254295) (lf 3187075)) (node (node (lf 83418980732527781374738436) (lf 6346391615862070296604) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16443154581) (lf 1153018270757289992) (lf 16443154581) (lf 16443154581)) (lf 15101304989) (lf 3227973)) (node (node (lf 14563877001) (lf 123155906297886) (lf 14563877001) (lf 14563877001)) (node (lf 12685058205) (lf 135251071254566) (lf 12685058205) (lf 12685058205)) (lf 7449944167) (lf 3506559))) (node (node (node (lf 10134610055) (lf 1008923970718318659) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 131955757547606) (lf 11745452171) (lf 11745452171)) (lf 1486246156182241290) (lf 1153054011597586608)) (node (node (lf 96217938911371) (lf 7084252369413516525592) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446959) (lf 140754334023716) (lf 62126769446959) (lf 62126769446959)) (lf 9076770979996205891734) (lf 3375377)) (node (node (lf 117110136348821) (lf 7895990175650529263644) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282290327) (lf 90169483231246) (lf 12282290327) (lf 12282290327)) (lf 1826975) (lf 3391829)) (node (node (lf 990895282651873428) (lf 100067101294636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 15570108496) (lf 12819292335) (lf 12819292335)) (lf 16577781927) (lf 954870333587488792)))) (node (node (node (node (lf 1597573) (lf 878307491057238046) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 7896161322331974303790) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 8707745998485074772004) (lf 1630403) (lf 1630403)) (lf 15906726061)) (node (node (lf 9597722763) (lf 5829873768000938803216) (lf 9597722763) (lf 9597722763)) (node (lf 130304812916909) (lf 16845488142) (lf 130304812916909) (lf 130304812916909)) (lf 16309199059) (lf 16577880279)) (node (node (lf 10035389090457605750792) (lf 7822203197156533583896) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132503030833297) (lf 1044931880975925296) (lf 132503030833297) (lf 132503030833297)) (lf 1777877) (lf 3490079)) (node (node (lf 100615985504407) (lf 123155772080156) (lf 100615985504407) (lf 100615985504407)) (node (lf 516123) (lf 7231862348601457147924) (lf 516123) (lf 516123)) (lf 1876163) (lf 3539297))) (node (node (node (lf 4630618117) (lf 11543273516) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 8855401024664405458996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1468229559387742274) (lf 16175194287)) (node (node (lf 95117487743109) (lf 7084324422609508073488) (lf 95117487743109) (lf 95117487743109)) (node (lf 91276186993368266130636814) (lf 16845668388) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 119311307415701) (lf 2056435)) (node (node (lf 14161207443) (lf 8855301930079440338968) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 90169080578056) (lf 16308953267) (lf 16308953267)) (lf 1827027) (lf 3506491)) (node (node (lf 13745439023113) (lf 8264961087021922041886) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056347) (lf 11006509092) (lf 2056347) (lf 2056347)) (lf 7047258149) (lf 3482023))) (node (node (node (lf 2617319431) (lf 1080969471201927232) (lf 2617319431) (lf 2617319431)) (node (lf 7046733833) (lf 116561118134336) (lf 7046733833) (lf 7046733833)) (lf 14564253833) (lf 132507192107185)) (node (node (lf 9961376916589078724614) (lf 7822284257551779889168) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781442908838841073806) (lf 16846274670) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 103366625961301253300994070) (lf 3260675)) (node (node (lf 117108257235091) (lf 7822131141761518780444) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258007) (lf 90169349013516) (lf 65424633258007) (lf 65424633258007)) (lf 1826911) (lf 3211591)) (node (node (lf 1286299) (lf 7895990184446622285868) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 118759067680816) (lf 4362592303) (lf 4362592303)) (lf 7986864231) (lf 878288798419763216))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (node (lf 26941055131685) (lf 738675560167014408) (lf 26941055131685) (lf 26941055131685)) (lf 15839297676) (lf 16309182643)) (node (node (lf 10671480967) (lf 85772107743256) (lf 10671480967) (lf 10671480967)) (node (lf 7583703085) (lf 891803996086911014) (lf 7583703085) (lf 7583703085)) (lf 53332287348821) (lf 3277077)) (node (node (lf 7822230220957885309074) (lf 7896017197248293535772) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953510069) (lf 135249460641806) (lf 12953510069) (lf 12953510069)) (lf 12986944728738600517712) (lf 3490135)) (node (node (lf 10551816850382935736334) (lf 105564659515436) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 135254426697816) (lf 1581121) (lf 1581121)) (lf 16175145191) (lf 734173611149213724)))) (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 117659421818926) (lf 29140078338053) (lf 29140078338053)) (node (lf 1459212463387459588) (lf 8560081975002093977638) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 15906676909)) (node (node (lf 24740957888523) (lf 6715317483540607893520) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 1130494775867523092) (lf 130303739076749) (lf 130303739076749)) (lf 1744981) (lf 17249001705)) (node (node (lf 97316511015049) (lf 95667712540696) (lf 97316511015049) (lf 97316511015049)) (node (lf 1080961229026328720) (lf 1130537658700693552) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15101272217) (lf 3326247)) (node (node (lf 118209782161559) (lf 7084324430306089467934) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 91269531746326) (lf 1548467) (lf 1548467)) (lf 1892547) (lf 3178857))) (node (node (node (lf 10000343173) (lf 13087653934) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 7822284278442500816950) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12027736550504384708614) (lf 1974385)) (node (node (lf 11611021453) (lf 94567664025616) (lf 11611021453) (lf 11611021453)) (node (lf 105015240155303) (lf 11812429872) (lf 105015240155303) (lf 105015240155303)) (lf 9003002018649834406036) (lf 210014103650366)) (node (node (lf 46731190509587) (lf 8855392002071987912728) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987297813) (lf 118756383326216) (lf 64324987297813) (lf 64324987297813)) (lf 1728667) (lf 3408193)) (node (node (lf 1261021641035644936) (lf 8855301933377975222302) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575901) (lf 130852890460196) (lf 4362575901) (lf 4362575901)) (lf 6778560549) (lf 3449251))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (node (lf 1333122667527847944) (lf 8855446067257749012544) (lf 1333122667527847944) (lf 1333122667527847944)) (lf 15637979273) (lf 141303419347177)) (node (node (lf 96216999387275) (lf 8855391997673941401616) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 2097403) (lf 1450033) (lf 1450033)) (lf 122610110881991) (lf 3449251)) (node (node (lf 86321931657349) (lf 6420241642551826022428) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544503578646) (lf 9395896332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 778327) (lf 3342663)) (node (node (lf 1286173) (lf 7822230229749414133804) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 108864805060676) (lf 4228309023) (lf 4228309023)) (lf 7986798631) (lf 10939924496))) (node (node (node (lf 1140924423) (lf 15033172035) (lf 1140924423) (lf 1140924423)) (node (lf 90671650296583557193433100) (lf 1130512367248523272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 15973728454) (lf 16443662549)) (node (node (lf 1187857) (lf 8855148807692109463576) (lf 1187857) (lf 1187857)) (node (lf 4362477585) (lf 1130522264866586662) (lf 4362477585) (lf 4362477585)) (lf 1549287205854937112) (lf 3424537)) (node (node (lf 1237015) (lf 7822239228152575868956) (lf 1237015) (lf 1237015)) (node (lf 1581239) (lf 7305649321597894688782) (lf 1581239) (lf 1581239)) (lf 1585320401323098192) (lf 3359067)) (node (node (lf 86441664369572064459407374) (lf 8855446056262632734764) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702576) (lf 17181769832) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1974505) (lf 819744752848519196))))) (node (node (node (node (node (lf 155653) (lf 10469531676) (lf 155653) (lf 155653)) (node (lf 8191210140077751713934) (lf 7084369475098456277038) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559281) (lf 17181868148) (lf 17248559281) (lf 17248559281)) (lf 1941613)) (node (node (lf 9731907717) (lf 5756068777307456864272) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292645) (lf 10403020812) (lf 97318390292645) (lf 97318390292645)) (lf 62128917192721) (lf 1103514964915290292)) (node (node (lf 44533509398543) (lf 7084324427007554584600) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318524526737) (lf 1130537658029604902) (lf 97318524526737) (lf 97318524526737)) (lf 15101272279) (lf 3473693)) (node (node (lf 30238650327059) (lf 105563585773596) (lf 30238650327059) (lf 30238650327059)) (node (lf 1581209) (lf 1153011674090078222) (lf 1581209) (lf 1581209)) (lf 140752589652184) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 810742501865848876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 8265006135112823734324) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613957) (lf 1153055656837546032) (lf 1613957) (lf 1613957)) (lf 7449960495)) (node (node (lf 86321394720907) (lf 6346391609265000529936) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709974640019669132) (lf 738675561106538518) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 102762089264516544363790356) (lf 2105589)) (node (node (lf 96766755192972) (lf 7084369463003828371480) (lf 96766755192972) (lf 96766755192972)) (node (lf 3691421747) (lf 1130533262130511942) (lf 3691421747) (lf 3691421747)) (lf 761883) (lf 3457327)) (node (node (lf 118209782210711) (lf 8855220868584682405918) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 135249997512726) (lf 1564843) (lf 1564843)) (lf 1990851) (lf 3309933))) (node (node (node (lf 13221601413) (lf 864791188510081078) (lf 13221601413) (lf 13221601413)) (node (lf 2617548809) (lf 8265105215404137693238) (lf 2617548809) (lf 2617548809)) (lf 14430036103) (lf 62129856716849)) (node (node (lf 6346382602072256233604) (lf 95667175669776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 13288824902) (lf 131403384971431) (lf 131403384971431)) (lf 48934106587159) (lf 141303419248833)) (node (node (lf 46731190509573) (lf 8855446045267516456984) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685058213) (lf 6493992579054663139336) (lf 12685058213) (lf 12685058213)) (lf 6241820701) (lf 3547567)) (node (node (lf 10268893333) (lf 8855401012569777553438) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 11140726822) (lf 12953559213) (lf 12953559213)) (lf 16443547813) (lf 3383707))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 123159530176596) (lf 11745468587) (lf 11745468587)) (lf 1044953874094915720) (lf 9445818464107210014896)) (node (node (lf 96217938927759) (lf 5829873772398985314328) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477615) (lf 1044925283906158628) (lf 4362477615) (lf 4362477615)) (lf 9076798002144061571270) (lf 3244301)) (node (node (lf 117110136316053) (lf 94568469331996) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388631) (lf 8560027917512914272268) (lf 12282388631) (lf 12282388631)) (lf 15101321375) (lf 3178833)) (node (node (lf 85837127663780156267462668) (lf 7822239236948668891180) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575607) (lf 135253218738246) (lf 12953575607) (lf 12953575607)) (lf 16577847527) (lf 864774695835664408)))) (node (node (node (node (lf 1138821) (lf 878297595452440606) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 8265006131814288850990) (lf 417827) (lf 417827)) (node (lf 614467) (lf 7969786163542802956324) (lf 614467) (lf 614467)) (lf 1639371844329701420)) (node (node (lf 1006739467) (lf 7895891089861657165840) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 1130500272888872972) (lf 97318390243469) (lf 97318390243469)) (lf 1728595) (lf 7986798647)) (node (node (lf 44533509398537) (lf 94568200896536) (lf 44533509398537) (lf 44533509398537)) (node (lf 132503030849681) (lf 138000521101360) (lf 132503030849681) (lf 132503030849681)) (lf 14564384921) (lf 3408159)) (node (node (lf 100615582834835) (lf 116558702215196) (lf 100615582834835) (lf 100615582834835)) (node (lf 499755) (lf 118757188632596) (lf 499755) (lf 499755)) (lf 106994141370981130044981282) (lf 3473761))) (node (node (node (lf 2483101701) (lf 954870334929666092) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 8855392017465150701620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14295801989) (lf 132507192090799)) (node (node (lf 10537246859) (lf 86871082516496) (lf 10537246859) (lf 10537246859)) (node (lf 61026184060967) (lf 1044920335768289302) (lf 61026184060967) (lf 61026184060967)) (lf 134704470319301) (lf 2105561)) (node (node (lf 1543675923) (lf 7822284261949826400280) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 78074452492296) (lf 12148170899) (lf 12148170899)) (lf 1810643) (lf 3424567)) (node (node (lf 7896026202252887867526) (lf 7896017198347805163550) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056371) (lf 96768029491236) (lf 2056371) (lf 2056371)) (lf 7315726437) (lf 3285391))) (node (node (node (lf 1105927) (lf 954868679756505152) (lf 1105927) (lf 1105927)) (node (lf 7046750217) (lf 7896161332227578953792) (lf 7046750217) (lf 7046750217)) (lf 15637995717) (lf 13577312605488510795824)) (node (node (lf 25840603766799) (lf 7822239221555506102288) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458745999) (lf 15570526312) (lf 131404458745999) (lf 131404458745999)) (lf 65426781003799) (lf 3195139)) (node (node (lf 83418980840614172431630340) (lf 6641539521041959993372) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 78074720927756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810645) (lf 3260741)) (node (node (lf 972861642219094152) (lf 131951999451166) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 17181229094) (lf 12684992669) (lf 12684992669)) (lf 7986815079) (lf 3539327))) (node (node (node (lf 11208351879) (lf 1080981571400237142) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 131956428636256) (lf 15772016811) (lf 15772016811)) (lf 15906414733) (lf 7986913395)) (node (node (lf 10671480971) (lf 7895909108658213191704) (lf 10671480971) (lf 10671480971)) (node (lf 62125695688721) (lf 792724804284579878) (lf 62125695688721) (lf 62125695688721)) (lf 9076798002144061472918) (lf 3408145)) (node (node (lf 117110136283269) (lf 8855220867485170778140) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577388711) (lf 91268994875406) (lf 16577388711) (lf 16577388711)) (lf 1843297) (lf 3424597)) (node (node (lf 990895282651873420) (lf 7822284272944942678060) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 16509747280) (lf 12819292319) (lf 12819292319)) (lf 15503777959) (lf 963877532842246168)))) (node (node (node (node (lf 1138823) (lf 954849988058832926) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 8855392014166615818286) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 8781532974780047196196) (lf 1728707) (lf 1728707)) (lf 16175177957)) (node (node (lf 11476787339) (lf 6346382602065745772560) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 10403086356) (lf 130304007577741) (lf 130304007577741)) (lf 14295916691) (lf 16577781975)) (node (node (lf 10035389090457605734408) (lf 7895990173451506008088) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132504104607889) (lf 1130531061630828592) (lf 132504104607889) (lf 132504104607889)) (lf 14564368537) (lf 3522847)) (node (node (lf 118208171548823) (lf 131951865233436) (lf 118208171548823) (lf 118208171548823)) (node (lf 417835) (lf 8560027921910960783380) (lf 417835) (lf 417835)) (lf 1876131) (lf 3162467))) (node (node (node (lf 4630683653) (lf 13087637548) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 117659824472116) (lf 100617059360903) (lf 100617059360903)) (lf 1468220762288046086) (lf 16040943791)) (node (node (lf 9731940485) (lf 7822194185559232315408) (lf 9731940485) (lf 9731940485)) (node (lf 91277957943850287122169894) (lf 11141341222) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 134705007206597) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 105563317338136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 91268592222216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2056415) (lf 3522875)) (node (node (lf 48929945346069) (lf 100066161770526) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150015983770) (lf 118758262374436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7852630117) (lf 3195253))) (node (node (node (lf 4764803079) (lf 12885426211) (lf 4764803079) (lf 4764803079)) (node (lf 7046832137) (lf 8265105220901695832128) (lf 7046832137) (lf 7046832137)) (lf 15637995657) (lf 141303419363561)) (node (node (lf 9961448974183116652550) (lf 8265006115321614434320) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651726) (lf 16510050422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 103367511432038939215151126) (lf 3285391)) (node (node (lf 99516339626131) (lf 7895918118056491204636) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 91268860657676) (lf 65424633159703) (lf 65424633159703)) (lf 6510338135) (lf 3227975)) (node (node (lf 1302683) (lf 8264925065921484406828) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 127555160834096) (lf 4362592287) (lf 4362592287)) (lf 7449927751) (lf 864770297789153296))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 747682759421771784) (lf 26941055082509) (lf 26941055082509)) (lf 15839494284) (lf 9224480056519836713138)) (node (node (lf 11745222791) (lf 6715326495137909162008) (lf 11745222791) (lf 11745222791)) (node (lf 35737416605713) (lf 1130512369261789222) (lf 35737416605713) (lf 35737416605713)) (lf 48934106603545) (lf 3162391)) (node (node (lf 7822230218758660702340) (lf 8264952078723155656732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405017) (lf 17181032462) (lf 12282405017) (lf 12282405017)) (lf 1585320401457348696) (lf 3539287)) (node (node (lf 10551960965571011592206) (lf 7896161321232462676012) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702576) (lf 17181638744) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16175145191) (lf 711654507528044572)))) (node (node (node (node (lf 1204363) (lf 10603749406) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 123156980039726) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221259480481796) (lf 1153018272770555942) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1080994218402152620)) (node (node (lf 24740152582149) (lf 7084252365015470014480) (lf 24740152582149) (lf 24740152582149)) (node (lf 6936768500368374268044) (lf 792718756500865044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 64327403610181) (lf 2105591)) (node (node (lf 97316510998665) (lf 7822230218754297856024) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855301943827497320592) (lf 1130538758212337712) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15101272217) (lf 3457321)) (node (node (lf 100615985488019) (lf 7822194193255813709854) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 96767089967126) (lf 1548459) (lf 1548459)) (lf 1892515) (lf 3211625))) (node (node (node (lf 11074084997) (lf 963869282075574307) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 7896071254737473241142) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1761479) (lf 62129856946281)) (node (node (lf 95118293049477) (lf 7084333429808762830864) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524477583) (lf 16845766704) (lf 97318524477583) (lf 97318524477583)) (lf 9002984002601856041108) (lf 1720439936224313406)) (node (node (lf 29139004497941) (lf 116558433779736) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464594523139899412) (lf 127552476479496) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1126021967398977690) (lf 3440961)) (node (node (lf 1261056275853262868) (lf 105563719991326) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4094074925) (lf 134151425392676) (lf 4094074925) (lf 4094074925)) (lf 15906709733) (lf 3187075))) (node (node (node (lf 2617434119) (lf 963886881576763476) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 123158187999296) (lf 1400875) (lf 1400875)) (lf 15638143113) (lf 132507057856689)) (node (node (lf 9731956875) (lf 116557896908816) (lf 9731956875) (lf 9731956875)) (node (lf 3288719405) (lf 747687708499165220) (lf 3288719405) (lf 3288719405)) (lf 119311441649815) (lf 3514795)) (node (node (lf 99516339658901) (lf 6641602571436743295004) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512780695877238806) (lf 127552744914956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6376054815) (lf 3195211)) (node (node (lf 10478020865789331144716) (lf 7896017206044386557996) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516151) (lf 118760409858116) (lf 516151) (lf 516151)) (lf 6912794663) (lf 9664225296))) (node (node (node (lf 1677860873) (lf 15033983072) (lf 1677860873) (lf 1677860873)) (node (lf 90673421238059478307651620) (lf 85221278613512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14899789966) (lf 16443662517)) (node (node (lf 9346855575561) (lf 86871619387416) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583834161) (lf 1044926383417786406) (lf 7583834161) (lf 7583834161)) (lf 1549291054346960920) (lf 3522841)) (node (node (lf 17044108140563) (lf 100066027552796) (lf 17044108140563) (lf 17044108140563)) (node (lf 1499289) (lf 7969732108252646506510) (lf 1499289) (lf 1499289)) (lf 123709958095064) (lf 3391835)) (node (node (lf 855771350710796430) (lf 123156845821996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926223028272) (lf 135255768875116) (lf 175926223028272) (lf 175926223028272)) (lf 7449976939) (lf 819740898585133084))))) (node (node (node (node (node (lf 155659) (lf 13087506460) (lf 155659) (lf 155659)) (node (lf 303139) (lf 100067235512366) (lf 303139) (lf 303139)) (node (lf 1153027620231151792) (lf 17181884534) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1639371844329750628)) (node (node (lf 10268778629) (lf 6346364587667236257808) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292621) (lf 16845471756) (lf 97318390292621) (lf 97318390292621)) (lf 184725470445649) (lf 2023543)) (node (node (lf 26939175837705) (lf 7822194189957278826520) (lf 26939175837705) (lf 26939175837705)) (node (lf 132503030849709) (lf 1130538757541249062) (lf 132503030849709) (lf 132503030849709)) (lf 15101272279) (lf 3490077)) (node (node (lf 47832447049751) (lf 7896161312436369653788) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565331554456) (lf 82473304375316) (lf 105565331554456) (lf 105565331554456)) (lf 843877) (lf 3375457))) (node (node (node (lf 1089541) (lf 819749701120606252) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049378) (lf 105565196386356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14295801989) (lf 1153056756349190192) (lf 14295801989) (lf 14295801989)) (lf 7449927727)) (node (node (lf 95117487743115) (lf 6641539514444890226704) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 747682760361295894) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 119311307530437) (lf 2007273)) (node (node (lf 96766755192968) (lf 7896026202248525037592) (lf 96766755192968) (lf 96766755192968)) (node (lf 3557187603) (lf 1130533264412213352) (lf 3557187603) (lf 3557187603)) (lf 778267) (lf 3391797)) (node (node (lf 6715326495144419672198) (lf 95668115193886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056383) (lf 17181098006) (lf 2056383) (lf 2056383)) (lf 1990819) (lf 3342701))) (node (node (node (lf 11074183301) (lf 954863182198366262) (lf 11074183301) (lf 11074183301)) (node (lf 7046750245) (lf 117659958689846) (lf 7046750245) (lf 7046750245)) (lf 15503909063) (lf 62129722695761)) (node (node (lf 1171471) (lf 7822230214356251344912) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 2056272) (lf 105015105872015) (lf 105015105872015)) (lf 65426915254343) (lf 141303352131776)) (node (node (lf 46732801187861) (lf 123155503644696) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148056213) (lf 6494001586253917896712) (lf 12148056213) (lf 12148056213)) (lf 15101305045) (lf 3178821)) (node (node (lf 10268893321) (lf 117658348077086) (lf 10268893321) (lf 10268893321)) (node (lf 12953559197) (lf 127554489745446) (lf 12953559197) (lf 12953559197)) (lf 15369543845) (lf 3408255))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 131955623329876) (lf 11611234443) (lf 11611234443)) (lf 127557845958792) (lf 1085498367919587504)) (node (node (lf 10671497359) (lf 6420169582758764707864) (lf 10671497359) (lf 10671497359)) (node (lf 3288719377) (lf 1071946881670430756) (lf 3288719377) (lf 3288719377)) (lf 8191327264458147414166) (lf 3162383)) (node (node (lf 99516339626117) (lf 7084333436405832597532) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577388723) (lf 1153011673955860492) (lf 16577388723) (lf 16577388723)) (lf 1827031) (lf 3211601)) (node (node (lf 846763051944411276) (lf 7896026213243641315372) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 17181491270) (lf 12953575599) (lf 12953575599)) (lf 16040911047) (lf 878307490654584856)))) (node (node (node (node (lf 1204357) (lf 819744752982736926) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 8855301942174068244526) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 8560081973902582349860) (lf 680003) (lf 680003)) (lf 16175177963)) (node (node (lf 2885804043) (lf 8855121781696298680336) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577765) (lf 85221547048972) (lf 130304007577765) (lf 130304007577765)) (lf 5839167571) (lf 7986667575)) (node (node (lf 10035244958226898321416) (lf 6715398552731947221016) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106114751766673) (lf 972874286937866288) (lf 106114751766673) (lf 106114751766673)) (lf 15101272277) (lf 3440927)) (node (node (lf 118207768879251) (lf 117658213859356) (lf 118207768879251) (lf 118207768879251)) (node (lf 499739) (lf 135249863294996) (lf 499739) (lf 499739)) (lf 1892581) (lf 3490145))) (node (node (node (lf 1409392645) (lf 963877534184423468) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (lf 15369543813) (lf 16175194343)) (node (node (lf 11610988683) (lf 6420241635954756255760) (lf 11610988683) (lf 11610988683)) (node (lf 61026184060943) (lf 11006148635) (lf 61026184060943) (lf 61026184060943)) (lf 134705007239381) (lf 1908953)) (node (node (lf 10134659219) (lf 7896071238244798824472) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 81372987424776) (lf 16308936883) (lf 16308936883)) (lf 2056413) (lf 3359035)) (node (node (lf 7896026205551489900678) (lf 8855247890182446678046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1400987) (lf 107763145932836) (lf 1400987) (lf 1400987)) (lf 7852597349) (lf 3309935))) (node (node (node (lf 1006706695) (lf 963875879145463872) (lf 1006706695) (lf 1006706695)) (node (lf 3288637449) (lf 8265096213702441074752) (lf 3288637449) (lf 3288637449)) (lf 13356277897) (lf 132507192107241)) (node (node (lf 25840603750411) (lf 7896026197850478526480) (lf 25840603750411) (lf 25840603750411)) (node (lf 7010555477762724118670) (lf 16846225512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 65426780905495) (lf 3219847)) (node (node (lf 86321931657363) (lf 6715326497336932417564) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 6051171644292049518604) (lf 1499191) (lf 1499191)) (lf 14832803997) (lf 3293509)) (node (node (lf 237595) (lf 7084333445201925619756) (lf 237595) (lf 237595)) (node (lf 864795044384964764) (lf 107763951239216) (lf 864795044384964764) (lf 864795044384964764)) (lf 7047274567) (lf 878285499884830736))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 10402988040) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15839494340) (lf 16443662547)) (node (node (lf 11745222795) (lf 8264843990133075312664) (lf 11745222795) (lf 11745222795)) (node (lf 4362477613) (lf 1130500274633703462) (lf 4362477613) (lf 4362477613)) (lf 9076798001593970114710) (lf 3457297)) (node (node (lf 6641530511650192507012) (lf 95667980976156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16577388695) (lf 9530114062) (lf 16577388695) (lf 16577388695)) (lf 53332690018385) (lf 3408215)) (node (node (lf 8117414155484147122316) (lf 8265006130714777223212) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 2097232) (lf 12819226783) (lf 12819226783)) (lf 1908841) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 1008893184392585246) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 116559910174766) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8560181053094384680996) (lf 1613893) (lf 1613893)) (lf 132507057823917)) (node (node (lf 765696608578928779) (lf 6420169578360718196752) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 103915460010125) (lf 738675560972320788) (lf 103915460010125) (lf 103915460010125)) (lf 16309215443) (lf 16577650871)) (node (node (lf 79724190736521) (lf 8264925054926368129048) (lf 79724190736521) (lf 79724190736521)) (node (lf 864788446912544912) (lf 1130533260654116912) (lf 864788446912544912) (lf 864788446912544912)) (lf 14564368537) (lf 3211559)) (node (node (lf 100615582834823) (lf 6420241643651337650206) (lf 100615582834823) (lf 100615582834823)) (node (lf 11584834534455200006170) (lf 1153018271562596372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1925351) (lf 3195235))) (node (node (node (lf 4630814725) (lf 864786790463569966) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 123157382692916) (lf 127005875364007) (lf 127005875364007)) (lf 1468229558381068294) (lf 16040911023)) (node (node (lf 95118293082253) (lf 8264916043329066860560) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122169870) (lf 16845684774) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 9003002018649834406084) (lf 210014640652350)) (node (node (lf 1220629) (lf 7896161310237346398232) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 96766150443016) (lf 1482805) (lf 1482805)) (lf 1826971) (lf 3350935)) (node (node (lf 48929945346057) (lf 7822284265248361283614) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575925) (lf 127554355527716) (lf 4362575925) (lf 4362575925)) (lf 7315693637) (lf 3252619))) (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (node (lf 1333091880531165192) (lf 8855401031261475225664) (lf 1333091880531165192) (lf 1333091880531165192)) (lf 15638143173) (lf 132507192074417)) (node (node (lf 9961448981879765196806) (lf 8855301925681393827856) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8781505959783715618958) (lf 16846340214) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 103367511432038389123694614) (lf 3293443)) (node (node (lf 117108525670547) (lf 8855148809891132719132) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437260579116744491030) (lf 107761535320076) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 794719) (lf 3260743)) (node (node (lf 1269907) (lf 8855220876281263800364) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 135251742343216) (lf 532543) (lf 532543)) (lf 7449927719) (lf 954870333050617872))) (node (node (node (lf 7305658333200028598407) (lf 15033172003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 1130494775062216712) (lf 59926672416781) (lf 59926672416781)) (lf 129757137633420) (lf 2007157)) (node (node (lf 11745353871) (lf 7084261376612771282968) (lf 11745353871) (lf 11745353871)) (node (lf 62126769446957) (lf 91269867634726) (lf 62126769446957) (lf 62126769446957)) (lf 53332287348761) (lf 3277079)) (node (node (lf 7822230220957683957892) (lf 8855247889082935050268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499317) (lf 6125057700878335901710) (lf 1499317) (lf 1499317)) (lf 1585320401457348688) (lf 3277145)) (node (node (lf 10551960982613777399830) (lf 116559775957036) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702576) (lf 130857453863016) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1908967) (lf 783715955829489692)))) (node (node (node (node (lf 1335435) (lf 13087522846) (lf 1335435) (lf 1335435)) (node (lf 55528357404677) (lf 131953073193006) (lf 55528357404677) (lf 55528357404677)) (node (lf 11953940565910645915652) (lf 972874282441506864) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1957999)) (node (node (lf 24740957921293) (lf 7822122127965194256400) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 1130500273425743892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 48933972254741) (lf 2023657)) (node (node (lf 792713258540826760) (lf 8264952076524132401176) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1080969475564880016) (lf 140754334122032) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 1777817) (lf 3391789)) (node (node (lf 118208171532435) (lf 8855211861385427648542) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 108861718052886) (lf 1548443) (lf 1548443)) (lf 1990891) (lf 3228009))) (node (node (node (lf 13221568645) (lf 12080930868) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 105565330604086) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1892551) (lf 62129856946257)) (node (node (lf 10537246853) (lf 7822203192758487072784) (lf 10537246853) (lf 10537246853)) (node (lf 131403519221927) (lf 13153894427) (lf 131403519221927) (lf 131403519221927)) (lf 9003002018649834291348) (lf 17248952545)) (node (node (lf 46731190542357) (lf 8265105198911463276568) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950764785700) (lf 129751499767816) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 1810525) (lf 3473729)) (node (node (lf 1261056275853262856) (lf 8855392005370522796062) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4094074909) (lf 135250937036836) (lf 4094074909) (lf 4094074909)) (lf 15638241445) (lf 3219847))) (node (node (node (lf 4764917767) (lf 1080980466318344227) (lf 4764917767) (lf 4764917767)) (node (lf 3154485291) (lf 131954281152576) (lf 3154485291) (lf 3154485291)) (lf 127557845958852) (lf 141303419347121)) (node (node (lf 87420906365063) (lf 117657408552976) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622125) (lf 792723704772952100) (lf 35737416622125) (lf 35737416622125)) (lf 135804116164807) (lf 3547567)) (node (node (lf 117108525703317) (lf 7084324429206577840156) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503480342) (lf 135249326424076) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 778271) (lf 3244363)) (node (node (lf 10478164980977407000588) (lf 8264952087519248678956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 135253084520516) (lf 4228243487) (lf 4228243487)) (lf 16040927463) (lf 13087408144))) (node (node (node (lf 9739988966106397196292) (lf 16107462768) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90673421184014633310388236) (lf 1044920334828765192) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 15973531790) (lf 16443547861)) (node (node (lf 26939175854093) (lf 6420241640352802766872) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703057) (lf 1130531060959739942) (lf 7583703057) (lf 7583703057)) (lf 14564384981) (lf 3375389)) (node (node (lf 30238650343447) (lf 7822284264148849655836) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953493657) (lf 8560027918612425900046) (lf 12953493657) (lf 12953493657)) (lf 1153045214564942040) (lf 3440987)) (node (node (lf 999886538786652302) (lf 131952938975276) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 175926223011888) (lf 135255903092846) (lf 175926223011888) (lf 175926223011888)) (lf 7449960523) (lf 954870333855924252))))))
set_option maxRecDepth 524288 in
private def p23860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11aa1cbc731072d002636980088da31b4400446c98d92002236bc6d700111b6636c80089a1b074c6864d0f80b6343a698c54b198108b6107822c996708446594cbb80c232ea25ac07109691b760e986dc826b075c09a46758d6619d2137c21304dd08ee108823a83cf074c0f341e983a607a20f7c1d303dd08ae107822a844f083c1134229841e08a2301c6b50c050cd610a8334844b083c11241ff83aa07fa102c1d5040907f60ea81fc9a0f01c46834d1380da344a636c07518d934be02d806116ed08e610881ab01ca08e2696c18b00490a9e08e808a85430a841ce82a69a5718cc3334d298236022a67cc03519f1313607481248e6700fc22f47078a5611f2164c3eb18990b1638383970f221cca11fc067042232cc2f482c5059208fa693c0671a151c6e39b871a847f08fc692c36307690db6108836d0bd608ea691c56b08f508f6108823f047a0d8c15c4c498aa23122685c2111a151dae3c487c10ed533e620485b119f1348662a83f48873102c21c441f8812107a68fc5cf086d347607780248873132421c4d0b8bd6342a270c12d036a062226fc4e109bd12ae255853c9a37153425d4007800e0352645c55719151b9e3de86e68f571edc3d5460984ee16dc304472f8f8a1cbc1cb4d19825a06d424f80350299318e631807e8b0f161c21b4c638dc61cdc3ad8435881610d23bcc21118c512fe01d808a897b12f429684be8df304b424f818909f61be439b87789a2f035437487549a1b153c0f447498e921efc0308d0c9a2b00d424f812d083e06243a386f58f7a1bd2304c5fd0c11344e15e8c7e9a23166c2ce802489bf137c29e4d0f8baa10da3cbc7bf0f2e1632686c7531975340e681807e9a170db411f4d098e021c32683c5e309693416108823e9a071b8c39b875b1975340620585d9098e10e267fc2bf18fd0a463368690850f0a4414383b48b7331943a9459f8b3e18e2276c4090b72127420f44eb89d614cc2764cfd8a0633ee24884e899f3127c20f4cf78bb2133c21c46e98f6e1ba267ac00f0016069a37bc7ad0ded33ce0e8855707c61ae461b81f699e3159c21e84e498c701d46314cef832a15a42744ced82be153c25d4ceb8ac61602674ca27035f0edc1dc89e2835706bc00b81aa99cf083c021822499cb0f542ac8c9899c704bc0b74cd18a323342670c51919bf1afc2c14cdd8a8e143c2be4c49803a02b462447218f661c8266dc25f056d08b62e3822c99b3024c0624cd781da009266ac12f0351334e2c785910c7133463618582999f04bc0ba4ccd812603e2665c5670a79314e0ea8c530a7933160ab8cc4991b0f9c64645858a5611ea2c1c5850a56160a39ac7cd072e1d1439a4cc98ad213921adc35b198f1f24396c7bb0e5933162a783fc84070fbc10141ed83a607b2661c3e70c7133062b2857c8f6b1d4c3df87b4997f084c1338024997b00642d54cbb8bba10de205843699730b0431c4cb78816018421c4cb5842217a42d54cb38bd2019c11e4cb180c602523a8c7510f7a1b82657c265059d1db63dd876c995b0f4c1fb4cab87760fe220ec409083910ce205843299531ef43a84ca7994e32a45e38243176d32a6128824b1755329e5d68bd5048e2f0a652c53108e1328e0318ca180d211f264fc07508f919be359866e993b10242d8841c9937158c2be466f8cde14f204ac265012a03e2622c3ed188932666488574992f15342108470992b07441ed817f03ed324e2bb8c9187f6323e3c787910e8108060ea8200991b099418182d482f31b6c387417382e6003c0bc46cf841e00f42e2834904551b3600486cf0d99322e2bb8c898d76321e61a8786990b1e2c37dc7bb0df5320e108823c896b084425a4c81842217b411e44b586d608fa256c4ad096a14f263fc2110bc608f263ec33307691dde2a684748dab1b543bb84fa98f7084411c4c798822083c02580248e9f153429e42bb8f0a1d3a04bc1d9012d0ae615d82b9076931ce3d687768dbf1c542bb86df0f251c2e639870a98ef187c16a42418422090236ec54b0db931d607b82d498e71f143c34c7182d2055c012416382a6058c01241eb8a9e07aa637c54d0971080e2b581d501ee080a630c1d318c131b610885ed048131ae1e3840698d318642394c678e961b963db86e48de71eb437947a38f6e1e8a632c7bf0e91318e2f6823e8ee71c043c4471f8f821c7a3b8c7910ee51b6e36d877098c315441e381ec98bf0f1462b46ed8aa21bb262ec7490f7e1e723d8c6010c3919363d8864c8f87099416847b18f861f143d843a986e20ea416c4c5b817e07b262cc213042a0ed262bc2650545311e1e88c4698ab1cec380c7c10e01314e09982008e4f1f043934c51882a14f2627c48f09a93136195826507920ed2625c3cb02ba0ff2624c1ed03d20f2c0ba4c47864a0d6a622c1d5032608023cacc3107111d0e36f87428d971b2c3ca858c8e4b1ecc39247238f8a1c8a621c12f004931060ea8202987f124425d4c3d83a20c041ea83fb03f230ee39c8c398f8a1c2a61bc7cb0e271e443894c358f8a1f0a619c3fb18631f0c3e287388ddb074c06186dd879a07b21ffc6dd0e0d04460e7809f03c6044438087c10dd907ae0e9815f03d50ff60e981ea87130ffc1c483fc985f073c2a183bb03c115ee0e8855907aa07da2bcc57b0a4215e2616c3d107f930ae30183af0a79) (q (ReplayFast.packedGroup 6 0x10e625884aa882f017c21c400380062daa155c03305550d2e2ba875f0f110aae24487670eca3194654858684db016c68782af1a2d016613685aa800b14cc2404003800a016c5d9805900ce000c6938bb5177e117422c81cb0bb22edc5d784370b621d4c6548c650f3634fc2f88b530c960a9c5d642778a6e11f2095c5b91a1d035e03387b680070014218805900ce13c406b841708be178c6418d0505520d3c0958d2700062efa095c005086201645d980670f6e34f2001c05b0bb2340426387530eaa1d5c63286e90efa035434880030b16107206bc0d7175e116c5db40d7800a016c2e7843719521e6c2e780d70be216bc5de86a51781035e02c80671766192c06b843108fd035e3d98bac800b001413b8bb0800b0d2c5d88bb3000a192c0828059089e10ec06b848b0ed21e7c5d785b10be217346938bbe81af113c2f680670ef2320c1f5834f0826192c08282db042215b45d78bc101ae18cc1bd86c681af16c415480d717760b5401c85cb04d617c4012879d0f3604ac63286e70dea33e45c487991732015c06a8003083e13e4155443b80b20df43bc4005800a016403382770f6e302a13bc4531769001602c8067176609dc69e87c517621ecc1538455089e1de45dd81b1176e2ebc1a785cb0c8616c42f8879d0f3e31943b48cf91712070c5cc8057090e16c43ce879b18ca1bd464e8419000a0aae279818884ef09dc5d640d79762113c5dd8baf16a6190c06b8d3e84ef016403387b304ee0aac23f434b97620aae22a8bb6852331742f842779766016403387b304ee2ec42278bbb175e172c2d885f10f3e1da424442779766190c5dd40d387d2101a02cc05916d5024634084b680b32eac5d980591a7a024413b845d08b62eb45d78bb500b632ec15587550dd20354001875318ca13b4069427784ee092c5db427780b22eb2051c5b7011a00cc13b80a318ce1072048c09100b2329a104c5511a75035e68a848880b301643558bc081a72ef43518bc0812311545d8405997660244148805916ee2dfc5be8b7b182e34bc22c8b790a3e034c08e8d45169d034e2d887491a7e2d3c069879b195210ec153806516d2133c3508b8281a7106c2f88b810c760a543a58b84819f16c42f84059852202445d986e508be2eac60b8bb1197632a43cd805901f61f145db8baf083616c45dc85f1052a18ec1a5832080b3305c2058cbb0ea61d6c3aa86e9019e2edc65d8ca90f361d54374875318ca016460b841b0412047426280d701a60aa41588003193a304c60a82950ca60c6a262c11d197632a43cd81cb0eb61c6c02c86c9175e2e642d8818102fe17c446782330c760dec26246c9911a1a845cc84cf177d082665d875318ca2ebc69f874c819f072c38d80590412019415387c50d92033c069808d0e9b1ab45b340cf98ca016410481f1035206ac66a812b069e08cc06786cd0e9a2d8c01a8b508e9b34fc0178b928e97101419046e588b22ed2148cb6b1756024460b82908d9301941538b65011a034c0f881a919aa04ac5ca802f0db11316154831e85232ecc26286c909e22ec462d8b9919762f043ab877d0d3a1a945df829117791b2603282a70f8a2ec42058cbb0ea61d54374805904122d4c04680d303e206a466a812b0f822e222b7c39d03d913160e381c9098913f62d785f0898b01642788bb11712316c5cc8cbb0eae1bdc2708355177e1a745e0441b8b5a191c2f8409197562dac2298bb500d22ecc2628091054e1f145db805916a6023469f80330e8e1d2c37386e50ed203540518489055209c431d8319069710145e0414b869612da048c1c703922edc02c8209036210245d9841b01322e645578b89006a33e424f812d0e8e1d3436486f318e602440a5441b97322d4c20d8b88898b113c5d7441b806a023420d414b9a32052c27e84fb077e150c0f1856f098a1d8c37f441b881204b424f86c90e8e106a6a3c56d0d8d35163a48d3e9a8732a465d4d4182b204d269fc03319390a461aa82909a5334a406a4d3d820a2eb260bc5d10bba305a69dc3c707f934e61f481fc9a6f0fb40fe4d35865a04d2699c55103d134a637486d099670afc6594d158ed21d2a67bc79b0be1316e5d88bb509922e62571cae115c614f21d4c3eb075130ae2b581fe8b0f161c20e47c596d604045a947c1805e1b323ccc12f0f311efe299847c8f7b029401247bb8aca31023dcc56309011ede23f87b3857e1eb62f48c828f3306a40d6879187da15ac620478f8ac611f23c2c1b51a291be60da86f8847301c411c4111878204423c1c6b518550a9e01c82a68f03018c69446098c8218223bfc40b19ed07860e781e083e707440f941f983a207e23a2c55118b5078e0e781e283cb073c0f241dd839e07720efc1cf03bd106620484188837102420d41fb83a207ea0fbc1d103ed07d60e881f484670824119443b881610ea38ac7450e291c263a287088dfb1d1437e47618f221d8239bc7910f1d1b6639b86d88dc71cdc37146d38f0a1b4a36bc7850dad1d663c287588e3b1ecc38e46ef8f661bba394c7bb0e511d7e3e0875e872f1f041cb47638f8a1d8a395c7c50e551df63d687b88ebb1edc3ae47698f6e1da2398c7bf0e611b263de86c88b1b1e642c645298f0614a23bdc77f0a511d8e3bd85288ec31e04294475f8efa14a2235c76308d51d763af846a8e631d7423546d38ec2) (ReplayFast.packedGroup 6 0x2ad2371c275073e1b8a417cc3b07f11b8e014806f15bd182603a8c808b7b1cec1fa43ab8e421cfa13ac275073f0eac3278653005214dc2de8a6f193e0e7a2dec53719410ebe55d8acd04962ad21d5c6530c9e00a4036806311650e7e1cf8aed04aa2bf21cfc249049a2c4a13ac5370901043600c801b0bbe0eaa02acda1004900a601480550a620844083847080ab00a455d8aa100aa2b7c22a8d9480ab043402a84791589043655d83af073e2a8414e8d9f0a6e04342ca85a309022b846ca410d80523294083c1d703b2104401f802480ab10c45508abb15be36546cf8601073e0ebc550829d0b7a2b82028c03d1b3900a60148a7d11ae2aec29b847b08fa092421d8af68053075c29881d9005201444618a7280a3235c29b847b073e0ebc10b829d1576367c54788d7021a16f4573402995762a3c46b810d03ae0764014824f04ea2a22014cabb049e01440148abb020e2a3c46b810d075e075c1cf85370a6214ec0ec8da7053a2b8c02a8d97155608446838d0b0eb62a942778ae90dc6133c03f882f152e00943048ca49b4f2aec54788d7021a07640eb827598f21abc230405195762a3c46b810d04ea01443708ca915422aae29b85310a762b8c02a8aab1a0e342c552877f15d12b9e3008ae18c9e1872555ccbb15b92a860eb853103b2230a028cabb151e235c0868aa100aa014c0288af31a0e2aaa550cabb04ea00a40838a8f11ae043403f824915ce2bcc5708d0716c62aac0d98aa095cf2aec179824904ea041c54788d7021a367c0eb81d909121d9465484370b921754652841118f22b746d38ae6821b29fc0eb81d9049e043457248d7951e235c5664da784220eaa46bc531089a11c21d5c5bd075614ec30085ab0d4e1a7c33a48c398f211c2459ca8f157629fc1248afc8b73127c2dc48af915e22e445982e311ad22e616f82eb117122be45788c305ee22f2584c7d909e61f5a547cabb04aa29ba086cc7908c5041e0868107151d2b7e29b847a84db023407f826c953b091c56f47e989e2075c298853b03b22c246d28a9d0972127c0da87eb0fd200926d2c1d703a614c429d81710297052c0b74da384420a72688c1d703b2344254bc1d703aa06c40d98aa506d6069a3d2c5591acd18260248a96857718243d282bb08393686209847c9b3b075c0ec8d9c9b3f14c423a4d9d8452083c2c980249b370f541fc4d999b2a116c6cbcd970486093c53a4d9795ba09245394d959b2a09441258adc9b2b2b941218afc9b2706040fa45b9898e16e46804b658bda01d45b24d918c1e18542d54d8f8ad21a5c0d284e89b1b1cb439e4d8b8d6a14f26c4c54f012614f41d081ec8e9b150c5da416d82da1d326c3c19f034600926c2c557039e150c3af4d83892213fc25c4d8184d60b526bfc41108dd35f6178807d022935ee1f68569034a08026bcc5431ab135de1f6819303f935d62b4819503fd35ce2b48195040135c61f681a103f935be2a18d590ee615d26b6c5431ab21dcc2bb4d6b8e1615e2221c5f50886117a6b4c0bf03dd359e0fc82838e1615d213fc283071a09fa6b2cc3518720f8c6a481f90c3e031c2414d638ace120a6b0c4910ace10f427f8cf399e2139c343817b19e535661e0809f03c5141e2b085070af907ee1f181fa85af0ee416f8d5885a70b5c1d282d29abf159c0c7850d09d135760af8d0c9a8b0f2c6a24d5b81d218cc18682d49ab3097c1404d5782be12e26aac54b18951f263e486b89aa702e40f445eb8bd608ea6a8c4990269353e224847c9a9b01b463d47798ef211fa6a5c6231a930f8c2af86ba9a8b05740f34d438b8208a22cfc5990b3d07ee61b81fa98ef031c63b4d3d80e231ea697c5c1044d349e05c8c6099bf0f9c1858406867f152c66f4273872a09cc19f46118c2e18442d54ceb87ae1ae266fc6bf19d5151e28e8cde8a23151c2888c9a89ab2e1426a4d158166345268cc0e90f71345e31186ba9a2b029c0124d0f81ba025a663ccc70d7133560b284ba8dbb152c36e83fd008202ac0a7802498cf1cb43874c5b8bd208ea621c4950269306e1228c1a975f0f141818bae982f1244273435984620d62326c6230c99305630c80bb0545193632686ba982715946224b9387de2e4a605c3e30d7230dc0fc4bb5827a07825d8c16b07f91d863b087ca975f0f9c20344a9895214f25cac68f0d712e4e07287ba9713039416a4b858ee21f2a5c1c0b703d92e06023822496ff152c0f64b7d8dde1c425bdc5bf16f300f41144b7780d6310a5b5c131004909060368240887701b421d4b698e720fea5b1c04716c52d9e2b48c4096cb171c02586e889b71dbc2684349869208aa26cc4db09b214f23a5c04b0e952d8e2df8b51868e08aa5a7c5bb08392abe6a186e0919f0a2c11e858f045608a41a1828505720ed41b48c7a85170a2c1a282248ef7175402a802902121dec21b488d809e343c3bdc75100fd0a5e1a282968edb1db43bd47c58a5613a23e0c3c918ad1ede0c781348f5b16fc11447998922332a3b4c49f083d1d3634084bc8387070c0454297852e08923a5c5e30b7e1ba66828c8304560b2411446e58b8e08aa36ac5c704511b2614682288d4706d42e6c417099216e636a87568b0f01940e3808a89db019c04544c58ad60802258c15d09570f2c2a883fc8917186433344878b0a11c2120c2cb0bd2090221dc2cb0f59))) (q (ReplayFast.packedGroup 6 0x1f43e08af7166e03041f78587139605fc5ce41f386ee0f5c1c183c9128e21e443e8993143a29241dd83f50e721cfc61c872b0dde1c740f986191b3201f412b821706ba29a42b48d9d074a0a9404c80af0182043c6c38da686bb060c347835c9b4f031c0ff4d9d8e561c8c6208201018e05ec1598395872a0d5a0f9c947143a272c0f98a489b3336745244c758c6631d2306ccd71881182e30f8d988b1318342c4860a9b4b17ec2334da18316335a150c61905410b5e1d582d69b3f10f42304d9d846228726ccc0c70901365e031806b03992bb657687cc9b2b06646c9c44509d5362661b81f69abf15ac3198d5e9b0714b423b4d698e020bd42de4d5f81ee120263bcd4918ee1b8a6abc195040934fe55e8d3e9a872b6456d82c89a7f2aec1644d378d6a09a41da4bb18abe2ec21a8c351056934b60c88d2c9a3b030c0f34d178316310a66bc0f319ad34460c3855d07ea30ec0fb4ca18e561c8c1188ca099db140c2488cec9a170f7c0fc40f581ea3472459c0f1116533560b38d68997b03341ef8ae699471c843824ca186b20e541594c9f8842360a646c44101f130560aa81670049064e0c98204961f15345874a45987607e24d9cd87040118c62848630927f24fc0c388f8916703ac0124675925229140c089b2865f0cbc33a42d185a2305416a45318a6222cc23a4beb97d62ecc1238bc499030114234405998b201641da4c5d87aa0f444d94c4985d20bd44ea47ad80861eb260ac06d1a09302e62a838896db08c45b64bb58822104c22f4bb1819a07e257bc3c915ed088e11182a0972b20bc64a4b8398760fd25becb3717862d3e0338c7a96270c745ec4b0f884211ba57ec32117b12be6210851509792bde14f8af386860ed2578c16b03dd2b763408adc952b153c54a460384d2180a56ec51315b92bb63a183f895d314546ab4ae78aba07e2572c3cd01860a8a571c31f17b107ce066817f03e51b2602186c895430f2c5504ae1830e15740fb4adf879205ac06181ee95bb108425e462b8c5618bc2d54acd87960ff2565c56709012b161e483070446099414f4631887a13aa316c62d0c6216aa560c1d31b1109ce1de8272956b00346244ab187c2345a49bc54f126d127e2aa849e91730ba445c4aad8932357a555c55d1b25028e07f80a29553157c6054aa7877e2ed2552c313182900c60188b4e8ed300d43b4475d881a1d72398c40d0e6111ae206846a8da710343694a8f8abe2a3a544c3dd15110ebe28b83ae806f00dc5a74aa3879a2e0a550c54f17612a762df822a852f010c14b477f80be1dfa3ddc3e90f75190632085d5055e17f4314474583a61d12102c56b040929f62098a7c8dab012c36a422d809608b254bc3e3187230d454b4a9987d235ca54bc55f151e07dc343817b09d12a561fe81ed012631c2547c3e30d712a262ad8b9494ff0ee417a83f494eb15146ac420587de03dc1024a738aae15d249bc16b0d0212ea36ec3cd0db9230e05c8d5c913315542a185748a4f069469b4351986a1aec35b852706a21cba089c1f916fa044a445c55d030207da442c4f70af1044617c8110904315642bb8c8b0f0e187c61c8c8d018e07e237cc56b0b73039c62045378aea12d664386b8893f13cc62743af8a5614cc1c8c68119a90d7e2a881ec86bb0d7c1c8835c8533170414c8228873f15343cc410d83ae0764086436f884211a214dc01b197906a60d4888b027e22620d4c14702822212086c20f00860092083c377070606aa028c04300a1015602585c4800f001c0c440038006041c3578054820f14c42e28043009611c202ac53700aa0e7c4618537193e0156083805514fd041e0838afd048a2b92083c24d04a62b7202aca75048e29ca028c5c1053608a2001c00300a201541088107038e072c0e481d703b2021c68880251a0a104c1a78aa3158a2a5402f8ac11596132437c4055821a115402a410d80aa000c34f81c7039607240d8845b15462ad45628acb152a2b0456a805d0b710146031806700d2014402ac3af093e1fa455840518a6e0432001c53700062084028806300ce01a40328aa71552092c54440519042000c0eb81d5005200e46888051096a2a8c0d481a706de015225ac937096a2a9455482511559014614d805095132ab4086c10d090520863f4800303ae075455180650352069c1b7836b1562015424f47e9807a171202ac5370a76115422e84e48007000c01c803f1949000e0bd8531104201543c087e9054e11c429b853b08b61164083844f09ce084424f80028fd301a402a878104ed127e55a8247159901565478a89104205ec29b853b011600a408b8055126e115422e84e71b4a127c00182430fd22c3a02ac1d70a6e0764108805495132084547810704222a22547c537194524de6ca89369513116c6cc893796262a7457648218a6e17042e282290536328c01445c5851e350a24fc53b0a6212e429b817b09ce2be45798af11532132424f81b5126d0d262e283488fef1fdc04f882094fb075c0ec821100ea0092461c7b3090122ce0e9853103b20314022846e873f0af403687b3073d1b8e2af81f8873f14dc46142758a6e0e7c13a86e311660af4461c60908f522ce37182750cba22cc08d88c291af17c462e8d3e916709d4371865d03b207544598acd156a29bc03180f9060e01441238ab0918729bc459cacd049a) (q (ReplayFast.packedGroup 6 0x2d244fd81f315b62f6418f8265070e372c1f584ed004e0ed414382930eee05cc60d8b90804f07cc1c3834f055203ec1b2836306ce2e9c5e68c0700ba176c11987170e3231943ac877f004e2d0a3bfcdcf11f20edc61e40278efe2f9c034844f08aa022c5f08bfb004e3272276c0fb16922f6418f81f3070e0fac52d89451bc626444e48389027a2d0c39c8b911c0e00ec2764dcb96fa316e07d8b4917b2080c18f4b7d870a27ec5d78a6d06f62df47008b4296fb2df46e586230462300462d8bcc9c032d3c6cc8bcc99f70fa426246bd87ba1af25d8c3e11761306e4c48e0111dd262609e898895fb15a467d49fb983627ec07d83f315f937b66978ce7045a37b260dce1d183629744fe81f3043238c4719c09918c1306e4fe821903e6306c718cb6119ce2f02717c3dd0abe05fc0ddc1bb03ed38b62b38a969c5702fc0f449df876e0ee44ef4e298406272a0d2c1a50409389e22480769c4b1a4c24b84e49c471a4c34a861090d7335c43580249c43097c1de839681a70f1c0694ae58c322b921a0c137068138363d886011c19387e6058aa69c3b07cc51b4e1b803e006407c47a78e361e9a70cc079039919ce3398499066937ae1f18dea8ccb18cc3324e1793962b845344e158a5612026edc3d71bb5384e61c8c3518ed0dbe289836e8d7b156c35e4e118e0237e24c4c1411311383e6078aa69c1b163c31c4e0b83060d6a704c3e9078a101a6fecdfd0e71311e3478c469c0f30e461a86e31a92031c7034c3d87ae157c61e83fb018e1ce461c8c3503ee2a3c6a4817b0d0e187c1d44e078c3e0b62702c5e10b55380e61a8ab09c0304f40a389389bff0ce413d4dc79b8e1c0a1adc3dd0d1e0d6c54446d98272050c36c4dfd98721b8a6fdc6190eed37e61df8545028e078263bc3e318ed2b861ed8ae09bef1c040f046e580961b92394c7290e1d37d60078017011537ce33f85aa9be3105420884b69947328c39c4def877209f247cc07d11f127562af83e303ed1b8e1f186e283e7275410181f29bdb153423b4de98a3e11a20f9c377070229741c1894713960f540f989fd05ea0ee45248de907e937ae1fc8de99876096a6f3c6330901379613580ad012d378e03e89448bd7159c2f549c3830605fc4e147798ef20b4a6f0c6fb0e1d377e27f84911bbb10846374ddb95da1aea6ecc26b012d319e63383569baf147c6d246bd8d1e1af21ffc3ff0d7518d631a86370b55375624884ff0a9a108425b4dd38c3e35225a3c1a1033a009216ac0f7040a0b3e16a8071059d0d4e1ee855f151e0d4c0fb49fb85e20bfc4fd42d5968e0b524eac37713a9374659e8b35048e2cca5bec07d122d27561c080fb03e627541c183171b9a2df26e7c07d1261373603e894696fb36645be4dcb80fa24a216bc2d71ac533562a883cb19a9314624c853c8c1b15ac628860c9ac70ee41fd44d989b2358a6e4c70f1b8f1bec0de4dc58d02153c6e24dc3818e187c56544ef8d0e13ba624cc491b8628326e2c16b187d06ee38786fb0375370e17482e113dd37061eb83fa994730d4547428199460a021a8c3e10e460d420d3c06b034d070603e81c09b7f097c13d4c3f8a0230fa66ccccd001633626dec3e10c460ada6ddc3e9188136e62a6846e9b6f15ac2404db594d2149c5244db38ad631121ffc3ff0f9536ae11782b2983727f404f899293ab0b9c17889d4981f31541fc4c098a8a36aa5a4c2fb05fe296a435c19118551e8e3d18c0f18362d223d1c86b049a094c604479f8f461e7a6d8c545077636ae09f81e0968f18dc68282ce968b0f241a18daa90d72d141238b4684430f24110886a82e3004c01181709b5f02ac04b467d99ae30aa197c4970d2619f41974b6d819a2db26c4c3e30abe36246a44dad8a1a13aa103c3e3040d36ae14483b49b5308040358c409b4f0f240b380bd03cd36860458d9d0076079a6cec039011534fe66b81fc99ef01940d34c75887a31b62b3847a989f01f41188b3495bf153c56f4c378aba0f8c54481871b112d2e286835c95e315ac1008da118812b1603281ac83e707cc1c08a5c90d700e414e46cb87be1b2a103c265059e1f0c063861f040e1b8a40bc0671a091f0661b8ab08d97188c5d88207986e35220f9c20703e60fcc1c18a6d060203ec18f894700fa0ddc6cc86c70d9507ce1f98383128e081c536830107121cf437d8739187201f40f983c906ee292412d89cb040a05ec0dd81371a391b2e5a58b4f18391ade2ad8ab0840f0e0c10382fb06ee251c03e830701f6292431389cb166e05fc5ce8cf50b0d189e18382650c4d1a3630b8ac48c4f0fbc63a432989ea313a103c383128e01f450e83d305d203ec1c487390e7e30e461a87230e561c745d88377143a081c52442c982f6080215ac54f15e1098e62d82c884b7157c64a42078c762a24118825b04ae081c2d98263056a205c3e0886a856b1a3435b83590c4e0ca415a468d8d121a3415ac6cb19ed098e131862505692bde0618abb8aa211d23e0c5690bf6142421e846708be00fc045806501e617ae3df84e686bb17ac6368c7b00e213aa164cc6d1a9a11fa0f9c2fb03e5085e1e883f883e703ec0f986c715b22b6c5ec821705920c7a10bc38307ae0e2439c8c39042e251c52482031396157c0bf81f6842f07cc07d86c715c507ce07d838303e609941838abd157634fc4a38a490c32) (ReplayFast.packedGroup 6 0x2c6c1258b0480c301845948b1b0c3216fa030c5af0bbe192c2df85f10c321e6c5928b0117fa32a40308d008bbf2c2c5778b1d00c219b468087b50cf116fe3258a6104962c1c57a441b80aa39bc22d8ace80ab0584737841b0bbe1dec3d185bf1cda015459347a39cde12745928b2300aa178c585824915e91dee2ef8e6f083605843bd8b2500aa39da3bdce6f167e39bc37285df041e171c71f85ef0f45177e737841b02c2171c1078a8314f601542df8c78883739ec21886b51cde104435985c7083a0584737849d083629e453b8b17162a01442ef8a8d16321dec5b18a9f0372115c5884a779cde127420d8a791502177c53b4a8182c239bc1248aff16022c0c0288a8b0ef62d8c54d81b908ae2bea53cc431196a2a0220dc5ef1cde1b943d18e0482c339bc24e85c70a6a083c7358e7b1cf205845408a7918f211ec2f4841a98f329e45408e3f0835058673786d50c0a0ec41d08e7b054639fc73e8e6f093a1b9402584110a6a0eb429c820f08fa18dc0318117012603e40458c7902c234b409a4e7f9c3639f62278e6e9cf339bc24e85bf196939ae73580791cde127473c8e7b1cda32d42334e7b967e39ba73cc5ef1cd601e4737849d087e119a25dc047097539ae7378b3f1cde127473c85e908ae1b943d18e6f093a39e42f484571cd51e8e03c83b107660e9c12a87a29cf339bc2258e1a94ef092457f441b849629da20cc41918ca1e7420d41c380ca070a73bc255161539d60e4808a8557016c08082aa84730dac11c4e7380b6347a65ac5df1c35107665a8e1a806700cc20e40018f3a1e6c6328ca900012d462fd8bb4960f131c5834047808e2d42738c3830fe139be297847100a211ba736c5bf041e171c71f8e6b95fe092458a4b3f8a5e015459f84749c0b29dc1258a788b7f083c2df8e049c7f1ad435984131c7d07ee547855f03f5381635a86b308263812734c69509c9399e28484e4893b1ad4359820f0822171c2d544198b6a127420c4691878e079a21bc4c70bb21a42000c5b7086e000420e4e659ba2094c1268baa9b8f04fc6e38c08871b0f141888406856f0f4c17583fb071a0ada731c623191539861ea85591925397e2b283e9040132de0bf8dc919292cfe14686d48f5b0a343d645dd8bba32da15dc033057509e613c8b3e9cbb34846174c878ab215dc6438a8e896b155c25a44b78a9a12da1b1c3e906c5396e0bf83db1b9939661928e0a9bfb37f41c44e5785ee358a72ac21917651cd612f87351561394e1df81e098ff01b463f4e4b87c214da6f8c74307112ba62a78ae8956b074c55a4dd98776392a68bc1531a2d1d361df874c9acb03bc6ec482187c62082644c55f1ac91e162048784940b0f7450247b787761eda5a6c3c1169a1c325b5c557191215d20b6c6811be205b40488b6b097939462b580e70901393e2a188069c9b0f040f143ff87fe078a725c3c113e51ede60781e282a305443db4c5b819a316a724c3d51115391e1ea8caa9c8b03346854e438ace139a720c53309051c2e38585769c7f17b42d54e3d942e13cc50d4e3b94a613cc52c4e39938e13cc4e04e378ab21bfc3808c390f1207e408285769c6b155c6494e3187820782717c203062d12d625a85769c57155c53983d7191138762bc8af3991e0e223d1c7a315e62c5453c824d15dd386e29a847a9c2f150c45142b587960ad2196c49506592f5659b8bd5049a2f0a454c3bb03c5229645482fb114938062a088668f6f12643db495f9c02257c174895a9c030bd41708966998f1504529436187ba331c1b04df39be624b427b8a4c9be713e4279892e9bc7378c49e84f714c5378e27c84f3128514de2ab85369b9f15442374d41816a0092196c32d1a812de62e08b788f6f0cb43db42838ab20a0c0fa4b6f87aa0fea452c8a505de22a2257c00d001603e2254c4af09512d6e2a1854113192d3638081e296730eec1dc8964965b2cb45a68b5b01fa2ce25a6c10102062caa385c70b03ed2cb65b78b4d02122cb26e6c559050607da6e5c3d514892bce1a28af282c305840a88cd69acf0ee44184af78c322bda1afc0b906bd34762ac83d5193b15dc38581f89153266c17888a898ef20bc0fc4c5b87be1e921acc3d906b130f617282ef132d30ce2ac83d51acd306e39b857896fb0ee445d44d18aaa13425a4cc351872099418283eb18ed296e0738d748cf719ec6f949fb81761dda4e4cc331561270e1f686f893230f7c44548f99322349c47c4991946e26444c949b382e62e2a4c8c38506f623e42dc8a49128e1ca44e549458daa34bc67384728e530c9409e8729127e09147174729864a0efc09e825b0e520cf249fc3e302fe24fa2dcc56b07d216e249fcc6704b50d0633b834091f3009c470477f864a388233ac77f0ce90a6e70d829b0b55069e00e81a68eff270c49f475b8a9e12e238dc0bd02b6079a38ccdf515891c5e01e808a803b007400b80f885370a6c01080f88ce311e422f45c38b861a122edc671066913b62a8815b1c550d9e6198a88859315ac1644365830e0d6a1b1c56913650a4e1e68d1c804f07cc51b8b7d004e316c5a48a5d07ae0edc1fd8739187230d41be8a491396385c143c6e3009b370c6a4402796fa2d244fd81f301f6009c1e68bd9063e0aa46e68b431b420134220806717ce2f342ee8cbb0eb61c6c1c3834f0465009e07d8b7d15b2)))) (q (q (ReplayFast.packedGroup 6 0x1f5c2d486791059004e0098411082a2ba440344a38026147c07c87870c3a21f42ab814b082610442ba85770fa211843ad8c7509c903e600980f90a3e2d4207cc4130026006c30e887d186a1fac3438c39094615ec0bd8dad0a3e187407c84130d8e21d426584cf185116a600d85a587ae29fa251c7ed103d05960728d768027193c251801309e203e40b244a38fe2006c00984f10826105427b884310ea0edc2ab83d707f21ce461a84a319d6207c3438cc8812312141808e1c802703e442d80130fbe0f5c2ab8091106a0bd41dc8d6319321d0439b8579090a220c2e48e008123024433c88068b43150c2cdca730b27323c168409181f2024442d4589890a15e2048c0910a86219c3f8886109f205b2048c0130a86006c1dd87df0fe20f5c70788430b1213c4048458987ae155c1dd854305f632622c2c3b707f1128e61c8c350af61e6c675416f87de2e220b6c77314e5008e6198ce5055e2daa010c5690b7d006e07c885a8027193c00d858901f2204c1f187e70296104c63a858508fe214400980c709ee1e9200dc5890296104c2c280130826052c23f80e9018e155c40f85931866128c44140138b52008c00d80130822105401085530a2605b425c8a7902dd154e53c87fe85a30eec29740f98e6a220c07c8413029611fc07480c708f6154c1688593903e20ec3e086e285a316e407cc7df01f2164c1f3867905a21f622c9c7d3029616842cd85930826169414d847e90030f8c44584f71ad51fb60a584131a451f4e07c86ed0fb20fa4168c0f90296166c3e9830304ca0dec168464d85da0f8432647d98e6a220a3e9c61d10fa121472787a310751f3e2ab8ab08f470f84731438d87d20e3239ac0f90d820c440a5865a8ca70f04604465187c6222a089c07d05e2044a2dbc7ed17810b2e1f08734850703a416940f9870a20d40a584130822121c2db86530296104c2c2841108de11fc0638d2318ea187443e801b0026008406280f9078e0f9c1658651103e21d414187f08cb717ec3344283830213c414185410a26219a329c413029611fc0638c751a46104404c861d10fa349c08b84630fe217ec436881910022aac2a18b4c8b6f18ec165c5a10b261044165814b0826161215dc5b7057519465da865b0cba101a0a5c14b0c9f21f430ec5190f6912ee36084ba8bbf039429345c98a262d420efcb831c91052e20881df029611ba2dfc0e50b91052e29f814b0c3e18cc41d83e116d6128e2788b5083bf128c0ef880714f2052c2df87cb0e26207c3ef8bb10c6620ea2dfc5570296187c6a486bb07c218cc40644a38b1210440a586050c32077c403855108e20264328865301a620d43ef86331076216c1eb82f505ad077e0a5864f0ca618640ef861f106a0f042ab85430826104422f84f10aea35bc5b587890fbe0f84380883b03c6039404c812483bf052c2a1881f07c62d44284851f0a2621d43f88867111634240ef42cd87aa395a165c61d08dd052e441859b0b4218e42ef85930826052c2b185bf08fa0b3416582c30c3a081c40f414b8f46166c2d086390bbe052c278861f10fa121425147a38b36168431c8593082610443d180e90e0e11c423780bb0c391e8e30f814b0b42166c31c85df0fa60f8c3d187cb0e26147c3e7888b0a121f623b5c3e316d5128e2bc8787186a128a1d8c05507620e84181829e8cf310442a880c308e1177e209856b01ee11f20b8c3030ed5052e0b8814a8947352440f41718b42164c2088678829716842cd86390f6a104c208841508c2117c0b880e9011211f43838567029631bc208841308be11843da887d0d562fd42518bee82e321f435585df17dd052e0118013082210540a5817090c321846174a8d9c9230ec6cd4a8b8a860eec73047ff8a8615043ff4a8385de358a540cc8f07f129f61228bb294f7060c6e346e980aa1ba23adc15f0a2e1d6a53cc4110aa202e423842b581720ad23adc411082a1d6a53bc5511aa524de62a81e090c3219c09f87f090bb0f845b547ed968609145e647d188261044230845f011217ec3e8848510011e6e0bd868709d519e63cd8dce89cb104c20886790945059642d809110ce13e473840918826104420a8681012224dc25e852b100e04dc0b28c2f0fe21bfc27b8c3510ea139434387eb8aae33aa3dac54919351e8e6a487d28f3f0c0c62f479b8dda18723bdc3e916cd1dae1f38cae8e9314ac1fe470b8ed6129236ac55907b61c2a33cc5fb08bd077e09f84111812077c1e0809918d220d22efc883090a1f7a2e4c3ef188116fe2a48d7e8b5f082c10683968b13104c2b580e708f90f0e1e184068a5f0f5c1fc44a38a5e217443684f9090a128c3f6452f89e613dc43087eb090a128e0448b08883f128c20f44c7807232021b4c3691a4912ee1e38cde893b15942bf441d878e2a52019c5b70065106e20d8b9f09962f9220dc4c9098e2e9201bc749006d0586025805514fa2d9202ac055158d01862d685f10f3e162202ace6f00aa116403080551cde171c29785390d9e12ea030c0551cde171c20886b50d66113c20e8e6f00aa113c70d8e6f167e015422c841b00c22c441258afa80c339bc2e38b3f083601842d780470b7d018629a8e6f00aa113c22c8539093a17942728b3f083605842e486e5066e1b5436780608b5f39bc02a8b3f0836128436785ae8b7f2a7c1258a9a8b5f) (q (ReplayFast.packedGroup 6 0x2fcc57d80530ea21772084cb0315aa2c045df844d17ca1d2c5e58b8f08b62d0401581b9160a2f5c55780538f5a2d7c029807f02122fb2582cb01177e116c5a08ad50e9609245e54b0196022f2c6898bd708b6093c5a0443b88762ffa581c45717e52c061238bf915ff116c1228b408f3b113c5f240cf889a2f92000c001019d17be5f985ef17be117c5f6879d179617441238bbf0fd21b3c5fe841918051e7603485b119662ffc32185cb11ae17c45af879d054e319467c81c9171d2bee035806f08352bd6249874e95e30c1c62b47ff83fe07f429587fe95df1d343b9886a95d702240914ae58dca11ca569c7d304092b461dd8c98959f0eec39c873b18721c042bd81b503c10b5e16f82d695570f6455547df8aa21f7a563c3b71519107e02a8b64806b00d420f474b80aa1d2a150c3130541070e01d81c289d315a427441f58abe07d2301c6130c052ace02a8aea8c1b075430642d787a60b5a555c2e519410b561f782d494fb01545a248cf80aa233a1c8c517072129ee1cf827703b2075c2248413004a10b46524a6f892213fc4284a458ace379a41fc15f052520a61ea8a7e904b0994572436b86d60b62409ca810ae90a8605d82a086b70c941ad42af8dc60abc6a442b184222f341078bc1055a0ac45ec8b75023609145a145d79026300440986ab0bad204e4128813104f187436348258b46167466148138b46167465c8243841e2f041088bcd04862f623fdc32506c91fe6108820f0d56329a3f1c3d51a211e5617587951a9504061dd83d50ab22a2c1fd810114891f861dd81471cb919362ab864c8f4f0eec72e46a98ff6027c413465d87ae38d2303c43d102517f62428e628baf08441078bc91776091c5fb45bb8c4636222dac40517990856109821515a22b4c1da434d8d520d32298c549198113265d48355184d11762ac8c9488070eec6078db087cb155c35d43cf89f21fb213ac211041e08ce7328dd1178e09145db407b8a3a1ed202ec4f514f501661cb85bc806f0efc707401981f600641a7837b10520bec02e845d101213243f1807d0b75006613a8211041e00645a98b55048e09145ae8b2b08aa116c5ac803716ad006607d837b079e0064107834f05e20174190805900f60f94599407b841e08445d5863b00f609345db865d0cae1a9c5dc8bbb177a16d42eb85fd04661e9c303405981f6004400f80c500b20f2c10c883e87cb0df4153405981f6004400f80c506f615440e9859d0b2a084400c85a7042a083c1a783fd05e2017418b83eb00b22acc55b824514e2072415343cf86f603ec15482e1069e0c5c02e42799b960e2213ac0fb069e20c4178805d1062027c04c80fb07ca0dd41bc831706420fac13a8279021208441078a7d178909d607d8213042a083c0e48d33079e1fe410c827515660ed213ac2750a610f3e69983ce87cb03ec0088019011620941f284030fc201f45388a6f18b11f8604c8c610fc1209607d80110032022c108820f064209e408485fb17d509e6108820f1ba22ccc32e82788f0b100c62c45bb8022006404582db15562d0a264c2db01f60844109837506f2209418b832110520fac1ea83b707ea1ce461c863305b2031c371445d87da0df40ea80fb0022006404587e300fa29c462c84031c5d01761088bc3041e2eb41088ca7002200641228b370b0e1174045845508b62e745e981c917a22f3c02e84c9171616ec3c24aab8422083c59b8dd10cc20c823f0c7e1013e1f8a54fc567087a11f2417c82f03ed2a6e1ea82e91706391254ac18109ee373253cc0e7185529561f780e503f9293e3638bd8926317ac23f817b0c3e3622459c2df1959220e27b857490fb142467847bb878e152c5bf87bb07f921d62b58679988236a433c486d8aaa1fb2274c499033e13a2435c4f71131219e64785748f77397c40687ba90c315647224281813e0a046bc485b8776027c6b48e4c90a310f4721484384ca02ac077809690770eec49b82d0906b14642c1482d87aa37240fb481f87ae14da40cc36b169d020e04380830049204e3df8cf083371a5c0cd8dac819f173c067480d81260104009480798821ffe1cc81ec8cdf0bd46058d588c0318042f3851e895b19bc256868482072fb45b9810316811fc6239822d17651fb62a085748fcf157c3dc47df884a02fc23847d98a3234c23dcc3e3187230d437186bb018e187c3dc4197831a065c20942bf8bd20afc1b4823a8027004c5bb441d802610721b1c01306c51f5e0098c148cf7004c33d47d380262d1a3e8c01310d51f060098d2c8f7b004c711467d802619f231ac0130c6918ae009862a8f37004c69f475b80262bc207ac01301e91cd60098cd68dbb004c45940598026016233cc0131529193e00986dc8c23004c308462d802618b22e4c0131b0d058e00981628b7f004c6c845ab802631c22d4c0131a29154e0098cbe8a3f004c2d5402580260092272c30d05a5133e02a8ab2826304c4629839907f9128e1ea83bb0a86078c3808e370b79121e18084851925105610c827e8827004c0548d408823004c05887bc821b37cc2084029802604340144411949e295427a893082972f540a58b3d04922f1a0a5c25504962cd207cc2ef0711006e17d83888027187443e801b0296104c20880f90dfe004c2a183bb03c60264243401381f21ce430e887d0946150400985530ffe) (ReplayFast.packedGroup 6 0x8441078bcd17820ac41238c010cae2fea00fc01f0022196432f8e15008e047423a40478cc209d200fc0110236084410785b70cc208ca00cc3e10bf90046027805106220c2c3ed85a30b3a165410880110b4e007c033829b0032011c062805300961aa45b687f680972a14200804a80a70064108880910161fcc029880e808f1f6c027805100ce169c2ca85a30616167414d83c7008e20e4066881a808f1004023406780a20fa40ea82110022019c1e38c590a6a133c55b8201048a161c53840678fb60144027830b0622004400f80c50032084441c883110062124029c09f04622d52028c051009e0b6c42b887900ce197c029887107ae155c58788630a8213cc64c83bb1ace1bb44014067809e17ec030c211041e2f3402fcbc1048e2fea029c65918e90146670804f90fe013c2d1859d00a2206c10188390c72188c4138c0080a3013c42b87db0422084c365883900a221241f58e070e72006a028c55f05b608441098389186e09e439c8871018e30e461a8e070ace10f44ea8ceb058239040bd84ee809f1f6c6688879009e0c6c1f380510406206a028c557090a08441098e0700321e1c4248577186e15044388d6110c5013e1e283030b46167441c86390c46175c10a404b950e1e12023ca911526316201ec51b193500d621e85670c6611ea019c4910a02159c2238e688063052c3558bd9168609245e6402d8606099416a402b80ae0234694400d8e920802000c02d17f200045fe803317fe00345a081610055003601a8bcb005a2fe456a8ad704aa094c5eb800d177d00ae0008bfd006a2f2c0168bf900562f7c033803d177e09445eb85ef08a6072c5f28bed054e2d7c01882ab0e8e2dcc65482bd1a3e206402f8ba4807b00045fe80351796019c0198bff15aa2b5c3f480510b8200f45bc8bd716be08ac3748299051217b45f28a7d06d209b45a782c716e500d60168bf9049a091c1258b41177e1fa45eb4033805a2fe40198bd7006a2f2c126824716821fa45df403580662f5c0168bf915aa2b5c0068cb304722efa019c02d17f22b5456b8255049609445a08bcb177e00f414c823e800300b45fc802b17be00cc5eb8255049609443248b4117962efc0008b5f01460aec21d8b7280031b3c601802d17f200ac5ef8ad515ae0a5c11f8bff0b9600045f28453009e2fb2000c02d17f2172c015800117bd00ce0158bdf005a2fe42d88033179609341238b41177e17bc01e86cf0396114c3c08c0317ca2fb45b986471ce60aac3a98b5f18ca0a346738035068e2e3a019c02b17be00b45fc85b10066012c5df8253168217bc0338cb303960a9c5ff8b5f0c7a235a019c02b17be00b45fc85b115aa011c3d98bff0b9618f4467804316be0a44019404780562f7c56a8ad7002a002c036807516e62f941458053051a0a145af82bf008e00ca029c28b044a08a41a1858f0b220ae411d826f06d100362e0828f0b8a089c006800b068a0d0c11e82b90b2e09bc1b48c7a809700b40258bf8809f10645f9404782562ffa016c6ab180d00ae0168b410056116c5fc402b805a2d04027802b008e2efc1288bd700a6035c5e54053808e09c2015c047177e00b45a0825117ae00ac0248063023639d2027c02d089e2d02016c02b00a62fe40168b63177d00b60298bf9019e00b40298bf908ae2fcc03c824f048a2f5c5e58d131a0e2dcc5d28103036e0424027405380a6011e023802a80a7094c5df40478b8e011a025c5cf038e2f92015c06100e62f5c5c78ad515ae01fc5e584591682014c0158bbf0096171c145841f119e1b241148be500da01c45af828516e62e9415f80fd036601da029c06108b22d04029825317f109c61238bbe80ff01840298bf9049a11645a0406180a62fe456a8061168201fc5f28271177e107c1268bca84e3014c5fc80610473094c5a041c78ba2172c5e58bff00ea1eca03fc05317f2173c5c78bf300c22d040398bd715aa094c5df804b0692300c25086a3049a2e945e58071119d01865f98061177e113c5f2805317f2173c2d9807317ae01fc3ac87a10be2091c5e58cb317fe05863218bec80ff014c5fc85cf007e01cc5eb8417174a161c08d8e7316e501863ce807317ae1fa45fe85c7007e08a4138805317f22fb432385cf00c101ce0298bf908362efc03985dd17ca173c03f84c117da192c0e3843280ff01cc22c85dd00e6106c5df804b02c22dcc0298bed17f2192c5f28bf30b9e01fc5d28417038f1d643d084fd0d9e300a03fcbf90b0e071c11c807e8bbb113c039c0731681106e029825117f105860298bf902c209445df41618b8e012c0298bf915aa01cc5a0841b00ce05843748be50bd2016c5ff8d1f04da1d545af87ab00a219045fe441b80a62fe403fc24b179501ce029825517f1014e0678bed00a62dcc02d807317ae2e3c082843108b6115c5a08bf3005609240dc8bcb00fe1b8465484351a0e106a039c45700e501de4468bfe80e701cc22d8b4080e72fcc0298b8f005606e40398b7300f2040c067804f809e01fc3708ca9197622345e58cff17fd01ce5c78bf3037200ac0298b73009e01e403b8ba500e601c45f28bcb0206340a03bcb8f17e606e4015805302f601e45f98109089a01da084cb73009e01e403a8be50836040c6314053971e0424035806300de01b45d28b4117ca2f2c0d9802b15fe2efc1248bd708ae))) (q (ReplayFast.packedGroup 6 0x106402804102d2066a1c9c44903d5066e432854109f213cc3f788730aae103c205840d087a066c42583dd047a1f1c561875e858f213427c87e483d702b405f802482d301040b4881d03d61fbc27b8d6110e507ae0b4881d1ac20b1a0b4c16910e613dc0f587ee82d313c40b442d5881e10340e8876105a9037e53b80b90aa213b40a780de871f10fc06742d587c60b52164c84f09e62132158c093039a365c01c8024847b1aec0dec61f18e905a62b48aa10922153c0e98169187e0ff425c867f074212b20b4c5690922055c0b481bd158203f40128445056106f62b484910a9e074c62083a70a7904c6712845f0846072a022c0ed02610106020804510e505ae17a8c98808b08f43f7880502d60f1c24e8557008a20742a883fd08aa04dc65b40458812102c2b48045049a04dc432844b059105ae11e849d100a21643f783d70aae0e3c4328393026e05ac42085850e721cf461a86fb0fd606f4343817b1ac2207427f8afc8727154464f438f8aa2105c1c7423d847a0e1442c423d893a155c402804110e60e4c432854104790e4e2818ced0d4a2fd21c7c409081e150438587ec84770e7c3598b0f019e13fc2108442808b15a4204840b0ef60fa43488093040208ec0228bdd09ba2f6a160c25104010a6624c819f02aa34d2129c0e904a5090e0748aca80830104402417981b21ffa020c041057e05e4461829910f5037e0f6839901b207f40c882430429036606f80d900490a66432854105321a3c1604179808205e41c9881d03d7057c0f584ed071d0e4e24e855502f2207443287dd09621504376884110660ef46d9884b0726216417a83d119310e4e27683e902c505e624e85550582103c2058178871f35741cd80ad1a2e085401283990a2e365c0fe436987de04ac0fe42c98812103c2068541083d010602087ee8567037c6b842998aaa103c20584d105321b6c1c987c880830acc0c080410fea060c3fe83ed059108f6207840d0aea08f43c3838f0ec5010624e82b308b206040c18041094a05ec1b4881508ae211a1b4c181103a153c0e9817b098a07f422783690fb913160c183ed109512960bd8811108a115e1f684c486d3024444084090842144c2fd84711642131c2b581fd09de1d3a11ec40f081a204c1c9834a80830f1c0c0817b00820ff42a78457102901060bd8181047a0f1c0b48041102a07b41f48074847b05ec0c08183047a34e440e423d82f60da411e8cfb10290da600b806f06d205d41b9884686d310242058bdb09662f8a159c459093a2014159836910ca2074252885889df12540a5436988b2219424e85550816103c26988050eea1d0c1eb858515422102159c40b081e155426987750dfa074415983690a7e201442c8d3b026e06f226dc0c51a19071e09b816902ae06f40bd81c6899f1b1c013444f81be113a252c3c707d20042126c3c707d2093224ec2bf10f5116615f887b08b215042ad840f081a0d2a22cc4090816112e5648ac308962afa22bc3e900ea34ea22ac37b10950a66207840b0531114e2a5857c86d3103c2058368889f03640628a7688771e6424881d903ae10ec0cc8449182d10ee06b8025085a12e20bcc18715c205e426942d585aa10a62658a8e85330a6426d441f8eda1292159c55d056605e4724441d829e089220dc40f081a156c3b08a88883310f4678869b08cd0afe15f881d0a3214c220bc13702822b3442044138c0a198a208c43d1c8631b42f584970932195433881cb0852052a1b4c2990ede134a1b1c5650a9616021a2c45f08ce00fc07e43438e860b3216ac1d1081e1034294871503ed0afe41a82d5057e21cc3618859158e30dc420837710950b563f782bf058f21cc61b82c186fa212a15fc519193614b421e8cf10f1e1a1c0638aa88577022409042b9887a24c212bc21904ad0ace207840b0302134a158c569182d0abe1738a10855707cc470405987ae097c1dc8058808709941cd8331053e2bc40218024854f30e461a82ae85370f6411882e705650a66206840f0ebd0a5e1db813d181e0772148c4210a2a15345748b0f08e2125424980cf015a020c2fa8468851717ec23442898e6e0f3a121c2430ade025a142c227040104c62b58551029604c41d383a10402004c1fe413183a604c429e42798772197213ac3cd03d909c628e849c84df158c23d426d890a35b208bc1171b390046008887484ab00445694253802229ea128c0111019020e0088082832f00440cb424f80221802126c0110cf1092e00887ba84870044208423f8022104a009c011002508f6008841c847700441b1423980221f5a114c0110cf5089e00887d2844b00443e8421580221f02109c0110f790846008867c841f004431a41cb802218aa0e3c0110f35058e008875a82c3004430640f5802203d20a5c0110e6904ae00886dc821300443084103802218b207ec0110b91035e0088162819f00442df40c5802216aa051c0110b5101fe008864e80e7004428f4025804a004600887f900e501de0f381e9073201d6295820080e7004412140678f0e0f3a030c3cb06bd014e64a8c3b1859014612f8dbc809f0edc3f14047817215442b580e7100d007e05c8aba8023007c0088405104d00460088211041e011c108820f0b6e004408d806108b6115438384708097080c2dc8318808f04742db401f80220c3441c801f0022) (q (ReplayFast.packedGroup 6 0x10ec04e821f04fe16b412c427986a60a6a08ac10113f229641dc8a6911be09bc53584850aae0f5c13c840d06e6395c29f854114361ce43a08a63040630e439b815f138e15ec2c4817b09e229ac52c810113f20f5c72b873f0dde09bc46f83210132386408a4321820227e452c8a6b0406271c1eb8e570e7207bc1cc839d0642384a26dc2030fce271a01ec54b00790406080807b04dd128e1df81e282030404221c38504dd04062218a6911be296426d8627138e09344c781010945136e52c8a1b07a6110c13786190dda263c1dd83fb0e761c045878a631bf20e0c51a444394d2237c26e86ed09b613bc22189c689df080c26d44dd94d2237c535848514b21bb44c785430776197226dca6914d6237c2428a1b0dda263c2a187a289a3152c25c83cd00fe0ff400a841c898f151c13744b9879a1c6a256c163084a021c2344455815614b411282150269112e225845486a715ac2768551008a30ac1a9880686c7056c05e869084df237c089836304de127617d8a5884df127453582e714360b6c362826e893b0c0417c82ed14b227e424e8a1a86c712b452c811306c6271c2af87b90e720e221b1c20306c512963298a6286c70d8c41a811286c7044c35f88df0836131c50d84b91286044c1e9858306c6263c1dd83fb0e761c046d884a4898f12e450d81130d7e0f4c4a18a6b0fb2263c1dd83fb0e761c046d88a63081a1484262c8a90977026464b44b994b212b66688112894b143c531449d8d862eba020c6b318f900ae020802a88b3010436c445780821b42004c04100111156020858c88a301043cb444b80821b5a21dc0410d9909be319858304de114433443c3827a04fc51442d9800a125407a428b8842144c1454113822629a2008c3cd00210936183882482270f0c126811311be296421d8a6b060212142ab856b0896286c1f780f7040a11544fc82651086115c2a08a6305262b7c0628a3500e20edc16c861f1bb5115e2ab8af30aed11561eb85570602358c39c8c350d76187c240444b8aae10343d18541076e0ee45318a3515be27e221dca591286112c21d444f85ea09e2225c3d70aae0ba42b58af713f2358c39c8741186a1cdc35d83cf0c3e298c24080f301da011405f84da8787093446f811314b2263c2a183bb078629ac2428445860219721e1c8df078610ee6af8a1a8787150c1eb885b13f2155c1dd82e91932378c1d4c619161d0d661928358849b0934534430398c21d1466280ad044e0da212bc6c10605093646f811304ae29ac12682031435093624283e11cc6150c2a0856b131e093453142578226357c12b40d38d82034a12bc11307d215ac100825718810c0e18883c285e3150c4c742579436250c46f837b148e1c646a68c4e822729a44e3811314b2237c17882570d8e29ac242830115162f644c786ed0641095e52c894304ae27e4183830304ca0f546f58a4707d6384c1cac2fb16d1095e52c83d50ab2250c1dc82f51bd6358c52387390e761cfc3a08c39186a1c0438e873713aa1b8c3f58d491af20f3c0bd80c70d0e187c4c78a6307522a841178a3500fa095a181c3bb0dda263a178c29b11bd03fe251810101fe042c68e429b8aae271c52c8a1b1536106c1dd83b9131e2bdc4fc411394d2250c46f829b138e0bc41f3843b02260c0c1ca411391be0a6c4e382f108760f1c178855914d627e424283e30226031c22286eb0dde30e461a878d13aa096c6a48a8f079e05ec523861f0d0e298c3a28de5198a0ea411a8024888b38cc6be443b91be10ec221c98f14d6150c24288208877156446f8373931e29ac13689f885e3250c25d82f10d822eba178c30b131e27e46bc86ff0e0a30e438e825b0dc6291c06383730c660b4c51a822f00fa0bc412b429b9286237c4e38a1b17621c3c39687110e4a0f8c14d439584ca271c5358e13090a1e1c2bc8de30187030c64b429b938e0dec523817f11be286c0668231072a0a6a20dc9c714361b2c535440f9a9a31ec0388d388087042402140759b4e312c6a2815d0a5a02ac10a8075074604d4112440d87ae0bac4e442718d7e09c21a9c0ad04290b561f181d1187230d41a9872e85930f9c3608c6a82af055c6ee404188760102163c6811ba9010624e85570082150c207840d1b0a1e240e7834b09e21f1c16482d508361f94163886b109e12446c7884507ba08f2164c2c905ab106c24e85570082150c207840d1b0a073c1a5870d0f8e20446a482d50dc6187c4278423818e2b2a20dc40f081a12740208d8507ae1cec65542c98836270c20d849d0aae01042a1840f081a36143c48577039e0d2c21187090f8e110c3ea84851af2214c41581930c3220dc58783e1047a0b22221c49d0aae01042a1840f081a36143c4857708461c2439d83bb07ae22a41fd810b0fb9106e24e8041081e10346c2873b05a212742ab80410a86103c2068d85039e1f1c42283dd083608f4427443b870a108c3848041093a1fbc3a683811081108e020849d0a86073c207840d0aae14a220fc6950d2601ca20bc0990c0a11d2205c4911c591026281854d08750e9e2a881d30ace2a7c3ef853d01ba038c24c8024858315a40e98a9f0a7a1f7c24c814a857f0fa42b482c10ef5010615f804110f50e862a78ddd0842125423887df03d6052c22087be84a30f3405b81ee8337089c0fe416989222a7c6ee8251192d) (ReplayFast.packedGroup 6 0x4c64718d4b115903be21e827701dd03ce4538df9112503be21e8567159600fc3df857c808702f42854029846a010c01483b480870ccc11b8042812708d40b8408b8a8625ba035c567081100fe21e8706800300040358baf0a1200fa02fc8f109f2262a01fc05f00d600fc2c0405f80020e141c0806b078a00fc1bd8567087a31d454f8e2519a6382420384af034e0e94115844309d20a7a01fc03f00020f141bd838108021a7c2fc85f719e214ec24b403f8ace00fc000806b06f60e041c2835d087a017c60b8cf50b0e03bc119405f8ace000421e8e25070a0e0401f806b02622a7c274856f08ce018c294403f800215a41f482010ef6017c248808b0386161c01f84bd0d3233c2045c5690402067c248843d029633c4213809280bf00041bd835d0ad20fa4100819f1b520e0454c81d500d60f140458717087a389419a8d370896017c2da408b80020e041bd856907d208040cf877b00d60f1404540ef8692127427186b0811715a40ea843d0296389419a8d37089604c40778464805b0694016406b8a12000403583e7070209941e2837b0d3a33c429d855c80d700042c7806b095e16440318385011501ae0008a990ad216342c783c5087a03cc712806b022e1c5c045829d007e09a4225845e80d70fa421e85671c4a367c23384250d3617dc6788631083613a4296849900d60584294458f80020e14000837b0b2237d42c78cf70d3a18c22c8c0010b1a0dec1ae80308b1f1dec000458d880a00022a3c53b0a8d162e07e84ea8b03159c28485fb087a19a43358e250c5e04222becd8b0c7115ce666806b1b2515be296843d10a233c43838697034d158e15185c1053901960328da08abb33c42a3c5390ce60ed229ec0250156025a29ac2671b5d125e24b86731a6e01ca285c50b10a114c61df89848a1f0ddc51f403b8076338a27dc14109f209642b944a18df60702239c3d505d22e0c430439f8a02102a000c10b00022364000839f08772fbc2428a5e873f042c6a3431f841e31d20e6c1cd01e9000628480010706042c18f856d0d8e2b645fa8adb073e13f2043c733010d10de341843a883f2b6c56c839e863f0c7c1638000863f0c7c000832f083e1a3418381030c0601cc2f9848a883f0c7c2b686c7083d0c7e085831e886b13a4111442f85f60fea18fc3d7063e0eec21783fb06020ba450f442f8e761c0418f8001070615b4363842f1b62143c5714433890a1932217cbef08471214533441f98ea2a7c16182fb17b10c7e18f8787186a0f5c208c55704790c7e3768b5b0dda0c7c242810b13290c7e2ab857684830ba465640ff8a8603fa108c5431309075e2a1854112fd063e2808afd0a021a5420f4177885a030423941318b32163c34a86850d610006000810b8a12159c21e85fb026231d2043c43d0ace104407e80ed08f9016e61c8c3500931b8c3058d4880030004248849b098214046a3843d19e21a5c5fa8be700921d5c63984fb03620e1a024c435197610cc02d8bcd0baa2dd41208c00800310f4376810b000214342b38e25010e22b463a8a9f0c3e063c221885109d214b424c804908ea05dc158418f82f63622085c001087a14340ca810a810f000428680871a8e00040d885670dda110c21e8e2509d6139c274849917ea2e9c5f3804902ee2e4434c869f180a2fec25085cf0b99012606080491b05042e2b384e70932389422182110a5a13a4060847481df10bc03940879a8e00040cc818f010e02f421180af01de2d845f7831f02162f62043c001087a10940438460839b075c6284049807e01240e640018a121bb42b68387087a05cc2b384c10d2e38942988001069e351c5fa8be70bb210cc3a9875718ca1df421b858b0cda1da460285c317c114c63638b908a53333423a4423884602bc01241a983522372160c5510581147e2ac8c9c8a1f0ba418089188a070f5c54044fd912213e446e44ef8a5a1f12195c32b06e113a630d861300e5108e211802489bb0f3c46d44db8a822372263c3d70b09127654e86e508c911461eb83e11409112e2fb85f900e5110e223869509d50a9602a82a4883f1244114841f087710ac25b44238aa6025a20dc5391ccd09be7208e42842f0edc10b40bd833209ba055c0ab01790e662b38cf287231e4c00dc74300350dce3c38369986a352430f8c3908461b8a1aac17b0c610d462248dac864330b4511429b89f2204a13fc4910a9a0e4213cc0250a1a1a746ca426f831e0092130c5530769024e34f846480df143425c8d75032a36b42748cef00de14b4012809304e908966b983a31aea06540768225083a35420bac5590dbe2182005c017001605d212ccc850381087638f83b707a6097c6ff8e20817b02f4012421b84360874225421f8dee00220abc49502ad04566f28226820301f40df409d84de0e1404e849d11bd00361f78265079a12e40068369025636bc10a400d8316053c006409d8202131c04e410184de04041c28a58820304044fc821f131e0f0404e826f11be0f5c6b1873909b6045210fc26f007a027208aca6b1436106c12f862318260d44523409d888629a408089f904de237c52c811507ae358c39d87011af2263c13c8a6907ae358c39c8c391abe271c3718557186a1aec064857b00ae0aa439d8ceb0ba61cfc38e871f0c760ee4437837d148e061434482d506aa098431487a908a2))))) (q (q (q (ReplayFast.packedGroup 6 0x155c558840d0f960eec5be87371146112c24e8adf11b90d7600d80c3089613dc04840c38ada18ec1f986c70602121418e8c208037030c4a4892306ee24ac44884171512006c3e6418386ee232a061c18301860ddc51c42d78a862b42061c3771406105c1ae849d10d628bc4bc8c97161e030c04c860505ae278a0c1c18311a2155c2ea809d08962df41c8c1bd1bb5060e0c18a4b143e0ba41e88c2d0e7230d42ab85d506431aec0de809c8307060c5018a070722155c2ea83cf013a0b1c50b424f82960e4c240847d0c2a093a0c1c2e9089a060c3c987430641060e22684170aaa13dc2e285230306288a226c2e9082e0d7427b849d10d6113461685ad0e7911364be8aa11485105e085809c872715442b4814b08ea0e4c23e42a18176186457282a083bf0f540ef43f79876392213ec0b90249065e0cb8153047d013e027831508ed094e5d98d2f0fe1013e0278a5c80a327ec24b84e8809f28dc13e8a6d076e0b6c0278051060a1bb450e8993195a1ce461a85f1128e2ac42908e1e80a3013c101804f008e0edc16d8a1d195a1ce43918c350e7627f4027827d14da264c0e780510a761adc0638db4809f0edc16d89cb07aa0fdc39d8701009e08545328df90a7e264a10ac0bb192d013e16d83b713960f541fb8739186a09f453689fd009e02e42a88215143a08643638d490c3e03a4238847f082e11345d98643183108566a58a6c82fb343c10a8120809f27f416d83b713960f541fb873b0e021ce461c827d01f6264c6fc8a650ba2287410c86c71566094c0be8a69128e013c1be8a488ba30edc1ea83f70e761c046fc8a6513fa074425d821c8a7f1544551427d946e297418989fd062606bc305830d05b6287410c825f1b821cec38f85f10ba209f44a380990c0a011c13d8777132614fc4c4883a850b0fb4142460b94ba0c4c0d7830d05b6370439c873b187230d438f89fd143a272c10c825f04f614ac0244477880a23e20dbcb8d170e06dc5974081810a020401242d185a22e1435e42d387761032107c0e9041e0b4a058c0e70161115e044812886531d7422b42d18ab60ca20a9c33102a6310a159cca305a109de1f682b303fa09dc09242978a761f1a0cdc3ed033509de0ce823e83ef039c2b581f684ab039c2b5847503ef120413b847c834308140d0819d047e3594238842504a905f6445855f146221a40fc81f702fa0a5a216c42d08e1105e1168d2f08ed09ee6f7841704f5180e39c80d8843b1c0410e81dc8757097c06c83ab1bdd180634f846683cb0b7c1dd81cf0e0208740f24165860a09940b245f19386296c524836714d10856071802481471be453c83a50316064410a80a31a1d0d9e1eb8366823f028c08f42cf877617c20b2c16507de0b3a2fec267004a038c15d426784ce343a106c20b041a1cba2fcc0c719b5059e2fc8167126517e617582e312090e36360838c891b157c0e8848d152d17362e68ae08bef2aac39c85f587a60b941fa45bd87ae1bfc38082a70b7917ce4e189028be334846fc45ef85be0c9402c45ed95da33aa2f5c9c311d117a617b8301110d178607381248bbb11a42f084608bb723f42ecc9430baf30dc49545d589ee155c1ee868f0306148c29b44d58a8616520c1ca8903061352080c70f0df604022e8c2dd1b7d0ca60c1868f0651173e1bd8a468b5b1bec2d645cd8e261f2c35e45cb81b2269a2e4c9f901b2286a2e3c2eb05d2238a2e2c5551105170e14e88ae8b83269417b89968b7f0bac4b143c3878625cc0a089868b6b1d344ca45b38aaa13dc1ae85748b63006452f401187da00420dfc181037d16b60c1810084af0fa412b44d58d1e13522d5c37b11a116a61bd897c882b0bcc20a45a78c3e38522d1caa114a50b3e07282cf14a9167e2dc895485930c34164459d938628fa2ccc5951379165e04081228b2b0f8c54a44e587be2a52062c26b073a153c0f784e501c203121a4c3bb0a8615641ea8349102516461ea83b9172905f60be80a10055163e1bd856e8b1b1c04143448d891a1d8a069c30b01a516060a18139005515f61b985768adf18cc18680e90ef101560d78d9a8053015401444e587d60c342728d81046a03121a4c3bb0692366a2aec95d059a25da2a9c3b912950a0e30f8282858b073c1628d588a7b1c04329453b87c21dfa298c21904f514a61e787730ca5142e21386fe8447185c11144e3888e138a27fce5b1495138e2b38c88810f10f404344af8aa614f20b4c4ff02d110760ad841c8693150c567429d853a0d2219ac2e906690a7607d829c84ef167c13b405185c6014224ec4f310d9125e3598af488cb0edc298444b8002027208bc063022d110e1ea882e85030f041404427986a08f220dc7870f260a9c6f844098a860eec4094407876e204a143c7c70e1a0a1a200ce5b147d07fe0bd81fe86c30bf41c4435d8f261d0c07740098de600220ffc6970c6105e609f87a682cf0b7c48540ef85ca0e2206cc3b9116502c607786950c0d02962b4829902ce02c405280d901fa07fa0b3c5690532059c0bc80fd01b20cca0b3c3cb02ce079a1a4c335141e0be44e7433585da0b844f8433398820e9404b429d860222e417a89d684ef334c12742699bb2078a043c5090bf6021c6d242618d3a1ab4275402984ca00a2115c23106c1069e1be8b4a834b188c5b541718c4621720b0c5db04c1) (q (ReplayFast.packedGroup 6 0x13a4026c739187230d402681f8889b374c565416782d211340b384a4889b15641e983a7089913a61e983fb077626520b3c34902cd09fe0ac815d14be13a400088b904fd0f2e2a08a66874f299c27c894884ff000418e8abd04fd05760ac801b02ba16b215bc3fb0e7230d43e7415d82ba156415b427f8ada0e9c363861482bb185c0a8850d0a7a09fc2868001079618340ae87390d0e30d43f543cb8c220004306873b0e022ce44ac81e31342027c456415d82a20f2c2a88cd502ba07bc05681eb017a364a30bc2eb07a615b4363861509d20b1c0bc85be8c2b0004589417991fa05e44ac46118a822702306c0d9134116b600d81590b5a26f2305c1510be3143429e45ad87be156454f80c703f21c4c3e587ce89d30cbc00f83a70b5a13a429c869510f914a64f9893514a614a44c24175890a05d215bc3df153e31d4063861f03f21c4461c87250e720ada29ec43d01122a7c23080e301ba14f22f3c5430a82262a2dfc95305a7155c16945b78ace353a2d6c01f1c1a31d2171c2e305d60b7c4cf42e393760b8c4cd45a38176115a0acc159140514fe11986ab0b6d14f6212802489b30bbc16b438d8e72391a0acc38302b10c6e2ac8c390af607e43db883b030a0c6a1aec5430a8225a20acca030702056218dc02f0055056648d801b06ba0e34550831b0216056218dc6ed134e156455082ed0aea0c6c3c9874307aa2a0c4ec431b85da28241f1859509f20c6c505435d80360d741c6c9a714220d244b7435d80360d7415a89a7071a13e450b438d8ab20ad417685750f261d0c5088361143d0d762b686ed068b170c1ae431b8ed6370c3d242ed8a82285a16ec4851429044e1dc82f70a82339203ac95b05ee25b200dc07500360e04501401b80ea006c5084075822616e403a41118a860442089c113070a01d603a801b144d06964bc8d6f13c5044e03a838d02261bb4491844b09ee069470b81711191069627b8a39090a0bb416e81a50a26307a16ecb5b0f4628e2089c0750036289c1c682dd081e248c2b583e90ada36ec10080ed063628e426c84f7022610f41a244d997e22fa424286431c2e217218dc9230ada144c2848b5b022617143c38c350f9e28e216ec6ab00ea0e3418d82dd17b1103e2b583c70e8a01146dd438d803601d4513838d003601d451383e90ad60dec100840f128a17ec1198df502162b12036c06d1ae10b7616e82e71161093e3c4849c8223121408840758706006c03a824f0b7201844c2424f803601d412742999b560dc2127c381126a0e044c28cd50532093c29e809c85330e044c2855119aa15b4363853d0226000414c8dc5063a170c66388d9163e006452884f918460f840ea8b6b0c3e052c26c453d8baa143a245c14b1b6d104e2a085a2849f0cbc14c8569049d0ffe2bc82bf890a26520f6c5511a760afc0f64255858e2962058ca89124901d603a854300360f840588381052a15b4728861f16d6042c08640b187c2150c2dc82550ada394430f8b6b09e202c4086425587c2155c2a1854d03ee394412a89fb0c3e02646ec83fe852b07542b5842b1ca106965878295192d01d603a81a507c2150c04e841316d6392c311868f06ee292a209c09d09ee22442a18411803225220d2c1690002150c0d28019082227fa0d2c3e111c613f40d2441187c235e437f8257986a10420b4c16914dd01d600d810b00ea02741f0854304ae2dac725868f0c3e104c2fd848b0622143a209c38113e5095e27b893504ae243203ac075013a15546f188991ade1e2446e853d112101d60ea856b085602742fd853f126a224436082e1082601d229fc55509ee17546b788d106f62362196c42b18e9014630f8e50803714fc028801b008e25e2028c01b0322006c028832d00c225ba196c051003616b42f3832d02b2039c2b584810c3e0f5c2a18b6a865b15342a1825501320f5c3db41598b7e13dc27c8a1282670cb40ac81331a35179e0ea80e70ad636dc30f842b0a860f5c2e8cde316d516fe48984f3122910ae31784970396033c2158db88b5b006c290c0e7153d129616f85be88fb0eec1fd873b0e02378c16b855513f212944a1443585be0bac4ff405187060142144c43500e50146290801b0a7e01841e988f30aae0754073856b090211f430f85e707ca01443e58289131914fe00d849f8776127a0c8c0e714f2062c0c8823f0575148600d80610a42006a24fc56b01ce120430f849e8a43039c6db861f1672127e2ab8dda88eb150c4bc43938d1e2a245c2849e8503150c337407584be0a0200dc01b00ea0e0c23a844b1196280c2aa83d307261bb44bc447580360e0c465801b0706280c1f98ce904821cec38089e31af214fa1c9c5430776121a03ac01b0726280c462847500ea112c50f896f05f60f5c1dd85430aaa32642798619161e285a23ac8c513b20bd41eb8d630e761c046bc84b112dd0e4e00d847508960e4c4658a3905d20f4c290853f86a625e2290c55505ae13cc30c8b0f145d11d623a8393119511de54488cc88eb0e4c23a8353003511d61f98ce904821cec38089791af2278a226cb3916b632621c9c38300350d7618e8a4e818704dc56e401b8186224400d80c31236248c1ae80190a8615044798adf12790d762ab840d07722432061c01b06ba232c50184850186112c2aa88851c061e1a061c0c311950d7600d835d118a) (ReplayFast.packedGroup 6 0xb1e4db85bf058d104e52c8187147d10061ea8e571052238a1aac9b51512271a1a1c49d13810cae52c831f986e28fa18dc54113ed0b1e4df84f313890a8e17b827e8417150c07f83d50636082c16a40a181fe150c1ea855905ee395c3d387390e7630e4380857b03f2393402b812d0142026c0a680d50dce1bc2144c2ef04ff155c1eb827e84d70ee41778ce484ab0e0c019423593aa00ac37141bd913a0f5454141798af215d424285e682ab150c4b240f5830e110a061ca89148500ce1bb80c300660cdc1d980f504ca0f2455240f580660cdc1d980c3060a15b41c086c701c216cc5ec80f502aa104c19b83b3006609941e480c3060a02ec2b1832f063d055617e894881eb23ec17e88f681870ddc07080330002030a070c03307920cdc1d982650b66038455283770896000427b81ab01ea06045d386ad174103d60198337076609941e480e1154a112c1bb85b30a010386019833707660e042b686c71a8615b41c086c70b6605e407084c1030206ac5d340e18066112c05d8c9701ea00cc19b83b3060a05e41c080e1069215b43638b5b17b2055417e805e82ab0d2430b40f5806602ec64b8033066e0ecc18283c904ca02ec15186130b9205e41c08447065e0a240de829302aa03d20dec447068613e413541798b661404019844b037a0cdc1d98033060a15b41c086c717b20bf40bc41bd870216cc4de40c38b66176a019c033018616cc47e83770bb1030e08580c28267140c53940e1812e12ac05c823901c2165a040c541127900ce0de84f9046a00cc55082550ab20f544fb83b906ee2e545214033846a06f427c84f709e2030c19b83b3167209542ac834907aa2e541638681026600cc040809c858f0ddc4bd425589f213dc2d982548103025c186808084ab270416389c6846b0e040de84f709f2095452941bd865606f41c08401154208d41bb8354846b0cdc1d981bd0656100425583d50ab215d440f8c331b9a1e4c34380c702f61d0c6f28239046a2a0c30d440186922ce46f5862c86870844200432b837a0e041a18aa1198e396c1954343870208440de83811cb6143a195c4ab02aa33541f18337076637343d2853702f6031c3438de5004a28fc11ac3eb046a0caa067c0cf0cc506f62d981bd154218442ab85b3070226f44d083d703970ee41778c98837b0e042d989bd12b213a42cd40db82d205d2061c0c307022a8427181bd039624f42a089431bc60ddc06d41cb89c6030c55081bd06ee01840e541bd837a030c1c08aa109c6378c1bb835509fe0d5472d8a3f0686290a0dec0c3070212ac0aa8aa109c6335419b83b306ee15640de8a5f149616444ff41bd837a025c01280e10b6d0d562ac8541198e27dc2c88a428397154c49e892b0a82321c36a868706a906f60de85410396290a0dec4fd086e0f8c0de8c8a89fb05fc72d86d5090a13f2271c5b3139a16cc47e80c30b660e045508611137a26844e082f7077213e42ab847d87ae3262061c0c31292030c1c08179132a0d2452f41798b662732061c3810b6605e427188fd126a23cc48683d505ee1e9c061847c89c705e41c085b3066e0ecc47e893511e603fc30a889082f314a40bc838107c6138c31789850c56263a317c5430692165452c4529870205e42d989c712b226f443587930e860d820bcc1790ab20e041f18529130a2ce45ca862d86ee25f2294c1790ab20e041a481690a5105e61c085b3137a268417b856d07ae1b1c0bc841f1381138e4fc89650a862a52241c7010f120f3c4e04413882624ba1a1c3d50ab215041e78a950f260d0c4f344478ada04342238a3d147615042ca444788ba396c38985410f962a2452640f58ab203d451d83cf09c61e1a07ac17f1b12187c223856701ea120a315ce4918760b32135ca3b039705fc0de8d8881b7072c1ea83db1249025e13580db0152025a040c081024e04a4070823e8c3727ac72d890c8c2f396c4be461581d22a7a306c169013912de0e68a9e85872a7c1618c74839b159c0e6446f8a9a12dc23784938926033a305cdf70f11172618282650792368a2d9c33704060eca2d6c54311e5154e4a48485112110b62a680e301ba08fc216802487670e041d9453d986e290a280c5d5136910de525848511a10ece1d98125086e30dc1bb892a886f0ecc00d88fc882730dc49243b3824a056400d83b307a6104c4458c390e7203ba209c3b308262a8427485b288270ecc30885c50f121e4c380874308261bb44e08db112b1104e30683b3937a13942098210875f13046f142b58d6e29420e5c5550aea37343c981870e86292c49282cd120505d6693809c82cf228c0ba8994824b0e0409281590aa614f452c809d02ce0ad4178898f06920eec4a183af0b7a016c0f18739013237ec2e441678ab2072c0b3432d87be008a0e5c07309622bdc6f188670b9101ce2a08a628067159c19784910a0215340198437019e01cc0e5878280d7159c19683b300d5154e00d853d138d115e05d831308ad14f6085812489d3150c4ac427f99320b5c2a9415d8a8615044a94125824a29ac092809d02b2006c4e38a5902ba059e1c1898f0692250a0aec2b50962298c6f181518a8205c2092c01b02b2057452f89cd04fe0544225860b058e2d6c0a880bb07a6059c27482db024a031c1d38c3282cf1564026415182ce054428685ad0a7a22e22d6c55907a6))) (q (ReplayFast.packedGroup 6 0xa244f040098ab215d43c987430f121c041ea8dcd186606c416684eb00ae09542ae8823185e22a4017812d029a0234004402381e213a407889cd004603443228e2a81a303c413f40238046150c29d40238af21e4c3a180f1098e137a003c00701e2294c01181d7137a294c2ac85750f121c0412a89851bf2289a050cc39186a012621489d4804713cc54f8a58800f05741ea80a10092150c1dd80070ac6023c06889d1004614bc19c873881a3023c154811309c5023e2a181471075001e024800705c6023c0e583bb0a860f542ac81d101b20b7c2de87390f4e078c61c8c35041a050c09c809b0af607e435c84cb01a2087c270408f811e06220e5c1d10bde044a0c4c11302db0df452141138776085c1058738811f0f5408940078092095451783bb0c760f542ac80fb011e13cc00380d905be097c39c8a8b0f4e122461c87650af607e437a805705aa1382003c08f09e60eec2a1863b0ab203ec0d88159061a164c2bb80070dfe078c04c8aea800f0eec61c820b000d023e1ea855909b101264b28b5b02da15642ba808f01aa0f542ac8c39186a15ec35c80490996159c4c3408f811e035639c80f8800f0f542ac857b000e07e2047c55902da18ec07d857709121d9437a849d03960ee41ea81b1187215ec0fc8057011e097c0e882d50e5e0c9c0c4408f80ae18ec07d84890eca1b9c1dc81b1000e035404782d483970f5412a897105ee30e461a81cb09e601242b3897285ef1ce45414113828e0bbc3d340a182ba044c05082f7063227da19cc3d50ab230e461a857b0fd61aec265861f159627d218cc3bb1bf21c0439d8d9a85ef06c40ae811305c6028420483bb07aa15640e880fb05ee0c6419c8a148633217c1dd854307aa156415480f90e721cec61c87010af607e40f0858103c50bde0ae811301420eec2a183d50ab2074407d82cd05ee1ce439d87a718721c040a181390af607e40f180990b5e00ac15480890632048a204c54307aa156407d8df9028e13cc37f87010f4e30e439d878905be0bdc2bd81f9042e15dc003c05709121d9437386f5000d028617182550142276c2798a9f13b902861dd8559036209542048a2d081a0282204c55905c60eec07d825509e612442068408892313cc12a8a9f146510261dd854307aa156416682f70e721cec3d38c390e0204ec0a2857b03f2078c0158a9f10790a261ea82550f261d0c1448d6285c70f542ac840885130bbc17e89e0822705744c6811309e62a7c4c7416d8f261d0c07c411381e21404089415d81e209540ae828902da073c1dd82e30aae0f5c248899d08da268c19cc0d905be097c39c873b0f4e1cbc61a871f06721aec2d3827a88db0c3431985fb011237a4333846d024512461eb85571bf213cc37f8c350d76187c56589c6851303c4144849082bb139c0ae456987ae1e9c0a389bf0b7e268a273c0f109ce05b44e083b71bf21c0439d852e82db254c279816c89cf0954171c9ab09e62a7c4d6415d81e2057428742a385c617020b6ca9f12a90576078815d09ce0a8c4ce816d1bf10a8e0ae84e70ad20a8c4df45699bf21c0439d80f88ac709544f1455384aa25e229dc0f112b114a6078850f84aa26c2281cdf914a514065ad84ea851303c40ae828914e61e2427ec7011bf22702144c0f10512252a275c3d50ab2101a273c94b0546255a26fc255135e0a8c4cc411384aa25dc4b8895d022625320e5c3d50ab209544b8895d0a82072a248c25502ba0a244cc422b8132128a0c7c5170a9a07542b481950922139c67e818f0d6a137a078c0f1045607542b584ad892e1296215847b88f60e3e1c78b0e888b357c00d436786ce23621c9c3bd0a5d0d9e27f88d0868b12142a183bb088903c61018191070a0d12075c20103fa14cc07880eb01ae37721a2c56d06890b161e982df05ad0ac61db836680ef003c0ad82b100ed08ae1a9822a84af0ba416b422b872608ac12b8a990406006c1df82c50aae12944f68a091af20f8428544a58aae0f5c14089d1084f109c12042c58456080c00d82571532073c1c98191117e22d446985ef06fa233212bc22b0726064412b8203094a0b1404e83e91b6627dc2ab8d791ade09b437f84f1186a2a242568a40858b006c1df8543141227b41f0825f058a0c941be8a3a894b080c00d822b039e0e4c0c888bf11be13f445a425784560e4c0c8809d04ae006c252828109fe138e1be89e4894b095c00d822b039e0e4c0c888bf116a0df4271425784560e4c12a82570502276c27f819313c9095e1c9819104aa231c27f8193119908ae1c9819112c2227c1158a9912fe0f5c53f82570e7108ae1c9855704aa25c44c384a512fe0fa410189690ad636cc100897b02f60c94347822a894b0e4c4c3825512e213fc1be897a872706442528557072637e437f8701186a1e2424e87ed09e2080c04e8a99032a10f411e84eb0d2e1142252cdb30a02129454c8984894b15040c88557094a15d43c38c35013a2a244be45018ad631142ab820300360f5c1db83f30322140c4af83fb0e7230d428083208a070f5c280809d1136155c10b8427884e1ce2280c5410aaa13cc20344ff951230c410b44ad8bf612b227ecdb309c7233414b84768957265424288a2894b13cc04e40b593da14ec51d4075894a01d2042c0b5010a0482223c787186a2a2449543938406006a0c3c1870725) (q (ReplayFast.packedGroup 6 0x15a40888158804706140e582db0a860eec1eb802307f504460888153024a127416388988147028c00241cb8b4600120dec2eb0fc104460888158801f003c0c44111822226bc16989a8832f192c5fd418d876e17d20c2c18508ae00120c2c3850309062624c8042830b061400280b7079a079c0a784b90bfa00120c2c985132a06141db81890ab20634206896e831b001418280e9011202ec0914189800a2564051c0e7014602cc15d4185870625e20bec0bb060a31320b6c2df075505961508944824b1304092415f878e07b20aec159140103860d880e082ab0cdc1d94153866e0492053c0a704cd05262a084fa80b30b7c02c411182ca006a082c4bb094503e61df8541028e03d62ac860b0ae903ce5118c37146900161c2800481af0df451f404d8c0218c2017c44904c100261a189c6800f08644d84005800a00244f94005800a042c0174005800a00bc1488007013a002401780f1000e013424e8a52809b236431d85570f0e1e2461c8c35137a074472286e313aa2a3c6a480c70192187c2e98055009a05a461c89d500d70df4209404d998e1d7c266804c80ab17fc31486d30f5d0136565809c805f002452f8055009a00bc0048557000a12142bc857709e2331c365815f142237743ef8af9161e0b6433f87b080ab013401780090f0e1e243938a5f186a352454785d3001230e437180cb0192275412a8a270c420ef442a837d147e104c19281850d1205a4286856704360cf46638a53091a0524194404d81e200244de402f8012001c46c4009801209540d7802f07aa013439c83f8809b0024035804d00aa00bc00380f30c1901ae07880070012013402a806b07aa09540d780d718720e5206bc559063615dc2ba8255035e2a6c1ea81f9018e04141fd8739186a035c4ec8049148a027206bc3d50ab209540d7831b090e27fa035c255133226741db8541093a155c1eb8487013a042c4cf4055801203c44d087930e86095402a404d8012001c45d4009800e035c04e80090ab20f54035804d1051035e004806b10521ce43a0873701ae03ce61c8ae1186a00140248589052203761be8a4a81af002403588290e821cdc24e873918722b840b640a981ea2342035c009000e01ac04e810b0802020e1b4873880d7001c12a88cb00af0df41b34009801203c402b81691381015e294800701e2027427f837d13690026004800700d60bd41dc810b0a82015a035c00901e2150422784851399015e04e855709e611f2004c0a9000f00141af839d14ee053c27680b91a1e020c0be400581e20014003800900ae26f42a180c713e601ac38686e280d71c046ac88d880af015c0048007000a037406b806b085a054c19540d7818e0954371870d0e02140c5134057800e297c0048007000a031c02b89f30222236202bc0f1000a001c004805701ad037607880071379035e12a89bd13e6031c08880d701d2236206bc559144e294c6fc86ff142230e468540d182b237e4504405781ba038c21680d70842145424a8c6e80132614003c009000e156402b8004800f03c44d080070012150c078825501f21cec38088a91ab203cc04c8c971155001e0048005000e156402bc0c707aa07e461c838c800f03c44d080f100120554068850f07ae001c27e805682a706340a9415580120eec00280f101d20a8c0aa899f132e0f4c15b41558a5203a42a180f10b961cec38088a91bf2026464b89c081a303a40024009800a031c12a80090a7615641ea81f918721ce4068889512ba05361db842e81a320a40de4009800a14ec2ac80c707aa07e461c873901d2259406c896e800b002400289f280eb1f1c3868789009215d2002c0f10012155c03a8543000a26f40688d591ade1bfc61c8c35153e012404e40d1800a002446c4075930a00260a6807501fe03c40028281114a0f5c07f825513320eec2a187a707f6051c39d8009133901d60a68543000a05542ac80d10aea13c415c807511bd05560788005115905364b2815d0a76055400282f510521ce461c8c350af6053402d87eb0ace02742658b5b0a2e2fd45e9865f161d053629d8005029a05520aec965000a055429d814d0a8220a439c8c390af61d0439b8c35132a26342c487eb0a2e05720a6c8290e7230e42bd8c3505ea0ee41ea8559193205343f5415d8996102c04e4155800a228a0a6c4cb064103463c987431c8d02a607888ac811b150c2bb87930e860e4a002c08d000a022412a85fb1bd2375c116843f0882320c119408d88da0012003c0f10112108428a85dd187a1e9c09b8b0f09263772002c0d10152001400384f10ada1b1c20f8a59063e02242108461011a325a068c007015203442a185590aea1e2438084bb04d104b61f1820d046903460028984815303c44de8005800a001c27880890842118464b8441015208fc24a80d082270edc20640758776110c26582b280af1cec2e5402f81e22682011c73b00131c042624005800e09542a6800500460f54004802f0a8601d44b6896312ee097c1dc8d630e761c7c10c827a805f001c002802300121564017857480130f5424d80090a8601d402b83b707f61ce461a8d4b12dd015e24d80090a86154a002c0070046015c00285431329001602b815507aa395c39c8c35012e352430f800508fe1454068cddd0882035a046c441032d015e2ac849b0aea0024017c4eb04aa) (ReplayFast.packedGroup 6 0x3360c3827f051230dc4308c390f0e0334435820b06f624aa066c27f0512022c0648187019a23cc27b8513161e325c5b8861919b10a26462818704fe055470b88911146232c272874d0b1a027213fc0c9011609f61d4800480eb156403a41878192060e0ab808a82cf060c468413184760272064c1310192285c0b3844b013a001413e416782b203e44b740c9819204c45ad855901160f7c4308c5b0e261f2c0b386bb0c3e061c0f28b5b075e316a0c3c98d01fe0e14529416789e6105a064c8c511ba04c41f1808b01920f8c2ac844b093a061c2798787054e2344451837b05ae2362098c08b0262059c10f8a170c76015404e827d8ab2246c0dec373079d059e045813107c6156443087130f961aec30f821f02aa059c0f28a2f0a7a06f41bd8a5282cf218461c8787093a105a098c08b07c62bdc064c0c90216237a064c00509b62a54448408b8192022c4e640c98262032404589a70866181458741318192022c3088019134d03561eb826681970edc12040c9915a022e12a80d50116287a02ac3e30ab207442a084f3091e14dc3d28b6b06961a2c064805481170354098808b013a05a42ac82ed090a15f2045c131090a0354400827d123607e4045848507c605642ac81d10aee12d428f8c8b0f0e1e2406580c90c4230e44ea84cd0ec611ac0b3896e84fb04c4242880107c603540ac855903a20bb42bb84b50a3e322c3c38789019603243108c3913aa13343b1846b02ce25bc13dc21f1235059e38083bf1ca616bc22c40d582621b2c0b383cb0c1a04c436581670a860f2c13b8559186e292c13d899512920dec06a427783f226520b3c13110c21b2c3868c5b04ee059c306827b89ee25220b3c1f914721c04082816684ef316c43087130f961b2c61c878707be156413b827b04fa0f3c11e8a6084fb08f44a0427b893a13dc49d4277800a112c24e8a66826304c446241f9907e0012098c8cb0262237c13b81f911c509de0b484da83f315641ef8ab10f961c4c0fc817109e2031c15c88de8263238c09886230f8e1f2c6c487010e6e060424e889111ba001441f8e17020a228a134c3b70265099e1db848684c30f544f1892307ee29fa129c8cb01fe25e2127c00f124508fe0708a26846b05a44c740f989e603e2105c20b11e5071e27b809113fe0bd41c4873d0df6071a116c4f7038d02a605488ac838f071c28983a0844b02ac002421f8dda001210dc701049d085e2f4888f05ea242a10ac16914b10836663883f0421082e49a889101fe23f20f7c00502a507b6225800483b72bbc45141bf89ee036a0b1c4f7037d052e0ed8e548157058c0a7841d0296005405541638972058c1d183cd03ce11541fe414b8ad6056c0a7841d02960cca0f2cc750139055e2fd828b0842144c0ab845f00d207ac64b40779aea08940ca807683c70e1448d41db99ce2e040f741d789421c0a0e5c701094506f61db8472830b0c1c3e1416d876e32b20b2cce7170207a2088c0e914890346068896681ab060450f8a5f147203541db813703be0a4c21a40d5905a297a062c01b076e1554011408d801e054c00fc0470b72001c2aa84c1001e24d44a485ad08ca0f5c27f840d1256246c72881a10c3e15342e84007803e001c07080c51a4e289c062801f000e023407084f70aaa26c40c08e490b2a36243878c390a46187c36d873909a62bdc21889e301b211fc0748158818b007c003808d01c226c426a8978811b001c222405189ee15542ba87930e862bbc2ca84c712a1001e02880d5011a349c05c801f0baa001c51f89bd07d606041f18a951b12331c30f80c51ab5001e00f805101aa0234126830d066e13dc56389a102ca001c177816c81ab03540288d270172007c0888a11137a0f8454a8c97198d044600f80d500a2154419b83b7158e131c4d3873b15ee1c7c4d082df04be001c13d40d5808e014600f8aef00a226142ea85a880a3007c5778555076e2b1c4ac802380a2376a00fc00f003e16e447e837b0bad007e00780331246003c49a80230222007c126830d0172003c01988fd121a03540c282190ae2094a0c2c16505de08640b6cc0d0d5a304206ac3b701a9007e007891b003e2bdc302890d043205b2088c023001e16b41db88fd11e6048c37f80b19bf2128c25d893c8137003c4794023808e008a046c30d01ca09f2011c00f0982023418680e514aa09dc011408d811a0c4c0de800f0066059410c8bc10cb23942046c185037a003c04688eb1222073c4e180b0811b06140de863b0aaa003c07d83d709fe17ac2a1808d0222036416287390e7630d40f284890fd61aec04d8767098618943988d848223130400789c3022106f6007890509fe17ca058c925052e02c20c2c0bb0bc105f6279817082a700cc4914125801e24d206ac0d5024702840994111922a244427f890e8147003c47e402382f6008a047c20311f9008e495835b1285003e1c2800502fa061401180a3000a115c053800f0a86284452f8e3b02e1008e011808f000a0c1407481850a860224091809911521bfc61a8b491ba61de2047c005014e008c051808f001e061417183d5022213cc0a98e3d037a28d2007c00f0be104460c283bb0ab2103450b408f800a115c0c282e314ce13cc04781531471028e10a80048047028c4de81850776028c00281cb060a0c4c16d81db07ae0fec3a087370046)))) (q (q (ReplayFast.packedGroup 6 0x131c4c14059801215ac0ea8059092e12940048059004602c404380fb02d2027427b8579090a006c72c8a4b14be0fb400881c680b3008c058808701f6041402c810d8b8a105a02cc0230012041457b855701620f3c043856b07c2006c292831b198e097c1de82e101b217bc3ef87391486376c02c8c350e460fb430f83230d7212042458687018e067414c41058046021c07d8009020a13c427b809d058231d454f87df087a1ad431c85e501da162a082c0230aae02c41e78087019f108c2bc40b1801215ac1f08557003607543c38793186a1d0c35d84c70c3e033c24b847b0161033e2ab83e10f0e30d435d861f0012006c01187930e86131c0d8856d18ea0434011800900361e4c3a184c70f161bec0438a53019705040e040b18f9e297a043c02307c2155c004801b010e103c2dc80b111be228c064c50b0e9902c60048023010e103c2dc81db0035021e058802307c2155c004801b0192021c72882950c3e0f943e387cb0f9a1c0439b87430e9a0f3c263897e810f032405880230362002400d833703b602740b481730352021c5c840c981620024023841700460024058804707c2155c00d84f702ae236426d84068163008c2ab8009003602c420785b90192237c0b480cb0e9a1bfc3808c350f121f3c26e40cb9c2e22840c1889e8193385c57784f702e22282058c02307c2155c004801b0162150c577874d006e1bfc3808c350f121f3c1e78a5702d22942058c0b10012008c1f085570036032472881f70c3e0f943e587cd0e6e1d0c1e784c7161e25fa064c89d02262282058c009008e155c00d88d90226238a011c009004607542b581050d8202c424b842b1a4617ec21f80ce8163041405880cb01f6002400d80c9082e016c49e40c98162032447941058162032c06485ad082103e60a888f28197008c00485b9112202c61c28023804603e408280090036032c39d8701019223cc2a180b0820b24d407cc023019203ec002844b0012155c00d80f9076e103406584ff0e761d043808737093a041430c837d161e290a082c0090036299c13b8543020903e607d80050896002400d80f90c32261402d8b0f14a503e6002820d0b61008e07c85570012006c49a83b7004622420a8cdf9127903e600780050896002402b801a8193002420780c8819b0dec22340c98012032407d83e10aae006c07c809d019a0edc21340f9801208942ab801b01f203341db840d02ae252207cc009044a032400d80cd076e09043a08737093a24f2066c22512690326004856b008e03241f48dbb040236a40768891031600941b180048193002402380c9089603c444840c98012006c04683671b66224204dc543006d016e10d8df88013016c4d3805b0012003c0aa89b1019a032404d805b02d2256457789c6819b0024007815500b626c4064805b001205a40668007138d03362ab80cd076e10344e640cd9a4e26f2064c09b00b600240078155019225644d8855709061d32064c09b00b6002400781551362349c1f085570c2226f403989c08137016c051800880b7016c0ac809b019a002402d809b01f203244b740f985da0f8c2ac896f02b2349c5088073142d026e02d800900eb003c48d405b8012003c0aa805b013601d407c8151000e07e41a480070e9a1bfc3808c39050e11742e78a5882a3001c0a840f98012016c04d8075001e055407c800f000e15640be8a35037a28ba0bec543077e1d3409e80f50e020a1c6f140f9800e003c0be407581f2061c03a8543001e05540ec8aa703f3358451a41d98dfe1c0461a82871a9629aa0c3c07502a3003c6b0894280eb150c007815509ca01d43808105124503e62a1800f02aa03e40be8151050e1c045538a2f030628e20bec943127a248c708828682a3150c1e181511452060c51941518a860efc3a680f50dfe13e461a8d4b14c103e62a1800f09ca054407c893c82a324840be891c8137016c004809b000e08d4007800711e615644c681bd131d026e02d800902a208d404d81811b12188c4ca4151813604964c68b5b0306265202dc0090116016a039c3b70535016e2ac83df001205440078155024a061c0398af70ace016c39c80d9098e278a039c009000e003c0aa8af7035e298c039829a830f003c0a88125000e250c57b8567121a016c3014125800e349c092806794b215642b38a5300b6019a0a8cd270ab2003c0aa8151030e07640fc820b1472003c0aa87cf0f961cdc1e78a2e84170f7c2ac83b71bb6370c63b41f983f228a45198541030507e62ac83b7081a106c1e78a6083b3156400789490226093a0c3cd27024a297c5298cc7030713e40b841259a4e04920a8c00f02a2060c2ca8ac7030215046c486231459060e0078183076e248a0c1c559081a24ec2a084f306590546260856d021a05442ca89910a821c4c3e582b482a324cc0a8892c81930024045c0b9192d002606489a7001205540c180c90116256447e89b115de105a004c0050002112c0c180c9011622b413e83e10aaa25640048e390f0e30d41aa837b04ae26f20c1c1830116105c064818703b2055426088fd1362378c4e08009028209620ecc0c903f2001400080090f0e30d41be8354830f22b4064c18704fe03240ac896f123603363a68aef0e020a1c50d40c9851203242ac808b07be218438987cb0d76187c066809d04762b2c63681d91919) (q (ReplayFast.packedGroup 6 0x6c0068019158e183200dc00d00320edc6cd85591bb6187c3a08737079e0f5463b80c7158e2b2c53140198012006c01a80190052003400d8d270012027472c803301a626d2019c37b0051006600c8029001a006c0e98073006608ec0ba403389ee00ca039c0190052006c0048067006a05d2033c0090c760aa402a837b0a79006600680291a4e006c00c8e590b55006e014800d00ce06fc0338029001a01d400d8a4b0baa036a00dc07500ce006c0148d27001a002403989cd00fa05a404e86511bc2058a03ac01b090a15e43c586fb005200342a88d3b026e0702033c01b001a06c403383a70052003427b81751a4e112c27c8009090a15444fb82c3153e0be458687df0399019e004820300ce273400d8067090a00342ab81491381019e00d8029001a00cc0ba80598aae00341b48787079e033a019c6510302040200dc0330052349c00680090036057c039809d1cb2234200dc0330052349c47188ad0dda00a469388bb001a05a404e88010ca206043868d89192e1c7c31f801a8093377c1a08dd48067002410180291a4e154400487df006605d425b8509087a14e41cc88ac806700a4693800d0066136c2ca40339a4e22b2014c02902ae00342ab8a5309f205041e7878b0df600cc0e088d880670024014800702222962014c0290ada1b1c21d40298052002401988d900422962019c029042a00a44de8067001900a60068e59147e00a404588d8805300a446c8009012e0394042819a8053294c00685410b31003610f8033124601241db80290aae087c00680fb125613fc1c8809c809300a4024821f001a03ec004893500b2016e01a809c80b3087c4958049001230dc06988fc805300a402c83d7009218ec2ab821f001a03ec00482a9121a29fc39c8c350d76187c6af8c7511fa027402a893d02ae012202cc21f06f624d2014c0090052012610f800d01f6016c0a986ed042e252410f803307ae01643a087370e7230d461c8557001a03ec00482670b1202040b4809d0092023a02dc6ed03de003410f805b090a252202dc21f0dda016c49a4073878e0c0a02dc21f121a0f1c2a88033029501666b1805b07f501061018008806f1ce43a080a1183500a61e681d3108618cc183826507d601040c282370052042414f400d806e003400780090c2a250a01bc00d001e023447e800d0172325c00680070aa2003c0198d27010224d455181af006e016202dc3b7120101661f1890704d6028439c8e57127500de24e81230f0d00364488009000a00344568011186e0e140b38009000a003400888d9076e15541be80a8804705a44a1401b8132105200cc0090c6631d446f4011800a003c22540098012004402d80190b72105a00cc05b002200240ea8019052a04c200cc05b00b2008c00c800900360d742ab809b1af611440828a11079e00dc4b4405b80b2008c08640598032002402d807300b216e4225816901e22452039c01903c6016c01180110012006403983a9019101ce004808d01a1016e00c800900b601642dc844b01e2246a02cc0230032002402c80fb0896032202cc01900ea016202dc0230012006400d896f00b6285a011c011001215ac0ea84ad0012008c2078011008e006400d82ed14220edc02f81328023002400c8557010e004403985b9016a03140b480d5089628644b5826d13a5035600480870022006406a40c58032002400d835d018a1e24380874d12dd031600c83cf05ba15da05ac00900e616e400880870aae006400d889715de1d3446f870102d21e241e788be80e7004404380190012006c039816901362bbc27b80b512da02444b3409b941625ac1eb809a816b006c5778897018a259a039c011010e155c00c800900360d7408980b5142a283c1eb80728227004400c835d010e155c004801b0226394430f84651bb62842089c8bd112e0f5c01b410d8032002406ac01b15de25ba008c087001215ac00d833703aa15b4023840f01aa04340b4809d1cb213dc3638011053a0c7458f8c23087212a45cb8c25067637b46084011801200640088a06821b0354004840f008e15b4086809d08960a7418e82c10d8e2c7a086c009010e103c2ab8019003613dc1768a1107ae101a06ac009008e034600c88c4810f006448d83850046021c00c80d112de0d1450f40d180322842064c0f111fe239c1408910816b00641ae85570012006c24285770f121c0406880b18aae0352043c01900ea231202cc01903da2222011c27b003300240ea856b003212b40118019010e03ec02c805f89ee105a02cc059004600242078b5b010e03ec1f08557003615d45b587890c3e1c043a681e51cb216a200cc08701f6008c00c816900be13dc04e405f810e017c0048059081e155c2ba85790a860afa02fc02300120164207801b0f0e1e2461a87010f9e16d200cc009004601642078087003602c45ad855702f213dc1e781b107c2006402f80c914c102c6004802300b2103c00d87890e021d340924059801215ac04380fb0046006c0ea8059016a125c0b4809d15de13dc058842b071e348a058c0b107fd02d6011808701f60164004801b016a2d6c08681058f121e4c38087430e9a131c4c240b58046021c07d805907c2155c004801b01620f3c0bc84f7013a112c6bd823d066a0c743e387cd15721d0c26380b481631e1c3c48793186a1c043a187cf0e9a) (ReplayFast.packedGroup 6 0x1d0c0c64009870a0022005c21913d1002601e800780022972002c8f90003095400280090b72002400380050002127c5134009800226c400580050c2a0022005c0070a86002c2ca80011469002e000824f000b155c0088005001a0004005800f1246017c0d2401180160004008800d001211d42258005124616542ea86191362288c1d880328023001c00680010022003c00c80ff050211144cc40198002289a002c385000a004600680010016002451382530c4e26c2006c0010012001c2a180110aae28e4465848504da278c410800c8023001c000800f14720d14513400f8002232a006c2031361001e000800b12f100060088001001a002400c800f0e9a1c0439d8111000e131c2c78a588033003c27b801b0e9a1c14390816914d62c3c64b8605013202ec20a89f8801f003c00d80230a86006c007801f003223f200dc00f001218546f1401180020034007800b11e613dc27c8011131d000600680010036155c0108029089602740858543006e13e43a687010f1215dc242816914cd00de486826d129100a601084f1098213dc6f18421005225242fd845f161e10fc307822908dd00a62a18557068a121449a80cd0aed008644884f709f202740b488dc80370004006800b11e613dc27c809d002305a44c64001870a003400d8021000a000400884f3000a0024014803709fe03fc1d48a43032638e201bc005075238ea014c011005213fc1a280dc8053150c008855514be12142bb8787186a2a2406b4021870a008200cc0a10032325a010c0570021006e0068021000a002c45183a9095626541c2801100160024232898500360f5c18083fb006e064c4ac4021802213cc002800b16b6227c010838512fd008600580090162262c18385fb0c3234aa00fc4f70119006637f822a801b0024006802900a2155c00c81cf0a860efc2ba87870f121c043a680410612007c1ee832516d61cbc30f825d02de028a00fc00f11ea007c01089268083155c2a185750f121c043a6800f009100660288029001a002c0048019008201542ea80590042256202cc00b0b3d015600585b9129d00660068029001e002c02c80550baa016c00c816916b50066006800f0aae006202dc00b131d0166005897c80a300a400680fb0016014402c805b16b625f42ea823480b703ec02880590016185a02cc0fb00a2003c02ac00b11e501462ac81d100120aa42a183bf01ea15d40a181390f0e1e2402881ca805300342ab80290a8615d400482a901f6073c2a183bf0f0e1e2438084a31ca6050c09c80510e9a003c47e801f0bbe250a028cc3902590106007800b0012239400f802111d900a61bd804102d200a400582f104d22602014c029001a01042a68009001601540d0800b09d2014202acac704221652014c00d001e002c2d680288083155c006800f00162d6c00cc269008215d2006c00d00aa155c00c85430aea1e24380874d0aae150c2ba8787186a22444958d6f1512112c48640498b4224d200cc019001a0154005800911e625f42ea844b013a25941de80490af200d42554049864a1e24393804880ab0e14008805511321e1c61a8a890b2628fa02ac3850022002c00dc98509fe25f2006c37b06fa00342d085430aae15d43c487010e9a24d2006c37d0016119400c8009003601541eb8269001a16b44ca8d5f02d2256456382f080ab002c4c2400d890a00342bc402984d223aa00dc00b1c2e09a444e401980162d6c00d85570aea1e1c3c48c350e0200a400c8df9018500a6005801b12fa26340058b5b0aae15d43c38c3515120044014404180160414475401b80162d6c2ab85750f121c0400d874d01f2002c5ad801b077e0de4099800b16b6155c2ba87890e02140c00dc00b00362632019c1d507d609941e2879f076a030405783310256024c012401b8036002c5ad85570aea00a63c586fb0f121c0407c80cb1145006e0058b5b04d2002c1bc89848033112c008800b0a8615d43c487010e9a394c6fc81a91ade241a006c3011921002e005808b0031002e00c800b001a0384004801b09ee13e430a8a288037003400d80e1001600a400c8d270dda33a409940298a8228ba00dc0191a4e00a200cc0410016003407089b1001a06c402a80330032002400d800b01c209340e9823b04c2027202ac0330036002c00680e103a6289c11d837b01e500ce00c8009001a006c126800b01c200cc02a89ab1332155c1eb854109f20ee40b54055801a03840058a2f0032002400d863b0552015402d4033801a002c07089b100360064004802900ce016a014c00b047e003200dc01b001600340708019147226c4242880102d228d200dc019001600340708a39136228bc24284f91002016451a40198016003407088ca801700640ab800a803300240058d5f0065002e005808b001605a4005801b001a0064004809d09ee131c72c873d0e821bec39b8885086e0fac014822d001900a64e680911159002e00c83b7001200a42ab8ddb0c3e090c00c8557001a0edc6ed861f005203840d8800900660fbc07281fd06be29dc097839d00160dac0d64033801a155c00c84c70e821cdc1e7801b138100a600c83b70aae376c30f8c75001a155c00c84c70e821cdc1e78739186a006c004809d1cb222140198423005100ce23b8485148100a6455820501ee1f7c08a401b805202e464b801a8053))) (q (q (ReplayFast.packedGroup 6 0x3c008837d00b2053439c8c3905f60edc07d81df13aa07fc04e402d801e004200dc10b0035009e1eb83e100a1006e00d840f012e01a200dc08700ce009c03480a9005a012400d8059002204f40b489b2805b009c033802d00d20b9c02140678036080c024808900de0574033816907a6100c0354089877e01a4101801b02d2016403b8007008604f4044402780d2009c04f8020804f0084034802705f2006c0b4805900ee29d438286ef153e031c03e810e812704fc0354027803601641e080690092024c0138a39027a0774380873b0b4a02ca049c0690092357c008804305c2357c1e0813d03ba1c14390804304be14c2034c5210019012600c80690032012c02080490032039c29380738ade010a024c019014a16e407d807307ae006c0258041010e016401082df00920a5403b40898a8a24dc120401b832a006c318408586b236340b6401b8d3a14342c18d75018e1a1c1c1837d1aae2a6400d800680e700a40424069814e039c00186f914f20e940cf81a301fa088408f404b840616e431d804b0162293a025c0030c76012a02fc1811b11000e034800306ee013a001c61d0126017c05e830504c61bb405d809500be022418782db009e0f24043807313f61534147800308e212cc253834d075a1abc3568ccb01462f02039c073000e0eec1fa873b0e0236c403b40bd8d5a20d204ac305138629e469e8313061e0254034c51900bf1ed402f8313060a0c3c03489c3169e0252034c30500860c3c003805f023a046c0278069012602f40778739186a046c01180c11ba611fa060c43d00e901a61e480a71546079c11c80690e0d02f604383bb151a008a049c08900b1017e182805f009e160c355846908ce1b94304853e80bf1ed40448313060a0c3c02f828d0232024c4e18263012b1b1c0488bcc81270ddc13182330d3e181c083809517362cc41228b9880bf048402f80bd068e14fa02fc0bd06ee1b1c02f408b836e022c0d981b91741022e59d81b51661017e5c88b4317ea2f340dc808b0462017a044c38301260094044803d193614b420c8582817b182463f8466812714740124073812601441ef807281730f4421740b587ae17b2059c0410d86297a02bc2fd05e6015a058c00705d6010a057c3d517062b9a055c04306160c24202809a81530c442028026814706ac04a8ba3048e2e6a050c08707760f4468880228137009c0064025804a0e0c01e4025804a0e0c02740258112049c09480b3014e038c0c48024800300044c4404f8002013a04bc001099d02560008674804f0004013409380023172048c0011b31023e0008908811b000443b408b8002245a043c0011325021600088d481030004510407f8002292203dc001127101de0008a6480eb00045344073800226e2037c001123d01ae0008a2a80cf0004512405f800224a202dc00111dd0166000894680af00044f74055800225d2028c001141900fe2af83d502fe37ac64a838b18cd00a60008a5d005200fc283402994b2000402b8a5f14ba01544de80510f961adc6a48029142101560008055126a015c52f8a5d0aca2e4c66e8a1114a6188c168859c80ab000452e851b0a92015201fc0010a5a297401f850510a233c406380e702f61a1c0fd89bc80af00046708a5c80ab000464d8a5c80a31c4c028865112690146000805114a6123c52e87710e26156c02a81f5018e0df451f868f09ae10c43c74055898201aa028c0010a222972024c3bb1a4236c2021c001143901060008a6c807b000403d8a690322272c1be8037800228dc3fd8a488053187c68c401f8002238400ec01500120274286801f000d005601e8009013a143403b801500120274000802105ea0f5c267801d0a1a008c1fa873918722754371817b018e00a45d88a1c805318cc21e826e804700044e54021800227f200bc0170002312200ec00113bd005e00088d5116e0b7c4604015870a002404e850d097200742b0854b00fe15fc00a801704f10076000801d00120274010800d099e0c1c109869d0d3e1992010c009013a007425c8843155a02f41a88024803b02ac00e401f8ac2114a00ec009013a00a434b83f1006e084c25c83cd0a1a074c00f801d0332008200ec01d012a008a00fc009013a00a425c83cd0a6a02f41b6801f07fa14b4021401f803e072471340378012027401480330a9614342b3869d0afd00ce00084cf001900a6004809d0a1a0f3403780290ae609d40f381c509dd00a6004809d097214341e68535017a36b427783fd0892007a011cccd054a0582010c851087a369465885468037000400d8a1c803f056c0a784ae8037000451b8a49076e17da004c0091aaa0062004c03d000228dc000800906fa29243fd8e2880130d4c00d8d55001213041be80f31361006e0048011003300041554011800228da007c00103e50026004800f0022304c125854b04e213445038a110b860ac2008c001143a003e004800f0a3a34c2007c001001e002400882e91b660ac4524401180020e1452e400f918a0024006854b04e2003c0068009182623442e382b0801f0024006824b11b1003600088e0801700040054009801a0cfc0008a1d00120cfc0064009800200241e988e1139632f461c873902990036000800d007a2872006c00907ae0edc007855b15362734311800d0d75003e00488ad11c6188c6a4800d8f9a) (ReplayFast.packedGroup 6 0x13c0044013800200340018bd88013001c000800d0052008c1eb81d10abe0024008808f0026005403f83250ff637ac03a8059004a008472b82cb0e72010c61a80e90899004e1be800f80b2003c000800900220034014800700460f5c0418584801f00040048011001a00a40478007011900261bb800907060162004c015000201fc00380230abe0034014800300e6014c01f8d89016208bc1414007800200ac00640018012013c00380090c7600541be834f00b200d40004009801201641c28096800300040114009812e003c01680fb001202740118e590003000403f400f86f603ec004809d186e01fa004c01b0046025c1bd8097001e06c4004816900b9002607d809b00821b2c05581b1078e002417f8b371b420194017400981f6004c004807d0109004e2848a9f18c202b41e387450412004c03c843d009900061bd80331abe00740108001001a009c003801914fe1cec00b80110086025400f8086800300cc14a8000803b00cc00083ed0c3215ac3c8820101da05dc11340018002007401940019b66006c00e8041009600642078001010a027403b840f0082012c043800d005a0efc60484f503ad007604880fb06f60064008801d00b201dc01e8039001a050402280871bf235ec381809d0df6014200ec63b002a006403b8011008e0064006801d010e009c0068067059e001a023c1930071011600f8039801a008c31d80490029007e3ec801f00c2006200fc04700be1f6400f840f070e0fb401c855101260dbc55a80451a660ff405f839b044e0a1404585330d4204d41b8806d03d501163ec801f081e0e1c1f6803901260dbc006804503fa2cb405f8cce808b016c212804480b71f6400f840f070e0fb401c80930aa21bb40b284690d5a026c02d8317057a08ca01cc7d9001a00e4699806f00c612fa02fc6ed081e1f64006806900bd007e20780df003d024e35585fb0135023e1db80068073045c01c858703f901be62081fd0a5607a40e18b2c805707c44e1802a80bf103c006805f0aa2023c0b2806f043238bc5d6405780ae0102001c0030a321ed4001409193860032046c023151a01d2044c04b00e7008c0bf807e80bb0164008807700fe021c1df805d181201d437f8c3904b601ca042ccd100b101a610182fb055d019e1c2837d000e0c0400a40098012027202fc00f0039013e31d837b002900ae03480148007013c033837f009e019c044802300be12c40438545000600841e080fb05b600a45b780850e76010c380830d03c222a409d814500822dbc39c8c39011a00ac4ea408980960dd400a40858006008402780670962021c02f85450052036439d8701115202641e082db010a01d405780c70576019a042c0290006008404180d880cf013c02c808500c200a402c805f05b6019c04340858006008402f80ab062a349c02080870096151409f80231c621bfc61a8d4a80cf302c6d8405f809e0e0402f80770036008c16d839f0e720e24003405f809e021403380ab009e0214020804b070601d401180590c46017a033c38300cd0216027800301f60b6c18a830d007a02144e1807b07062ce401383fb0e7230e403a80230ca20162042c04f154201da040c45b0979007607d801c80f700a446c402b8f2a00ac6fe406780ce016202dc46308f219a202ac63b0d8d00f631d8014806f132460e40018002016c037814700f50006000809300a900d61f980fb0092028a005c00b0101005601b8059007a0104042838500fe022400780fb000e005417d80a1006a01d2044c00f002203ec1ee8385000e005417d83b70172021c39c82cf0e5601dc0c78075188e05ec0444085807a00dc02c804301220e14173807f07b2003c008832501f6001c00a83b7010e0b3c05c808500ee1ce428b8c390e560d5c0bd809f1762008a04fc68715fa1a3c03a403d806e01641c1809f001a00dc020803d00b201d42b78007009e010c012802105be02440d38bc2807b003401b8059098200f204fc037070a0162039c01b004500de0398037004601fc003801b00ea156c3478e0b071602d2039c03700fe008c2dc80190022396400d8074806f010401b807f00e6003400780110ff601d401a807f02fe0f6c039800d001e0044192825b0e1e1cb4048835680e701fc1c08011064a05fc1ed825b0e1e1cb41ab80910e520b24043403780e60104051803700fe05fc01483d104b61c3c61c872d0e72027c1fa838b07760ee41b28357010e008403a822f016e000c1978223041e024204fc029013e0bbc010409f805201fc16d82e500861a3432d861f020617341978074806f028c0148011076e01fc192817f07a207442af825b006e1c343878c3900ea1c9c1cb872d0e720d5c5b7809f049206ea04fc137027a050404380770a9e30fc128867704e60082039c09f00e6028e03f8007003200441db8dea80e7027c020802900fe05fc2af803f1b12014c1568072813f1b040204095839e0edc04f821c8113145c1f780ea80d72fbc0cb8bd880d3012c0114067800e019c03a80410066008c1ea806880670104025803280d3222c61c873906c1019e003801b0046010403387950085019e003801b0046010417e8097001a157c1c480530e7201fc5a4800700420ee402082fd0066012c0118b6f0e721c8c0ef807507aa31d430a8a9f0c3e17e4021405189ea0702024c00707ae)) (q (ReplayFast.packedGroup 3 0x3c000800d01d20014001801300120e044a287790c6e049c40b8ca68027001400a804100020034001837b002e01aa007c00f000201ec00581b106f6006a007c3f30011002e0058058800b00241bd80050bc63414038800b002a0104000800d00b21aac0448ba680170e140044005802a002c00786ab0009003e1c0800b801600040068025001d002e355801916f600040068003003e2eb434f801d00260e1435386af06f60e0402e800b010200ec01b401f802a01041798020803b00040098d270019004e00a80570d8e004a00dc0150082001c011805900e616ec0214019800200340018030802f005402a8040802b) (ReplayFast.packedGroup 1 0xc3da800080071464000c00700460024000800d001e0dec1f38013000a002c001801100fe081c192822f127d004e1c08008800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23860 : (runProg 6 (evenMask 217) (s23860,get4 s23860 0) p23860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h63 h64 h80 h84 h92 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u102 (R u100 Z2057 100) 102) 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s23860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4176,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),Z5516,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u92 Z1637 92),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u100 Z174 100),(R (R Z4715 u62 62) u126 126),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1119,Z6008,Z1119,Z1119⟩,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R u124 Z2988 124)⟩,⟨⟨Z357,Z4953,Z357,Z357⟩,⟨Z1221,Z6432,Z1221,Z1221⟩,(R u124 Z2271 124),Z3452⟩,⟨⟨Z519,Z5142,Z519,Z519⟩,⟨(R u124 (R u92 Z1452 92) 124),Z7090,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,(R (R Z2485 u80 80) u104 104),Z3739⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4314,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,Z5593,Z926,Z926⟩,⟨(R u102 (R u100 Z1749 100) 102),(R (R Z7666 u64 64) u104 104),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,(R u63 Z2789 63)⟩,⟨⟨Z264,Z4764,Z264,Z264⟩,⟨Z1144,Z6198,Z1144,Z1144⟩,Z2152,(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4987,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1253 u84 84),Z6544,(R Z1253 u84 84),(R Z1253 u84 84)⟩,(R u45 Z2297 45),Z3531⟩,⟨⟨Z555,(R (R Z5220 u62 62) u126 126),Z555,Z555⟩,⟨(R u93 Z1488 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2516 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4463 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z988,Z5689,Z988,Z988⟩,(R u103 (R u100 Z1798 100) 103),Z2844⟩,⟨⟨(R u102 Z292 102),Z4821,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1183,(R (R Z6310 u16 16) u80 80),Z1183,Z1183⟩,Z2189,(R u124 Z3308 124)⟩,⟨⟨Z475,Z5043,Z475,Z475⟩,⟨(R Z1330 u28 28),(R (R Z6791 u16 16) u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u45 Z2330 45),Z3618⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5296 u62 62) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1508 29),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2555 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4660,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1051 29),Z5839,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R (R u100 Z1866 100) u104 104),Z2884⟩,⟨⟨Z332,(R (R Z4896 u62 62) u126 126),Z332,Z332⟩,⟨Z1204,Z6366,Z1204,Z1204⟩,Z2232,Z3351⟩,⟨⟨Z499,Z5095,Z499,Z499⟩,⟨Z1386,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1386,Z1386⟩,(R u109 Z2409 109),Z3668⟩,⟨⟨(R Z694 u16 16),Z5439,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2604 113),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4194,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7489,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2757 u38 38)⟩,⟨⟨(R u100 Z185 100),Z4737,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1128,Z6046,Z1128,Z1128⟩,(R (R (R Z2053 u36 36) u38 38) u39 39),(R u63 Z3012 63)⟩,⟨⟨Z366,Z4961,Z366,Z366⟩,⟨Z1235,Z6454,Z1235,Z1235⟩,(R u124 (R u100 Z2276 100) 124),Z3458⟩,⟨⟨Z536,Z5173,Z536,Z536⟩,⟨(R u29 Z1468 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2491 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4326,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z932 u84 84),Z5632,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1754 100),(R Z7781 u64 64),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u102 Z277 102),Z4773,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1148,Z6246,Z1148,Z1148⟩,Z2165,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4997,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u29 Z1267 29),Z6680,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R (R u45 Z2312 45) u61 61),Z3566⟩,⟨⟨Z560,Z5236,Z560,Z560⟩,⟨(R u93 Z1493 93),(R Z7342 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2520 113),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4506 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z995 20),(R (R Z5700 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,(R u103 Z1809 103),Z2853⟩,⟨⟨Z302,Z4834,Z302,Z302⟩,⟨Z1192,(R (R Z6321 u16 16) u80 80),Z1192,Z1192⟩,Z2198,Z3317⟩,⟨⟨Z479,(R (R Z5052 u62 62) u126 126),Z479,Z479⟩,⟨(R u92 Z1348 92),Z6823,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u109 (R u102 Z2357 102) 109),Z3633⟩,⟨⟨(R u92 Z605 92),Z5303,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u93 Z1531 93),(R (R Z7419 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2575,Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4673,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R u100 Z1870 100) u104 104),(R Z2891 u104 104)⟩,⟨⟨(R u103 Z336 103),Z4909,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1209,Z6394,Z1209,Z1209⟩,Z2238,Z3385⟩,⟨⟨Z503,Z5108,Z503,Z503⟩,⟨(R u92 Z1391 92),Z7054,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u109 Z2421 109),Z3691⟩,⟨⟨(R Z719 u80 80),Z5449,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2614 113),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5540 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7511 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2764⟩,⟨⟨(R u1 Z207 1),(R (R Z4749 u62 62) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1135,(R (R Z6110 u16 16) u80 80),Z1135,Z1135⟩,(R u109 Z2110 109),(R Z3023 u60 60)⟩,⟨⟨(R Z377 u16 16),Z4968,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1242,Z6468,Z1242,Z1242⟩,(R u124 Z2280 124),Z3464⟩,⟨⟨Z543,Z5183,Z543,Z543⟩,⟨(R u29 Z1473 29),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2507 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4362 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z941 20),Z5638,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1765,Z2820⟩,⟨⟨Z284,Z4800,Z284,Z284⟩,⟨Z1167,(R (R Z6294 u16 16) u80 80),Z1167,Z1167⟩,Z2175,(R u124 Z3099 124)⟩,⟨⟨(R u65 Z441 65),Z5007,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2317 109),Z3591⟩,⟨⟨Z565,(R (R Z5245 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1497 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2525 49),Z3826⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4532,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1002 20),Z5734,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u100 Z1852 100),Z2868⟩,⟨⟨Z317,(R (R Z4847 u62 62) u126 126),Z317,Z317⟩,⟨Z1196,(R (R Z6334 u16 16) u80 80),Z1196,Z1196⟩,Z2210,Z3321⟩,⟨⟨Z488,Z5062,Z488,Z488⟩,⟨Z1375,Z6903,Z1375,Z1375⟩,(R u109 (R u102 Z2364 102) 109),Z3642⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5424,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z7425 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2579 49),Z3980⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4686 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R (R Z5972 u16 16) u80 80),Z1095,Z1095⟩,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R u113 Z2934 113)⟩,⟨⟨Z343,Z4917,Z343,Z343⟩,⟨(R u20 Z1213 20),Z6410,(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2242,Z3412⟩,⟨⟨Z507,Z5120,Z507,Z507⟩,⟨Z1412,(R (R Z7075 u16 16) u80 80),Z1412,Z1412⟩,Z2446,Z3719⟩,⟨⟨Z724,Z5460,Z724,Z724⟩,⟨(R Z1604 u127 127),(R (R Z7468 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2649 u36 36) u60 60),(R (R Z4116 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4240,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z894 20),Z5573,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7556 u64 64),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u102 Z2776 102)⟩,⟨⟨Z247,Z4755,Z247,Z247⟩,⟨Z1139,Z6182,Z1139,Z1139⟩,(R u109 Z2122 109),(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨Z382,Z4975,Z382,Z382⟩,⟨(R Z1249 u84 84),Z6480,(R Z1249 u84 84),(R Z1249 u84 84)⟩,(R u124 (R u100 Z2285 100) 124),Z3505⟩,⟨⟨Z547,Z5209,Z547,Z547⟩,⟨(R u93 Z1484 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2512 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4414 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z983 u84 84),(R (R Z5648 u62 62) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,(R Z1789 u36 36),(R Z2835 u127 127)⟩,⟨⟨(R u102 Z288 102),Z4809,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1175,(R (R Z6301 u16 16) u80 80),Z1175,Z1175⟩,Z2184,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z465,Z5037,Z465,Z465⟩,⟨Z1315,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1315,Z1315⟩,(R u109 Z2323 109),Z3614⟩,⟨⟨Z580,Z5263,Z580,Z580⟩,⟨(R u29 Z1502 29),(R (R Z7406 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2530 49),Z3855⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4547 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u20 Z1011 20) u28 28),(R (R Z5741 u62 62) u126 126),(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,(R u100 Z1859 100),Z2875⟩,⟨⟨Z328,(R (R Z4857 u62 62) u126 126),Z328,Z328⟩,⟨Z1200,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1200,Z1200⟩,Z2217,Z3327⟩,⟨⟨Z495,(R (R Z5071 u62 62) u126 126),Z495,Z495⟩,⟨(R Z1382 u28 28),(R (R Z6937 u16 16) u80 80),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u45 Z2386 45),Z3649⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5429 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2589 49),Z4028⟩⟩,⟨⟨⟨Z141,(R (R Z4702 u62 62) u126 126),Z141,Z141⟩,⟨Z1114,Z5984,Z1114,Z1114⟩,(R u103 Z2022 103),(R Z2970 u60 60)⟩,⟨⟨Z347,Z4932,Z347,Z347⟩,⟨Z1217,Z6422,Z1217,Z1217⟩,Z2255,Z3430⟩,⟨⟨Z511,(R (R Z5125 u62 62) u126 126),Z511,Z511⟩,⟨(R u92 Z1445 92),Z7085,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R (R Z2460 u16 16) u64 64),Z3732⟩,⟨⟨(R Z748 u16 16),(R (R Z5497 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z7477 u16 16) u80 80),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u124 (R u100 Z2668 100) 124),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4182 u62 62) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z774 u80 80),(R (R Z5519 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u92 Z1643 92),(R (R Z7486 u16 16) u80 80),(R u92 Z1643 92),(R u92 Z1643 92)⟩,(R Z2731 u101 101)⟩,⟨⟨(R u100 Z176 100),(R (R Z4716 u62 62) u126 126),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1121,Z6012,Z1121,Z1121⟩,(R u103 (R Z2029 u101 101) 103),Z2992⟩,⟨⟨Z360,Z4954,Z360,Z360⟩,⟨Z1229,Z6436,Z1229,Z1229⟩,Z2272,Z3454⟩,⟨⟨Z522,Z5144,Z522,Z522⟩,⟨(R u124 (R u92 Z1455 92) 124),Z7093,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R (R Z2486 u80 80) u104 104),Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,(R (R Z5596 u62 62) u126 126),Z927,Z927⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z7672 u64 64),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u63 Z2796 63)⟩,⟨⟨(R Z270 u38 38),(R (R Z4766 u62 62) u126 126),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1145,(R (R Z6234 u16 16) u80 80),Z1145,Z1145⟩,Z2156,(R u124 Z3089 124)⟩,⟨⟨(R Z402 u104 104),(R (R Z4989 u62 62) u126 126),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1254,Z6580,Z1254,Z1254⟩,(R u45 Z2298 45),Z3536⟩,⟨⟨Z556,Z5228,Z556,Z556⟩,⟨(R u93 Z1489 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2517 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4464 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z990 20),(R (R Z5691 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u100 Z1799 100),Z2846⟩,⟨⟨(R u102 Z293 102),Z4822,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1184,(R (R Z6313 u16 16) u80 80),Z1184,Z1184⟩,Z2192,(R u124 Z3309 124)⟩,⟨⟨Z476,(R (R Z5045 u62 62) u126 126),Z476,Z476⟩,⟨(R u92 Z1335 92),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u45 Z2333 45),Z3619⟩,⟨⟨Z593,Z5298,Z593,Z593⟩,⟨(R u93 Z1527 93),(R (R Z7411 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2556 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4666 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1057 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R (R u100 Z1867 100) u104 104),(R Z2887 u104 104)⟩,⟨⟨(R u103 Z333 103),(R (R Z4899 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1205,Z6368,Z1205,Z1205⟩,Z2235,Z3359⟩,⟨⟨Z500,Z5098,Z500,Z500⟩,⟨(R u92 Z1388 92),Z6949,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u109 (R u103 Z2410 103) 109),Z3670⟩,⟨⟨(R Z695 u16 16),(R (R Z5441 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7454 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2605 113),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4198,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5536,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7503,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2758 u38 38) u62 62)⟩,⟨⟨(R Z188 u84 84),Z4738,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1132,Z6052,Z1132,Z1132⟩,(R (R Z2055 u36 36) u39 39),(R u63 Z3016 63)⟩,⟨⟨Z369,Z4962,Z369,Z369⟩,⟨Z1236,Z6460,Z1236,Z1236⟩,(R u100 Z2277 100),Z3460⟩,⟨⟨Z539,Z5174,Z539,Z539⟩,⟨(R u29 Z1469 29),(R (R Z7190 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2492 49),Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4327,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z933 u84 84),Z5633,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u102 Z1755 102),(R u103 Z2816 103)⟩,⟨⟨Z281,Z4777,Z281,Z281⟩,⟨Z1154,Z6258,Z1154,Z1154⟩,Z2166,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z406,(R (R Z5000 u62 62) u126 126),Z406,Z406⟩,⟨(R u93 Z1281 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2313 109),Z3572⟩,⟨⟨Z561,Z5240,Z561,Z561⟩,⟨(R u93 Z1494 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2521 113),Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4507 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z996 20),(R (R Z5703 u62 62) u126 126),(R u20 Z996 20),(R u20 Z996 20)⟩,(R u100 Z1846 100),Z2859⟩,⟨⟨Z305,(R (R Z4836 u62 62) u126 126),Z305,Z305⟩,⟨Z1193,(R (R Z6322 u16 16) u80 80),Z1193,Z1193⟩,Z2199,Z3318⟩,⟨⟨Z481,Z5058,Z481,Z481⟩,⟨(R u92 Z1349 92),(R Z6828 u64 64),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u109 Z2359 109),Z3635⟩,⟨⟨(R u92 Z611 92),(R (R Z5305 u62 62) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u93 Z1532 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2576 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4675,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R (R Z5858 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R Z1894 u38 38) u39 39),(R Z2892 u104 104)⟩,⟨⟨Z340,Z4910,Z340,Z340⟩,⟨Z1210,(R Z6400 u64 64),Z1210,Z1210⟩,Z2239,Z3392⟩,⟨⟨Z504,Z5109,Z504,Z504⟩,⟨(R u92 Z1394 92),(R (R Z7068 u16 16) u80 80),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u109 (R u103 Z2423 103) 109),Z3708⟩,⟨⟨(R Z720 u80 80),(R (R Z5452 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2616 113),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4212,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5566,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7526,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u102 Z2770 102)⟩,⟨⟨(R u65 Z221 65),Z4751,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1136,(R (R Z6112 u16 16) u80 80),Z1136,Z1136⟩,(R u109 Z2115 109),(R u124 Z3028 124)⟩,⟨⟨(R Z378 u16 16),Z4972,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1243,Z6470,Z1243,Z1243⟩,(R u124 (R u100 Z2282 100) 124),Z3465⟩,⟨⟨Z544,(R (R Z5185 u62 62) u126 126),Z544,Z544⟩,⟨(R u29 Z1475 29),Z7205,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2509 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4363 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z962,Z5639,Z962,Z962⟩,(R (R Z1786 u36 36) u39 39),(R u103 Z2823 103)⟩,⟨⟨Z285,Z4802,Z285,Z285⟩,⟨Z1169,(R (R Z6296 u16 16) u80 80),Z1169,Z1169⟩,Z2177,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z447 65),Z5008,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2318 109),Z3595⟩,⟨⟨Z567,Z5253,Z567,Z567⟩,⟨(R u93 Z1498 93),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2526 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4539,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1005 20),(R (R Z5736 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u100 Z1853 100),Z2870⟩,⟨⟨(R Z322 u39 39),Z4852,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1197,(R (R Z6336 u16 16) u80 80),Z1197,Z1197⟩,Z2211,Z3323⟩,⟨⟨Z489,Z5066,Z489,Z489⟩,⟨Z1376,(R (R Z6932 u16 16) u80 80),Z1376,Z1376⟩,Z2382,Z3644⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5425,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z7427 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2586 49),Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4687 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,Z5974,Z1096,Z1096⟩,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R u113 Z2939 113)⟩,⟨⟨(R u103 Z344 103),(R (R Z4919 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u20 Z1214 20),Z6414,(R u20 Z1214 20),(R u20 Z1214 20)⟩,Z2243,Z3417⟩,⟨⟨Z508,Z5121,Z508,Z508⟩,⟨(R u92 Z1440 92),(R (R Z7080 u16 16) u80 80),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R Z2457 u16 16),Z3722⟩,⟨⟨(R Z745 u16 16),(R (R Z5462 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,(R (R Z7472 u16 16) u80 80),Z1606,Z1606⟩,(R u124 Z2659 124),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4246 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,(R (R Z5575 u62 62) u126 126),Z900,Z900⟩,⟨(R (R Z1734 u36 36) u38 38),Z7572,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u102 Z2779 102)⟩,⟨⟨Z255,Z4756,Z255,Z255⟩,⟨Z1140,Z6184,Z1140,Z1140⟩,Z2136,(R u124 Z3083 124)⟩,⟨⟨Z385,(R (R Z4977 u62 62) u126 126),Z385,Z385⟩,⟨(R Z1250 u84 84),Z6484,(R Z1250 u84 84),(R Z1250 u84 84)⟩,(R u100 Z2286 100),Z3506⟩,⟨⟨Z548,Z5211,Z548,Z548⟩,⟨(R u93 Z1485 93),(R (R Z7294 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2513 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4416 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z984 u84 84),Z5656,(R Z984 u84 84),(R Z984 u84 84)⟩,(R Z1791 u39 39),Z2840⟩,⟨⟨(R u102 Z289 102),(R (R Z4811 u62 62) u126 126),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1179,(R (R Z6302 u16 16) u80 80),Z1179,Z1179⟩,Z2185,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z466,Z5038,Z466,Z466⟩,⟨Z1327,(R (R Z6786 u16 16) u80 80),Z1327,Z1327⟩,(R u109 Z2324 109),Z3615⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5264,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u29 Z1503 29),(R (R Z7407 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2532 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4548 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u20 Z1014 20) u28 28),Z5743,(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,(R u100 Z1860 100),Z2877⟩,⟨⟨Z329,Z4885,Z329,Z329⟩,⟨Z1201,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1201,Z1201⟩,Z2220,Z3333⟩,⟨⟨Z496,Z5088,Z496,Z496⟩,⟨(R Z1383 u28 28),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u63 (R u45 Z2394 45) 63),Z3651⟩,⟨⟨Z671,Z5436,Z671,Z671⟩,⟨(R u29 Z1565 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2590 49),(R (R Z4042 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4703 u62 62) u126 126),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1116,Z5996,Z1116,Z1116⟩,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R u124 Z2975 124)⟩,⟨⟨Z353,Z4933,Z353,Z353⟩,⟨(R u20 Z1218 20),Z6424,(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R (R Z2266 u36 36) u60 60),Z3434⟩,⟨⟨Z512,Z5131,Z512,Z512⟩,⟨(R u124 (R u92 Z1446 92) 124),Z7086,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,(R (R Z2461 u16 16) u64 64),Z3733⟩,⟨⟨Z750,Z5499,Z750,Z750⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u124 (R u100 Z2671 100) 124),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4183 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,Z5521,Z776,Z776⟩,⟨(R u92 Z1650 92),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u92 Z1650 92),(R u92 Z1650 92)⟩,Z2734⟩,⟨⟨(R u100 Z180 100),Z4733,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1122,(R (R Z6042 u16 16) u80 80),Z1122,Z1122⟩,Z2050,(R Z2997 u126 126)⟩,⟨⟨Z363,Z4955,Z363,Z363⟩,⟨Z1230,Z6440,Z1230,Z1230⟩,(R u100 Z2273 100),Z3455⟩,⟨⟨Z524,(R (R Z5146 u62 62) u126 126),Z524,Z524⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z7094 u64 64),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,(R (R Z2487 u80 80) u104 104),Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),Z5603,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z7686 u64 64),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u63 Z2802 63)⟩,⟨⟨Z275,Z4769,Z275,Z275⟩,⟨Z1146,Z6238,Z1146,Z1146⟩,Z2158,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4991,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u29 Z1255 29),Z6584,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2301 45),Z3540⟩,⟨⟨Z557,Z5231,Z557,Z557⟩,⟨(R u93 Z1490 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2518 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4471,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z992 20),Z5693,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u100 Z1800 100),Z2850⟩,⟨⟨Z294,(R (R Z4824 u62 62) u126 126),Z294,Z294⟩,⟨Z1187,(R (R Z6314 u16 16) u80 80),Z1187,Z1187⟩,Z2193,Z3310⟩,⟨⟨Z477,Z5047,Z477,Z477⟩,⟨(R u92 Z1344 92),Z6794,(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u45 Z2336 45),Z3620⟩,⟨⟨(R u92 Z594 92),Z5299,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1528 93),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2557 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4667 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u100 Z1868 100),Z2888⟩,⟨⟨Z334,Z4904,Z334,Z334⟩,⟨(R u20 Z1206 20),Z6378,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2236,Z3375⟩,⟨⟨Z501,(R (R Z5100 u62 62) u126 126),Z501,Z501⟩,⟨(R u92 Z1389 92),Z6953,(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u109 Z2412 109),Z3689⟩,⟨⟨Z696,Z5447,Z696,Z696⟩,⟨(R u93 Z1580 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2612 113),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4200,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5537,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7505,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2760 u38 38) u62 62)⟩,⟨⟨(R u1 Z195 1),Z4745,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,Z6056,Z1133,Z1133⟩,Z2083,(R u63 Z3017 63)⟩,⟨⟨Z372,(R (R Z4964 u62 62) u126 126),Z372,Z372⟩,⟨Z1237,(R Z6464 u104 104),Z1237,Z1237⟩,(R u124 Z2278 124),Z3462⟩,⟨⟨Z541,(R (R Z5176 u62 62) u126 126),Z541,Z541⟩,⟨(R u29 Z1470 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2505 49),Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4344,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,Z5634,Z934,Z934⟩,(R u102 Z1756 102),Z2817⟩,⟨⟨(R u102 Z282 102),(R (R Z4782 u62 62) u126 126),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1155,Z6270,Z1155,Z1155⟩,Z2170,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R u1 Z408 1),Z5005,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2314 109),Z3575⟩,⟨⟨Z562,Z5241,Z562,Z562⟩,⟨(R u93 Z1495 93),(R (R Z7399 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2523 49),Z3823⟩⟩,⟨⟨⟨Z88,Z4527,Z88,Z88⟩,⟨(R u20 Z999 20),Z5732,(R u20 Z999 20),(R u20 Z999 20)⟩,(R u100 Z1847 100),(R Z2864 u64 64)⟩,⟨⟨Z308,Z4842,Z308,Z308⟩,⟨Z1194,(R (R Z6326 u16 16) u80 80),Z1194,Z1194⟩,Z2205,Z3319⟩,⟨⟨Z483,Z5060,Z483,Z483⟩,⟨Z1358,(R (R Z6886 u16 16) u80 80),Z1358,Z1358⟩,(R u109 (R u102 Z2360 102) 109),Z3637⟩,⟨⟨(R Z613 u80 80),(R (R Z5308 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2577 49),Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),(R (R Z5864 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u102 Z1969 102),(R u49 Z2895 49)⟩,⟨⟨(R u103 Z341 103),Z4915,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1211,Z6402,Z1211,Z1211⟩,Z2240,Z3393⟩,⟨⟨Z505,Z5111,Z505,Z505⟩,⟨(R u92 Z1395 92),(R (R Z7069 u16 16) u80 80),(R u92 Z1395 92),(R u92 Z1395 92)⟩,Z2435,Z3710⟩,⟨⟨(R Z721 u80 80),Z5457,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2617 113),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4227,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5568,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7527,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u102 Z2772 102)⟩,⟨⟨(R u65 Z232 65),Z4753,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1137,(R (R Z6174 u16 16) u80 80),Z1137,Z1137⟩,(R u109 Z2116 109),(R u124 Z3033 124)⟩,⟨⟨(R Z379 u16 16),Z4973,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1247,Z6472,Z1247,Z1247⟩,(R u100 Z2283 100),Z3467⟩,⟨⟨Z545,(R (R Z5188 u62 62) u126 126),Z545,Z545⟩,⟨(R u29 Z1477 29),Z7209,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2510 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4364 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R (R Z5641 u62 62) u126 126),Z979,Z979⟩,(R (R Z1787 u36 36) u39 39),(R u103 Z2829 103)⟩,⟨⟨(R u102 Z286 102),Z4806,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1170,(R (R Z6298 u16 16) u80 80),Z1170,Z1170⟩,Z2179,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z455,(R (R Z5010 u62 62) u126 126),Z455,Z455⟩,⟨Z1304,(R (R Z6780 u16 16) u80 80),Z1304,Z1304⟩,(R u109 Z2320 109),Z3596⟩,⟨⟨Z569,(R (R Z5256 u62 62) u126 126),Z569,Z569⟩,⟨(R u93 Z1499 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2527 49),Z3843⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4545 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1008 20),Z5738,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u100 Z1854 100),Z2871⟩,⟨⟨(R Z323 u39 39),Z4854,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1198,(R (R Z6342 u16 16) u80 80),Z1198,Z1198⟩,Z2212,Z3324⟩,⟨⟨Z491,Z5067,Z491,Z491⟩,⟨Z1380,(R (R Z6933 u16 16) u80 80),Z1380,Z1380⟩,(R u45 Z2383 45),Z3645⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5426,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z7428 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2587 49),Z4007⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4688 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,Z5978,Z1107,Z1107⟩,(R (R u102 (R Z1974 u101 101) 102) u104 104),Z2942⟩,⟨⟨(R u103 Z345 103),Z4925,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1215,Z6416,Z1215,Z1215⟩,Z2246,Z3422⟩,⟨⟨Z509,Z5122,Z509,Z509⟩,⟨(R u92 Z1442 92),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R (R Z2458 u16 16) u64 64),Z3724⟩,⟨⟨(R Z746 u16 16),Z5488,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u100 Z2660 100),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4247 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,(R (R Z5579 u62 62) u126 126),Z901,Z901⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7577 u64 64),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2782 u126 126)⟩,⟨⟨Z259,Z4757,Z259,Z259⟩,⟨Z1142,Z6186,Z1142,Z1142⟩,Z2150,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨Z391,Z4984,Z391,Z391⟩,⟨Z1251,Z6488,Z1251,Z1251⟩,(R u124 Z2287 124),Z3512⟩,⟨⟨Z550,Z5215,Z550,Z550⟩,⟨(R u93 Z1486 93),(R (R Z7295 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2514 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4445,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z985 u84 84),Z5657,(R Z985 u84 84),(R Z985 u84 84)⟩,(R u103 (R u100 Z1796 100) 103),Z2841⟩,⟨⟨Z290,Z4815,Z290,Z290⟩,⟨Z1180,(R (R Z6304 u16 16) u80 80),Z1180,Z1180⟩,Z2186,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z471,(R (R Z5040 u62 62) u126 126),Z471,Z471⟩,⟨(R Z1328 u28 28),(R (R Z6787 u16 16) u80 80),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u109 (R Z2328 u101 101) 109),Z3616⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5266 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1505 29),(R (R Z7408 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2549 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4652,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1042,(R (R Z5745 u62 62) u126 126),Z1042,Z1042⟩,(R u100 Z1864 100),Z2879⟩,⟨⟨(R u103 Z330 103),(R (R Z4887 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u20 Z1202 20),Z6350,(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2224,Z3337⟩,⟨⟨Z497,Z5089,Z497,Z497⟩,⟨(R Z1384 u28 28),(R (R Z6940 u16 16) u80 80),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u45 Z2395 45),Z3663⟩,⟨⟨(R Z692 u16 16),Z5437,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7446 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2591 49),(R (R Z4043 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4704 u62 62) u126 126),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1117,(R Z5998 u104 104),Z1117,Z1117⟩,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R u124 Z2976 124)⟩,⟨⟨Z354,(R (R Z4935 u62 62) u126 126),Z354,Z354⟩,⟨(R u20 Z1219 20),Z6426,(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R (R Z2268 u36 36) u60 60),Z3439⟩,⟨⟨Z513,(R (R Z5136 u62 62) u126 126),Z513,Z513⟩,⟨(R u124 (R u92 Z1449 92) 124),Z7088,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,(R (R Z2483 u80 80) u104 104),Z3735⟩,⟨⟨(R Z771 u80 80),(R (R Z5501 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z7481 u16 16) u80 80),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u49 Z2682 49),Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4184 u62 62) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5530 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1656 u80 80),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2755 u38 38) u62 62)⟩,⟨⟨(R u100 Z182 100),Z4736,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1124,(R (R Z6044 u16 16) u80 80),Z1124,Z1124⟩,(R (R (R Z2051 u36 36) u38 38) u39 39),Z2999⟩,⟨⟨Z365,Z4959,Z365,Z365⟩,⟨Z1231,Z6444,Z1231,Z1231⟩,(R u124 Z2274 124),Z3456⟩,⟨⟨Z531,Z5172,Z531,Z531⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (R Z7173 u16 16) u80 80),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,(R u49 Z2490 49),Z3758⟩⟩,⟨⟨⟨Z35,Z4322,Z35,Z35⟩,⟨(R Z931 u84 84),(R (R Z5606 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1753 100),(R Z7687 u64 64),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u63 Z2805 63)⟩,⟨⟨Z276,Z4771,Z276,Z276⟩,⟨Z1147,Z6242,Z1147,Z1147⟩,Z2164,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4996,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u29 Z1260 29),Z6656,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u45 Z2305 45),Z3564⟩,⟨⟨Z559,(R (R Z5233 u62 62) u126 126),Z559,Z559⟩,⟨(R u93 Z1492 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2519 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4487,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z993 20),(R (R Z5696 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,(R u103 Z1808 103),Z2852⟩,⟨⟨Z300,Z4831,Z300,Z300⟩,⟨Z1191,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1191,Z1191⟩,Z2197,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z478,(R (R Z5049 u62 62) u126 126),Z478,Z478⟩,⟨(R u92 Z1347 92),Z6806,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u109 Z2356 109),Z3632⟩,⟨⟨(R u92 Z599 92),(R (R Z5301 u62 62) u126 126),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u93 Z1529 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2558 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4668 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),(R (R Z5848 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R u100 Z1869 100) u104 104),(R Z2889 u104 104)⟩,⟨⟨(R u103 Z335 103),Z4907,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u20 Z1207 20),Z6386,(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2237,Z3382⟩,⟨⟨Z502,Z5104,Z502,Z502⟩,⟨(R u92 Z1390 92),(R Z6958 u64 64),(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u109 (R u103 Z2419 103) 109),Z3690⟩,⟨⟨(R Z718 u80 80),Z5448,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2613 113),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4206,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5538,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7506,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u102 Z2763 102)⟩,⟨⟨(R u1 Z206 1),Z4747,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1134,(R Z6070 u104 104),Z1134,Z1134⟩,(R u45 Z2084 45),(R u63 Z3018 63)⟩,⟨⟨(R Z374 u16 16),Z4967,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1241,Z6466,Z1241,Z1241⟩,(R u100 Z2279 100),Z3463⟩,⟨⟨Z542,(R (R Z5181 u62 62) u126 126),Z542,Z542⟩,⟨(R u29 Z1471 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2506 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4348,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R (R Z5636 u62 62) u126 126),Z936,Z936⟩,(R u102 Z1757 102),(R u103 Z2819 103)⟩,⟨⟨(R u102 Z283 102),Z4799,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1158,(R (R Z6293 u16 16) u80 80),Z1158,Z1158⟩,Z2174,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u65 Z434 65),Z5006,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2316 109),Z3589⟩,⟨⟨Z563,Z5243,Z563,Z563⟩,⟨(R u93 Z1496 93),(R (R Z7401 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2524 49),Z3824⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4531,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1001 20),Z5733,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u100 Z1848 100),Z2867⟩,⟨⟨Z314,Z4843,Z314,Z314⟩,⟨Z1195,(R (R Z6328 u16 16) u80 80),Z1195,Z1195⟩,Z2209,Z3320⟩,⟨⟨Z486,Z5061,Z486,Z486⟩,⟨Z1360,Z6887,Z1360,Z1360⟩,(R u109 Z2362 109),Z3639⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5420,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1552 u126 126),(R (R Z7424 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u49 Z2578 49),Z3976⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4685 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1091,(R (R Z5970 u16 16) u80 80),Z1091,Z1091⟩,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R u113 Z2927 113)⟩,⟨⟨(R u103 Z342 103),Z4916,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u20 Z1212 20),Z6404,(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2241,Z3395⟩,⟨⟨Z506,(R (R Z5113 u62 62) u126 126),Z506,Z506⟩,⟨(R u92 Z1396 92),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u92 Z1396 92),(R u92 Z1396 92)⟩,Z2440,Z3718⟩,⟨⟨Z722,Z5459,Z722,Z722⟩,⟨(R u93 Z1593 93),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2628,(R (R Z4115 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4235,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R (R Z5570 u62 62) u126 126),Z883,Z883⟩,⟨Z1712,Z7533,Z1712,Z1712⟩,Z2773⟩,⟨⟨(R Z244 u101 101),Z4754,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1138,Z6178,Z1138,Z1138⟩,(R u109 Z2121 109),(R u124 Z3035 124)⟩,⟨⟨Z380,Z4974,Z380,Z380⟩,⟨(R Z1248 u84 84),Z6476,(R Z1248 u84 84),(R Z1248 u84 84)⟩,(R u124 Z2284 124),Z3500⟩,⟨⟨Z546,Z5208,Z546,Z546⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z7237 u64 64),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2511 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4379,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,(R (R Z5645 u62 62) u126 126),Z980,Z980⟩,(R (R Z1788 u36 36) u39 39),(R u103 Z2832 103)⟩,⟨⟨Z287,Z4808,Z287,Z287⟩,⟨Z1172,(R (R Z6300 u16 16) u80 80),Z1172,Z1172⟩,Z2183,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z459,Z5036,Z459,Z459⟩,⟨Z1307,(R (R Z6781 u16 16) u80 80),Z1307,Z1307⟩,(R u109 Z2321 109),Z3613⟩,⟨⟨Z574,Z5261,Z574,Z574⟩,⟨(R u29 Z1501 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2528 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4546 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u20 Z1010 20) u28 28),Z5739,(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,(R u100 Z1858 100),Z2873⟩,⟨⟨(R Z325 u39 39),Z4855,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1199,(R (R Z6344 u16 16) u80 80),Z1199,Z1199⟩,Z2215,Z3325⟩,⟨⟨Z492,Z5069,Z492,Z492⟩,⟨(R Z1381 u28 28),(R (R Z6936 u16 16) u80 80),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u63 (R u45 Z2385 45) 63),Z3647⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5427,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7432 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2588 49),Z4024⟩⟩,⟨⟨⟨Z139,(R (R Z4701 u62 62) u126 126),Z139,Z139⟩,⟨Z1111,Z5980,Z1111,Z1111⟩,(R u102 (R Z1975 u101 101) 102),Z2946⟩,⟨⟨(R u103 Z346 103),Z4926,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1216,(R Z6418 u104 104),Z1216,Z1216⟩,Z2249,Z3427⟩,⟨⟨Z510,Z5123,Z510,Z510⟩,⟨(R u124 (R u92 Z1443 92) 124),Z7082,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,(R (R Z2459 u16 16) u64 64),Z3729⟩,⟨⟨(R Z747 u16 16),(R (R Z5492 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z7475 u16 16) u80 80),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u124 (R u100 Z2662 100) 124),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4248 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z902,(R (R Z5582 u62 62) u126 126),Z902,Z902⟩,⟨(R Z1736 u36 36),(R Z7660 u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2787⟩,⟨⟨Z261,Z4761,Z261,Z261⟩,⟨Z1143,Z6188,Z1143,Z1143⟩,Z2151,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R Z400 u80 80),Z4986,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1252 u84 84),(R Z6492 u64 64),(R Z1252 u84 84),(R Z1252 u84 84)⟩,(R u124 (R u100 Z2288 100) 124),Z3528⟩,⟨⟨Z551,Z5218,Z551,Z551⟩,⟨(R u93 Z1487 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2515 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4462 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z986 u84 84),(R (R Z5661 u62 62) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u103 (R u100 Z1797 100) 103),Z2843⟩,⟨⟨(R u102 Z291 102),Z4819,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1181,(R (R Z6309 u16 16) u80 80),Z1181,Z1181⟩,Z2188,(R u124 Z3307 124)⟩,⟨⟨Z472,Z5042,Z472,Z472⟩,⟨(R Z1329 u28 28),(R (R Z6788 u16 16) u80 80),(R Z1329 u28 28),(R Z1329 u28 28)⟩,Z2329,Z3617⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5294,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1506 29),(R (R Z7409 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2552 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4657,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),(R (R Z5748 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R u100 Z1865 100) u104 104),Z2881⟩,⟨⟨Z331,(R (R Z4892 u62 62) u126 126),Z331,Z331⟩,⟨Z1203,Z6354,Z1203,Z1203⟩,Z2229,Z3339⟩,⟨⟨Z498,Z5091,Z498,Z498⟩,⟨(R Z1385 u28 28),(R (R Z6944 u16 16) u80 80),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u63 (R u45 Z2398 45) 63),Z3665⟩,⟨⟨(R Z693 u16 16),Z5438,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z7451 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2602 113),(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4714 u62 62) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1118,Z6006,Z1118,Z1118⟩,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R u124 Z2986 124)⟩,⟨⟨Z356,Z4952,Z356,Z356⟩,⟨(R u20 Z1220 20),Z6428,(R u20 Z1220 20),(R u20 Z1220 20)⟩,(R u100 Z2270 100),Z3451⟩,⟨⟨Z518,Z5141,Z518,Z518⟩,⟨(R u92 Z1451 92),Z7089,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R Z2484 u80 80),Z3737⟩,⟨⟨(R Z772 u80 80),(R (R Z5504 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z7484 u16 16) u80 80),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u49 Z2693 49),Z4164⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23860 ok23860)
