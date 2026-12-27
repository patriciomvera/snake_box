import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s24911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597524) (lf 57349) (lf 57349)) (node (lf 3154436111) (lf 7527091322972686172188) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192777) (lf 972885282054144068) (lf 62128917192777) (lf 62128917192777)) (lf 16175177961)) (node (node (lf 11476787339) (lf 918828887084204067) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 9297978763947629002798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 8560117987306438590472) (lf 1827037) (lf 1827037)) (lf 14020088513050138345532)) (node (node (lf 100615985488007) (lf 138546787287107) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 698140414741495816) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 7674728330355460833316) (lf 876647) (lf 876647)) (lf 3326247)) (node (node (lf 1466531) (lf 100067638165556) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 1071941933398343700) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091) (lf 3178861))) (node (node (node (lf 1335435) (lf 878296495806578716) (lf 1335435) (lf 1335435)) (node (lf 925743) (lf 774706002963824670) (lf 925743) (lf 925743)) (node (lf 1089988771729391762) (lf 138004279394374) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16443662517)) (node (node (lf 918828891447050372) (lf 918841538447507508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416639157) (lf 9372026952319524274228) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 8707836055084459556872) (lf 6510321749) (lf 6510321749)) (lf 2089185)) (node (node (lf 5972860937) (lf 94568469331996) (lf 5972860937) (lf 5972860937)) (node (lf 17114325151) (lf 972852294557827080) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 1044936275599605816) (lf 1990819) (lf 1990819)) (lf 3178821)) (node (node (lf 819750800901554310) (lf 131953610063926) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013001) (lf 747687708499165220) (lf 119311039013001) (lf 119311039013001)) (lf 139104127639725) (lf 3162487))) (node (node (node (lf 10000375941) (lf 1080971123422527516) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864341) (lf 9372026940224896368670) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 1130531064315183192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781943)) (node (node (lf 3422724115) (lf 1144014369366499382) (lf 3422724115) (lf 3422724115)) (node (lf 2056381) (lf 963875879145603136) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 9076861011850404134926) (lf 1826911) (lf 1826911)) (lf 3195139)) (node (node (lf 10478164980977407000588) (lf 100066161770526) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 747682759690207244) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 9076861041537218084932) (lf 15906676901) (lf 15906676901)) (lf 3391821)) (node (node (lf 303113) (lf 139651399532616) (lf 303113) (lf 303113)) (node (lf 1679437) (lf 1130504672680280102) (lf 1679437) (lf 1679437)) (lf 9298240007367613317292) (lf 3408255))) (node (node (node (lf 10134610055) (lf 963877533244899358) (lf 10134610055) (lf 10134610055)) (node (lf 31339772698647) (lf 7896125292435443646508) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 7969660047360073564168) (lf 6510288983) (lf 6510288983)) (lf 16443580601)) (node (node (lf 810733704834072708) (lf 1080973874818842696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107765) (lf 9298122895628379537484) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 9076626829067826954262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326223)) (node (node (lf 15100797085) (lf 117659287601196) (lf 15100797085) (lf 15100797085)) (node (lf 12027736542807803314182) (lf 1062934733740933134) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 9076861052532334362712) (lf 16577847527) (lf 16577847527)) (lf 3318163)) (node (node (lf 8633859947400709554314) (lf 131956428636256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 1130511270958104632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9372026984762366017710) (lf 13087653934)))) (node (node (node (node (lf 286731) (lf 15033172035) (lf 286731) (lf 286731)) (node (lf 131403384971431) (lf 9371810766343270563868) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206733) (lf 1062957274601717828) (lf 15101206733) (lf 15101206733)) (lf 1085498367919587536)) (node (node (lf 42334217805837) (lf 94563637682220) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515577) (lf 7896125293534955274286) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 7969876220142187741192) (lf 1810587) (lf 1810587)) (lf 2089087)) (node (node (lf 819742003734659206) (lf 1080981571400237142) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309023) (lf 1130494775062216712) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 9002947946860493013028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031)) (node (node (lf 99517413499013) (lf 12080283700) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 1130494776001740822) (lf 57730333810761) (lf 57730333810761)) (lf 9224444023324234301610) (lf 3342701))) (node (node (node (lf 7158066364012550996100) (lf 878300893853155356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834157) (lf 7527082316872943042590) (lf 7583834157) (lf 7583834157)) (node (lf 48933972254741) (lf 138005084799046) (lf 48933972254741) (lf 48933972254741)) (lf 1135041812513980596)) (node (node (lf 9961448981879698046982) (lf 1008905279020490804) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516157) (lf 9298077847537477845046) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 8781695088973470040072) (lf 8389369941) (lf 8389369941)) (lf 2072817)) (node (node (lf 1261056275651919880) (lf 105563585773596) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581247) (lf 1062934733338279944) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 9076770962947600744504) (lf 7047258181) (lf 7047258181)) (lf 3162439)) (node (node (lf 8486322024707295297670) (lf 112163071557696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211803272) (lf 882795697320525860) (lf 972891882211803272) (lf 972891882211803272)) (lf 139104396091597) (lf 3449251))) (node (node (node (lf 13221666949) (lf 1144021518205829148) (lf 13221666949) (lf 13221666949)) (node (lf 99517816152213) (lf 810742496564248620) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 1130537661385048152) (lf 135804116164759) (lf 135804116164759)) (lf 140204310323383)) (node (node (lf 12013723795) (lf 963875884313002048) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 1144019866924777536) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 9002749779680795328532) (lf 8523604055) (lf 8523604055)) (lf 3326211)) (node (node (lf 14832345237) (lf 117658348077086) (lf 14832345237) (lf 14832345237)) (node (lf 97926681115941660810297348) (lf 936833944040112140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1107999865461932102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211601)) (node (node (lf 7046733833) (lf 131955086458956) (lf 7046733833) (lf 7046733833)) (node (lf 44535388872717) (lf 936839992360697894) (lf 44535388872717) (lf 44535388872717)) (lf 69826438291503) (lf 117660831105059))) (node (node (node (lf 598025) (lf 1134996726899245086) (lf 598025) (lf 598025)) (node (lf 93694038668630720082395158) (lf 9371864818334892130348) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 6125057697579801018376) (lf 5973385289) (lf 5973385289)) (lf 1777849)) (node (node (lf 810733704834072708) (lf 112163272949836) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559221) (lf 1080981565829988436) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457315920) (lf 9076734915458884042774) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440925)) (node (node (lf 15033680028) (lf 139649520484396) (lf 15033680028) (lf 15033680028)) (node (lf 44535120453701) (lf 747682760227078164) (lf 44535120453701) (lf 44535120453701)) (lf 7584161865) (lf 3473761)) (node (node (lf 7315234829) (lf 139654083887216) (lf 7315234829) (lf 7315234829)) (node (lf 16040730767) (lf 1130522266074546232) (lf 16040730767) (lf 16040730767)) (lf 7584211053) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 16107724912) (lf 1204357) (lf 1204357)) (node (lf 1071952929991475342) (lf 8855355975473992138780) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178579145) (lf 1107993270875504708) (lf 132505178579145) (lf 132505178579145)) (lf 16443662515)) (node (node (lf 112710479093899) (lf 1135014320024813612) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362543159) (lf 9371765743541136310324) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 972852292208869384) (lf 1826971) (lf 1826971)) (lf 14093884496544365527102)) (node (node (lf 963870386419851398) (lf 1135030259721961539) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341855) (lf 1130511267736879112) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 7969822193439333613606) (lf 1876163) (lf 1876163)) (lf 3522875)) (node (node (lf 1026919682631049378) (lf 138550545711156) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99135754527527676485861384) (lf 1130511268676403222) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68727060930605) (lf 3342703))) (node (node (node (lf 2483134469) (lf 864780749122306076) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 918821191039942686) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 1044949473161969744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 69826975162455)) (node (node (lf 96217938911371) (lf 1144013272338382900) (lf 96217938911371) (lf 96217938911371)) (node (lf 516147) (lf 9371954895824997842998) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 7674512144379207122956) (lf 8389369885) (lf 8389369885)) (lf 16980385985)) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1098963530357309448) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1044942872669372484) (lf 7852564549) (lf 7852564549)) (lf 3293511)) (node (node (lf 7046750245) (lf 131954281152576) (lf 7046750245) (lf 7046750245)) (node (lf 8560262142083443753096) (lf 972867689868099620) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104127590573) (lf 3391869))) (node (node (node (lf 4764803079) (lf 819744752982736926) (lf 4764803079) (lf 4764803079)) (node (lf 103915996881045) (lf 819749695819005996) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068054) (lf 1071984265065775208) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2023641)) (node (node (lf 1946329107) (lf 1135012670153392192) (lf 1946329107) (lf 1946329107)) (node (lf 1400987) (lf 9372081002112122585152) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 7674728321559367811092) (lf 1843423) (lf 1843423)) (lf 3482023)) (node (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 1062934733606715404) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 1108015258624950342) (lf 7047274567) (lf 7047274567)) (lf 3359063)) (node (node (lf 7046897673) (lf 15033172052) (lf 7046897673) (lf 7046897673)) (node (lf 100344827939109294114947084) (lf 1044926383417786406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175194343) (lf 10940039198))) (node (node (node (lf 109960357789828) (lf 1144021518340046878) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669479) (lf 9372080991117006307372) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 8560027915313891016712) (lf 14564384969) (lf 14564384969)) (lf 1040507)) (node (node (lf 2080563207) (lf 1144026466477916236) (lf 2080563207) (lf 2080563207)) (node (lf 12685058221) (lf 1144046255204073556) (lf 12685058221) (lf 12685058221)) (node (lf 15101305049) (lf 6789149506826970382372) (lf 15101305049) (lf 15101305049)) (lf 3408159)) (node (node (lf 15033958556) (lf 109962840309806) (lf 15033958556) (lf 15033958556)) (node (lf 48933703852103) (lf 85222083837972) (lf 48933703852103) (lf 48933703852103)) (lf 16175145189) (lf 3162467)) (node (node (lf 130303739076749) (lf 9371657643955939688476) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855844003982) (lf 1130533261190987832) (lf 130855844003982) (lf 130855844003982)) (lf 7584161873) (lf 13087801408)))) (node (node (node (node (lf 1204359) (lf 17046683715) (lf 1204359) (lf 1204359)) (node (lf 385069) (lf 1080949679992766492) (lf 385069) (lf 385069)) (node (lf 5704933395) (lf 118753161953307) (lf 5704933395) (lf 5704933395)) (lf 68727329169461)) (node (node (lf 112711552835717) (lf 1144021519413788718) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362543157) (lf 8855355988668131672116) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 7969930263337716285448) (lf 2056395) (lf 2056395)) (lf 2089213)) (node (node (lf 3825393673) (lf 1144046259834699888) (lf 3825393673) (lf 3825393673)) (node (lf 12819292319) (lf 936833943771676680) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 9076861025044543668262) (lf 1892547) (lf 1892547)) (lf 3440961)) (node (node (lf 88859811120685952352403462) (lf 112162400469046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906181) (lf 1044920335768289302) (lf 128107668906181) (lf 128107668906181)) (lf 110016382146554406048989228) (lf 3195253))) (node (node (node (lf 9463472261) (lf 89620667334684) (lf 9463472261) (lf 9463472261)) (node (lf 16308953267) (lf 1080950779504394270) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 1130534362313244752) (lf 48934106488855) (lf 48934106488855)) (lf 16577880247)) (node (node (lf 10671480967) (lf 100061195821110) (lf 10671480967) (lf 10671480967)) (node (lf 1564861) (lf 7896125303430559924288) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 8707836057283482812428) (lf 16980353229) (lf 16980353229)) (lf 16175079617)) (node (node (lf 1302683) (lf 139648446742556) (lf 1302683) (lf 1302683)) (node (lf 680003) (lf 1130481581190922252) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 9076734940747651481668) (lf 15638241477) (lf 15638241477)) (lf 3195211)) (node (node (lf 3825524745) (lf 13422461000) (lf 3825524745) (lf 3825524745)) (node (lf 15772262603) (lf 1130533259848810532) (lf 15772262603) (lf 15772262603)) (lf 9298240007368016167084) (lf 3506557))) (node (node (node (lf 4765048839) (lf 918823944785068062) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759956) (lf 864785692092792876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 1130538761970434152) (lf 53332287348821) (lf 53332287348821)) (lf 2007273)) (node (node (lf 5704687637) (lf 1144021520621748288) (lf 5704687637) (lf 5704687637)) (node (lf 4362575917) (lf 963882476215369804) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 828744799506333718) (lf 2089183) (lf 2089183)) (lf 3244301)) (node (node (lf 12819095703) (lf 105564659515436) (lf 12819095703) (lf 12819095703)) (node (lf 1026930679425286276) (lf 1130511268139532302) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 8707908152260916215888) (lf 7986798663) (lf 7986798663)) (lf 3359067)) (node (node (lf 11611234443) (lf 123159664394326) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 1130534359494672422) (lf 130305886822541) (lf 130305886822541)) (lf 16040943791) (lf 11543273516))) (node (node (node (lf 1006739467) (lf 878300894926897196) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322663) (lf 9371756733043346669614) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 8560036922513145774088) (lf 761939) (lf 761939)) (lf 2056427)) (node (node (lf 47832447049751) (lf 123158389325908) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 698134917183275016) (lf 16980091053) (lf 16980091053)) (node (lf 1843417) (lf 7674674287159932289060) (lf 1843417) (lf 1843417)) (lf 3178789)) (node (node (lf 417827) (lf 123156980039726) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 1130522263658627092) (lf 48933166964745) (lf 48933166964745)) (lf 7449976939) (lf 3309923)) (node (node (lf 1062952877763674252) (lf 783712102706954268) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 107762541969476) (lf 1712209) (lf 1712209)) (lf 132507192107217) (lf 13690830915))))) (node (node (node (node (node (lf 90117) (lf 14362001475) (lf 90117) (lf 90117)) (node (lf 7449468967) (lf 7527136358968959959068) (lf 7449468967) (lf 7449468967)) (node (lf 1513271052884082760) (lf 1130522266879852612) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 132507057856721)) (node (node (lf 13624270987) (lf 918828892922937388) (lf 13624270987) (lf 13624270987)) (node (lf 9076626847213796245654) (lf 9371765740242601426990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 8707691939896383438856) (lf 1810643) (lf 1810643)) (lf 114852565098911132447113276)) (node (node (lf 118208171532423) (lf 138551552344148) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 738675560167014408) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 936838887815823396) (lf 942183) (lf 942183)) (lf 3277107)) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1107970730417373204) (lf 57730333745221) (lf 57730333745221)) (lf 15906726059) (lf 3195245))) (node (node (node (lf 1597579) (lf 878297595318222876) (lf 1597579) (lf 1597579)) (node (lf 7583834159) (lf 7895981169550786134046) (lf 7583834159) (lf 7583834159)) (node (lf 64327135158341) (lf 129752774836294) (lf 64327135158341) (lf 64327135158341)) (lf 16980549861)) (node (node (lf 918828892453707914) (lf 98961684193332) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953526455) (lf 7527136373262611120182) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 9002983960264349253640) (lf 6510321741) (lf 6510321741)) (lf 2089153)) (node (node (lf 5973155861) (lf 95667980976156) (lf 5973155861) (lf 5973155861)) (node (lf 1581121) (lf 1130522262853320712) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1107986671322316856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205)) (node (node (lf 1035927981531652258) (lf 138550679928886) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035209) (lf 1130494776941264932) (lf 128107132035209) (lf 128107132035209)) (lf 130307900154029) (lf 3252619))) (node (node (node (lf 11074117765) (lf 1134996726765027356) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 9372080983420424912926) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 1062968269717995608) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577650871)) (node (node (lf 10134659219) (lf 918841539252813888) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 1008911876090396736) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 6789077440436839301140) (lf 6510338135) (lf 6510338135)) (lf 3227907)) (node (node (lf 10478164998020038606868) (lf 105563719991326) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412161093) (lf 828747552983023628) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 972891874627551302) (lf 16443547845) (lf 16443547845)) (lf 3457357)) (node (node (lf 860197) (lf 13690896460) (lf 860197) (lf 860197)) (node (lf 42336231399437) (lf 882796796832153638) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 3441023))) (node (node (node (lf 11208351879) (lf 1008893184392585246) (lf 11208351879) (lf 11208351879)) (node (lf 65424767508519) (lf 8265060173910305767468) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 8559955857719852957704) (lf 5973401673) (lf 5973401673)) (lf 16443449529)) (node (node (lf 85771907383428) (lf 1135017070347386952) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094009373) (lf 9371909871923351961676) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 936831191234428950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424537)) (node (node (lf 15101075615) (lf 123156845821996) (lf 15101075615) (lf 15101075615)) (node (lf 98531217821732469624815622) (lf 1130485979774369812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 9076861061328427384936) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 138001057890360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974385) (lf 12080930868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033983072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 7527172387765978988572) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 1130534361507938372) (lf 16174948557) (lf 16174948557)) (lf 1990771)) (node (node (lf 9887652997285959254020) (lf 963877534184423468) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737953558581) (lf 1080959575597416494) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 8560172030501967134728) (lf 1827027) (lf 1827027)) (lf 14093884496544902529118)) (node (node (lf 963857191810515078) (lf 1135024762163740739) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341879) (lf 828747552714588168) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 9076734923155465437220) (lf 1892581) (lf 1892581)) (lf 3424567)) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 828747553654112278) (lf 48933703852041) (lf 48933703852041)) (lf 1941613) (lf 3162479))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 1089541) (lf 1089541)) (node (lf 925761) (lf 8855256897381701435422) (lf 925761) (lf 925761)) (node (lf 64327403610133) (lf 138005219033158) (lf 64327403610133) (lf 64327403610133)) (lf 2023543)) (node (node (lf 1215997189164187654) (lf 1135006073083625524) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 499763) (lf 9371864823832450269238) (lf 499763) (lf 499763)) (node (lf 6241820701) (lf 9003056017858387312648) (lf 6241820701) (lf 6241820701)) (lf 2072801)) (node (node (lf 1261056277933637652) (lf 109961632350236) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953559225) (lf 1130533257969762312) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 9076861034940148318264) (lf 7852630117) (lf 7852630117)) (lf 3211591)) (node (node (lf 319525) (lf 12885590080) (lf 319525) (lf 319525)) (node (lf 1044949476249731208) (lf 1130511269615927332) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 13221798021) (lf 878296495940796446) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573477) (lf 8855247897879028072492) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568621101266) (lf 1130538760896692312) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 140204310192311)) (node (node (lf 14161207443) (lf 963875879145463872) (lf 14161207443) (lf 14161207443)) (node (lf 1466539) (lf 8265105220901695832128) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 6789149498030877360148) (lf 6376054815) (lf 6376054815)) (lf 3350935)) (node (node (lf 14832345229) (lf 123155906297886) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115943859833552900) (lf 1130517865075179532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1044953867785797702) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 466953) (lf 138552156323916) (lf 466953) (lf 466953)) (node (lf 59928820162573) (lf 1130517866820010022) (lf 59928820162573) (lf 59928820162573)) (lf 13503521126143666995246) (lf 10940022812))) (node (node (node (lf 9195012228) (lf 1135014319085289502) (lf 9195012228) (lf 9195012228)) (node (lf 93696104730989123407855638) (lf 1144008871808499756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 6789140484234552836104) (lf 6510288969) (lf 6510288969)) (lf 15638143161)) (node (node (lf 98966516703364) (lf 963882483530252364) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953559213) (lf 1135024762163740756) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323098192) (lf 8560262110191096102934) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490077)) (node (node (lf 123158188507292) (lf 98967723868206) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933166964805) (lf 828747553519894548) (lf 48933166964805) (lf 48933166964805)) (lf 13282160193960349040712) (lf 3490145)) (node (node (lf 95119232770189) (lf 139654889193596) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845455) (lf 1044936279022436408) (lf 16040845455) (lf 16040845455)) (lf 7584211049) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 16912769148) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260750) (lf 9298077833243826683932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080987069898653896) (lf 1130538759554515012) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 9224480056519836713138)) (node (node (lf 112711552835723) (lf 1144021519279570988) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362543159) (lf 7527136372163099492404) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 1044909887320539144) (lf 1728715) (lf 1728715)) (lf 115457101795695841518534718)) (node (node (lf 1543675913) (lf 1144037459110920259) (lf 1543675913) (lf 1543675913)) (node (lf 12953575607) (lf 74771488530440) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 8560118003799113007142) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 1026915284114751620) (lf 139650057355316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 137998776188950) (lf 119311039013061) (lf 119311039013061)) (lf 62129722466349) (lf 3457393))) (node (node (node (lf 4630618117) (lf 878307490923020316) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 7896125284738862252062) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 1130531063778312272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69826975031351)) (node (node (lf 10671480971) (lf 1144013269854871604) (lf 10671480971) (lf 10671480971)) (node (lf 516123) (lf 9298239977124063477814) (lf 516123) (lf 516123)) (node (lf 15101305037) (lf 7674584201973245181964) (lf 15101305037) (lf 15101305037)) (lf 1974497)) (node (node (lf 237595) (lf 123155772080156) (lf 237595) (lf 237595)) (node (lf 565315) (lf 1130537656016338952) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 7969930296323065118788) (lf 6778560549) (lf 6778560549)) (lf 3342663)) (node (node (lf 466983) (lf 138551351017536) (lf 466983) (lf 466983)) (node (lf 1663051) (lf 1044925283906158628) (lf 1663051) (lf 1663051)) (lf 130307497500845) (lf 3416479))) (node (node (node (lf 1543626759) (lf 819741998096760862) (lf 1543626759) (lf 1543626759)) (node (lf 134702322458773) (lf 7896026213243641315372) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568621101206) (lf 1130534363923857512) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2023609)) (node (node (lf 46731190509587) (lf 1135012667535679552) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056363) (lf 8855355999663247949896) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 8707800032884510294036) (lf 1827031) (lf 1827031)) (lf 3514795)) (node (node (lf 10551960982613777399830) (lf 95669054717996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026932878649893058) (lf 1098963530625744908) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274535) (lf 8560262142076933308496) (lf 7047274535) (lf 7047274535)) (lf 3424599)) (node (node (lf 1400875) (lf 16107044948) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1130531060959739942) (lf 114912724082885) (lf 114912724082885)) (lf 132507192058031) (lf 10603749406))) (node (node (node (lf 13422895238) (lf 783720904101576748) (lf 13422895238) (lf 13422895238)) (node (lf 100617327796375) (lf 7527082325669036064814) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 8707601867903835865096) (lf 15101272265) (lf 15101272265)) (lf 2072827)) (node (node (lf 3691241495) (lf 1144026468625399884) (lf 3691241495) (lf 3691241495)) (node (lf 12685058205) (lf 1144052852273938516) (lf 12685058205) (lf 12685058205)) (node (lf 15101305041) (lf 7674593222366639472676) (lf 15101305041) (lf 15101305041)) (lf 3440927)) (node (node (lf 303139) (lf 112161863598126) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 137998641971220) (lf 57729796874311) (lf 57729796874311)) (lf 15638241481) (lf 3195235)) (node (node (lf 846771849111306380) (lf 7084324429206577840156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071978771065159822) (lf 1071957876786708536) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 13577312605488510992464) (lf 13423108168)))) (node (node (node (node (lf 1335431) (lf 17047249022) (lf 1335431) (lf 1335431)) (node (lf 4362461229) (lf 1134992876326518812) (lf 4362461229) (lf 4362461229)) (node (lf 16309215443) (lf 118757658394694) (lf 16309215443) (lf 16309215443)) (lf 13724936101522781798484)) (node (node (lf 112711552966797) (lf 819754099167117364) (lf 112711552966797) (lf 112711552966797)) (node (lf 466997) (lf 9298077846437966217268) (lf 466997) (lf 466997)) (node (lf 1663131) (lf 8560226073697495678984) (lf 1663131) (lf 1663131)) (lf 17114833137)) (node (node (lf 5972877321) (lf 1144052854756982908) (lf 5972877321) (lf 5972877321)) (node (lf 17114325175) (lf 1130517864806744072) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 7674728341350577111096) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 100617059360903) (lf 12214501430) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502109321) (lf 1130531059885998102) (lf 119310502109321) (lf 119310502109321)) (lf 132507057873101) (lf 3228021))) (node (node (node (lf 10000343173) (lf 107212853379100) (lf 10000343173) (lf 10000343173)) (node (lf 16308920467) (lf 1134993975838146590) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 1130537660848177232) (lf 65426915254295) (lf 65426915254295)) (lf 17114783959)) (node (node (lf 11745222791) (lf 1135007172595253302) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 8855355995265201438784) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 9076861010750892507148) (lf 14832738461) (lf 14832738461)) (lf 1144052859925168320)) (node (node (lf 1269907) (lf 94568603549726) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 698139315498287116) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 8560262135479863541828) (lf 15638241445) (lf 15638241445)) (lf 3260747)) (node (node (lf 7046897703) (lf 123158724870216) (lf 7046897703) (lf 7046897703)) (node (lf 13758980235) (lf 1071946881670430756) (lf 13758980235) (lf 13758980235)) (lf 8855504637150434525356) (lf 3539325))) (node (node (node (lf 9597689991) (lf 918841536971112478) (lf 9597689991) (lf 9597689991)) (node (lf 9002839869819446395028) (lf 9298023798844391161900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 8559928836122088685576) (lf 48934106603593) (lf 48934106603593)) (lf 2007257)) (node (node (lf 46732801187861) (lf 918844288233209928) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575901) (lf 1080976068271833164) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 7674674279463350894614) (lf 1826975) (lf 1826975)) (lf 3162383)) (node (node (lf 12819095695) (lf 109962706092076) (lf 12819095695) (lf 12819095695)) (node (lf 1026932878448541828) (lf 137998239318030) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 9076843033735778336848) (lf 6912794663) (lf 6912794663)) (lf 3391835)) (node (node (lf 15772000427) (lf 131955757547606) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 1098969578946330662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718439) (lf 13087637548))) (node (node (node (lf 5033271307) (lf 819749701120606252) (lf 5033271307) (lf 5033271307)) (node (lf 135801968320663) (lf 7527091332868290822190) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 7231952413996934955016) (lf 778323) (lf 778323)) (lf 2072701)) (node (node (lf 100615985488019) (lf 131952334995540) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091037) (lf 698136016694919176) (lf 16980091037) (lf 16980091037)) (node (lf 1843409) (lf 7969822192339821985828) (lf 1843409) (lf 1843409)) (lf 3227941)) (node (node (lf 1351843) (lf 131953073193006) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 1044920335634071572) (lf 57729259986953) (lf 57729259986953)) (lf 7315742795) (lf 3178857)) (node (node (lf 8707709974640019669132) (lf 8855220867485170778140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 138001863196740) (lf 53331750395977) (lf 53331750395977)) (lf 16175194345) (lf 13691805772))))) (node (node (node (node (node (lf 286725) (lf 14362894422) (lf 286725) (lf 286725)) (node (lf 7449468943) (lf 8855301932278463594524) (lf 7449468943) (lf 7449468943)) (node (lf 1513271053890756680) (lf 1044942876092203076) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16175177937)) (node (node (lf 7453250302387237781643) (lf 918841537910636588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651826838) (lf 7527136368864564609070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 882780298453483528) (lf 1810635) (lf 1810635)) (lf 16980549869)) (node (node (lf 118209782210711) (lf 139651063988308) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 1130493675550572552) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 7969930278730879074340) (lf 843843) (lf 843843)) (lf 3391797)) (node (node (lf 3557138469) (lf 109963242962996) (lf 3557138469) (lf 3557138469)) (node (lf 48933166948361) (lf 738675561106538518) (lf 48933166948361) (lf 48933166948361)) (lf 16040943819) (lf 3244397))) (node (node (node (lf 1335443) (lf 810737553593761820) (lf 1335443) (lf 1335443)) (node (lf 532525) (lf 8855211861385427648542) (lf 532525) (lf 532525)) (node (lf 64327135158293) (lf 138004547862598) (lf 64327135158293) (lf 64327135158293)) (lf 16980549813)) (node (node (lf 918828892453707908) (lf 963869287243235380) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953526453) (lf 7896125297933001785398) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 9076770936559321677832) (lf 8389402717) (lf 8389402717)) (lf 17114734785)) (node (node (lf 5973155849) (lf 98966515908636) (lf 5973155849) (lf 5973155849)) (node (lf 1441187619047702584) (lf 1044920334828765192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 8560226100085774745656) (lf 7315726437) (lf 7315726437)) (lf 3227973)) (node (node (lf 1035923583015338118) (lf 139650191573046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906121) (lf 828752501791981604) (lf 128107668906121) (lf 128107668906121)) (lf 132507057823949) (lf 3277175))) (node (node (node (lf 13221601413) (lf 1135014318951071772) (lf 13221601413) (lf 13221601413)) (node (lf 93089501971846011145191444) (lf 783720898799976492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 1130533263338471512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310421687)) (node (node (lf 12013707411) (lf 105564055699520) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 1080969471202066496) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 7969669061156398088212) (lf 8523620447) (lf 8523620447)) (lf 3293443)) (node (node (lf 10478164998020038606860) (lf 112160789856286) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115943860034904130) (lf 882790748511567884) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 1044949469739221062) (lf 16443547813) (lf 16443547813)) (lf 3490125)) (node (node (lf 3825508361) (lf 117661435084876) (lf 3825508361) (lf 3825508361)) (node (lf 59928551710733) (lf 1130511269750145062) (lf 59928551710733) (lf 59928551710733)) (lf 69826572574767) (lf 3506559))) (node (node (node (lf 11208417415) (lf 1080950779503992862) (lf 11208417415) (lf 11208417415)) (node (lf 65424633258007) (lf 8855355984270085161004) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 6789077433839769534472) (lf 53332287332425) (lf 53332287332425)) (lf 1908953)) (node (node (lf 98966516703378) (lf 1144024269602144328) (lf 98966516703378) (lf 98966516703378)) (node (lf 8389107757) (lf 9298239989218691383372) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 1044917583901933590) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375389)) (node (node (lf 15101075613) (lf 131952938975276) (lf 15101075613) (lf 15101075613)) (node (lf 12027736550504384708614) (lf 738675560972320788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 9076870070726705397868) (lf 16577781927) (lf 16577781927)) (lf 3408225)) (node (node (lf 3020201997) (lf 139653010145376) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898083468) (lf 1130517868027969592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856946281) (lf 12080144436)))) (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (node (lf 855780147877691534) (lf 918820091528314908) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206729) (lf 1098986071620747332) (lf 15101206729) (lf 15101206729)) (lf 7986913395)) (node (node (lf 9887797121270128132100) (lf 1080958479508570156) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825655861) (lf 1135002771931168814) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 9076680864566774104072) (lf 1827019) (lf 1827019)) (lf 14093884496544902529086)) (node (node (lf 963870386419851410) (lf 1135024766928781398) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228243487) (lf 1130504670667014152) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 9076861023945032040484) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 125906229436549) (lf 123157382692916) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 1130504671606538262) (lf 57729796874249) (lf 57729796874249)) (lf 68726792478797) (lf 3211631))) (node (node (node (lf 4630585349) (lf 819740898585133084) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 7527136360068471586846) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 972891879123910736) (lf 64327135043605) (lf 64327135043605)) (lf 69826975260759)) (node (node (lf 1215997190170861574) (lf 1135006070465912884) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 499739) (lf 1080963973643927606) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 9076842994153359736840) (lf 8389369933) (lf 8389369933)) (lf 2072769)) (node (node (lf 1261056277933637640) (lf 112160655638556) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1581245) (lf 1071941932593037320) (lf 1581245) (lf 1581245)) (node (lf 7315693637) (lf 936856480001867844) (lf 7315693637) (lf 7315693637)) (lf 3227975)) (node (node (lf 3825524773) (lf 117660629778496) (lf 3825524773) (lf 3825524773)) (node (lf 1044953874296242312) (lf 90170355925028) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507057627309) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 878297595452440606) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973625493) (lf 9371756731943835041836) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917878962176150) (lf 1062977065811017832) (lf 999917878962176150) (lf 999917878962176150)) (lf 2023669)) (node (node (lf 7748434236364146507923) (lf 963877535526600768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466523) (lf 9371909865326282195008) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 9002758786880050085908) (lf 8523603999) (lf 8523603999)) (lf 3416479)) (node (node (lf 14832607389) (lf 131951999451166) (lf 14832607389) (lf 14832607389)) (node (lf 125907840344261) (lf 1044920335097200652) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 1062968266563715142) (lf 7449944167) (lf 7449944167)) (lf 3391829)) (node (node (lf 860217) (lf 139651667968076) (lf 860217) (lf 860217)) (node (lf 59928551661581) (lf 972868789379727398) (lf 59928551661581) (lf 59928551661581)) (lf 16175194347) (lf 10469531676))) (node (node (node (lf 109960357789828) (lf 1144003926154002462) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957927) (lf 8855401020266358947884) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509769) (lf 7674584199774221926408) (lf 123709622509769) (lf 123709622509769)) (lf 1108019664322756792)) (node (node (lf 1237015) (lf 1080976073842098252) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 1144031961552699476) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 9076843001849941131286) (lf 15101321425) (lf 15101321425)) (lf 3522845)) (node (node (lf 123158188507292) (lf 100067235512366) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729259987013) (lf 1130504671472320532) (lf 57729259987013) (lf 57729259987013)) (lf 16175145191) (lf 3514795)) (node (node (lf 130303739125925) (lf 7526983236581629083676) (lf 130303739125925) (lf 130303739125925)) (node (lf 130856783577290) (lf 1130531062167699512) (lf 130856783577290) (lf 130856783577290)) (lf 7584194665) (lf 12886237248)))) (node (node (node (node (lf 1597573) (lf 16912449603) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 9371864809538799108124) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 114359611818054) (lf 1728595) (lf 1728595)) (lf 2007157)) (node (node (lf 95118293049477) (lf 878307492130979886) (lf 95118293049477) (lf 95118293049477)) (node (lf 466999) (lf 7527172400960118521908) (lf 466999) (lf 466999)) (node (lf 2056403) (lf 1062924286098456584) (lf 2056403) (lf 2056403)) (lf 17114783983)) (node (node (lf 3825393685) (lf 1135039060579942512) (lf 3825393685) (lf 3825393685)) (node (lf 12953575599) (lf 85221278531592) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 8560226090190170095654) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 1026919682161262724) (lf 105565330604086) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035269) (lf 1130517865746268182) (lf 128107132035269) (lf 128107132035269)) (lf 68726792429613) (lf 3482023))) (node (node (node (lf 4630683653) (lf 900827138327379996) (lf 4630683653) (lf 4630683653)) (node (lf 16308936883) (lf 8855355976573503766558) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1062963871671484496) (lf 1761367) (lf 1761367)) (lf 13798700558169410289718)) (node (node (lf 11745222795) (lf 864791194952532022) (lf 11745222795) (lf 11745222795)) (node (lf 1007679) (lf 9372080996614564446262) (lf 1007679) (lf 1007679)) (node (lf 16980386013) (lf 7969876222341210996748) (lf 16980386013) (lf 16980386013)) (lf 1974465)) (node (node (lf 253979) (lf 131951865233436) (lf 253979) (lf 253979)) (node (lf 581699) (lf 1107970729612066824) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 8560226106682844512324) (lf 15906709733) (lf 15906709733)) (lf 3457353)) (node (node (lf 319497) (lf 139650862661696) (lf 319497) (lf 319497)) (node (lf 12175328511995280900106) (lf 1130531060825522212) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 139104127393965) (lf 3441021))) (node (node (node (lf 4764852231) (lf 878307491057238046) (lf 4764852231) (lf 4764852231)) (node (lf 6936804533563976614036) (lf 9371765739143089799212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 1130537662458789992) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577798361)) (node (node (lf 3557007381) (lf 1135014321366990912) (lf 3557007381) (lf 3557007381)) (node (lf 9224227824150015983770) (lf 963880277192114248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 9076861015148939018260) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 10551960982613777399822) (lf 98967589650476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 918844288368394372) (lf 828747553117241358) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986864231) (lf 8707836094666878156880) (lf 7986864231) (lf 7986864231)) (lf 3490135)) (node (node (lf 3154485291) (lf 16912449620) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 1062940781927301158) (lf 130306155323589) (lf 130306155323589)) (lf 16175194287) (lf 13087522846))) (node (node (node (lf 13422895236) (lf 878297596391964716) (lf 13422895236) (lf 13422895236)) (node (lf 135801968418983) (lf 810743596075876398) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687688) (lf 6789149491433807593480) (lf 123159866687688) (lf 123159866687688)) (lf 2089211)) (node (node (lf 5838725143) (lf 117653516222531) (lf 5838725143) (lf 5838725143)) (node (lf 16980091061) (lf 9372081028500401651824) (lf 16980091061) (lf 16980091061)) (node (lf 1843421) (lf 7969741127546529169444) (lf 1843421) (lf 1843421)) (lf 3490079)) (node (node (lf 319523) (lf 11677630510) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 1130517865612050452) (lf 44535120453641) (lf 44535120453641)) (lf 16175145161) (lf 3228003)) (node (node (lf 1062952877763674276) (lf 7527046286976412385308) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783577230) (lf 1130538758749208632) (lf 130856783577230) (lf 130856783577230)) (lf 132507192107241) (lf 13422362691)))) (node (node (node (node (lf 1597575) (lf 734173611149213724) (lf 1597575) (lf 1597575)) (node (lf 7583686701) (lf 1144000075715477532) (lf 7583686701) (lf 7583686701)) (node (lf 14430134419) (lf 138003205521478) (lf 14430134419) (lf 14430134419)) (lf 13724936101522781798452)) (node (node (lf 774704907278172292) (lf 864790095440904244) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 532537) (lf 9371864822732938641460) (lf 532537) (lf 532537)) (node (lf 9224371956932425629850) (lf 8707800026287440527368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114833089)) (node (node (lf 5973155863) (lf 1144052852273938499) (lf 5973155863) (lf 5973155863)) (node (lf 12819226783) (lf 972852292208517128) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 8560172056890246201400) (lf 1925315) (lf 1925315)) (lf 3522881)) (node (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595131529) (lf 1062934734277804054) (lf 128106595131529) (lf 128106595131529)) (lf 132507057873069) (lf 3277173))) (node (node (node (lf 11074084997) (lf 963877533110681628) (lf 11074084997) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 1144001175227105310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 1130538760359821392) (lf 65426781003847) (lf 65426781003847)) (lf 17114783927)) (node (node (lf 11745353871) (lf 1135007169977540662) (lf 11745353871) (lf 11745353871)) (node (lf 1548459) (lf 9298077853035035983936) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 6789077437138304417806) (lf 16980353181) (lf 16980353181)) (lf 3162371)) (node (node (lf 1269899) (lf 95668115193886) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 698140415009931276) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 8707836088069808390212) (lf 16443613413) (lf 16443613413)) (lf 3293515)) (node (node (lf 7046750217) (lf 131954818023496) (lf 7046750217) (lf 7046750217)) (node (lf 1925323) (lf 1107975678689460260) (lf 1925323) (lf 1925323)) (lf 9298240007368015970476) (lf 3359103))) (node (node (node (lf 10134560903) (lf 86867056287774) (lf 10134560903) (lf 10134560903)) (node (lf 9002857884217955877012) (lf 7527172396562072010796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401685) (lf 5534689829625983565832) (lf 5973401685) (lf 5973401685)) (lf 2007225)) (node (node (lf 99516339626131) (lf 109964249694280) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389140541) (lf 1135019264605585484) (lf 8389140541) (lf 8389140541)) (node (lf 17114587295) (lf 7969822184643240591382) (lf 17114587295) (lf 17114587295)) (lf 3211535)) (node (node (lf 8191210140077751713934) (lf 112161729380396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504451858498) (lf 1044920335231418382) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040927463) (lf 9076861048134287851600) (lf 16040927463) (lf 16040927463)) (lf 3440987)) (node (node (lf 11745452171) (lf 138552827412566) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 1130538757541249062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040911023) (lf 11678277678))) (node (node (node (lf 5033287691) (lf 878307491996762156) (lf 5033287691) (lf 5033287691)) (node (lf 7010591510958326464662) (lf 819750795330633774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 828737102924939272) (lf 778315) (lf 778315)) (lf 14020088513050675347548)) (node (node (lf 118208171532435) (lf 131948912214083) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 698139315229851656) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 8560118002699601379364) (lf 843877) (lf 843877)) (lf 3326245)) (node (node (lf 1368227) (lf 138550143057966) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 1130531059751780372) (lf 48933703852101) (lf 48933703852101)) (lf 7449960523) (lf 3211625)) (node (node (lf 1062952877763625100) (lf 7527082315773431414812) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843418185) (lf 936856485035114564) (lf 62127843418185) (lf 62127843418185)) (lf 132507192074449) (lf 1335380))))) (node (node (node (node (node (lf 90119) (lf 15033720928) (lf 90119) (lf 90119)) (node (lf 96218744414351) (lf 9298023790048298139676) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 1130531062973005892) (lf 14027432137) (lf 14027432137)) (lf 16175145169)) (node (node (lf 1155085) (lf 94568939421740) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 7896107279136445759534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 7674728314962298044424) (lf 2056413) (lf 2056413)) (lf 9335178535360133824700)) (node (node (lf 118209782145159) (lf 1008923977362178134) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309039) (lf 747682759421771784) (lf 4228309039) (lf 4228309039)) (node (lf 942147) (lf 8560226089090658467876) (lf 942147) (lf 942147)) (lf 3424565)) (node (node (lf 88255274414894044026257412) (lf 112162266251316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 747682760361295894) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787) (lf 3309933))) (node (node (node (lf 1597587) (lf 810733699330375708) (lf 1597587) (lf 1597587)) (node (lf 925741) (lf 9371720695450234617886) (lf 925741) (lf 925741)) (node (lf 64327403610181) (lf 138004682096710) (lf 64327403610181) (lf 64327403610181)) (lf 16443547829)) (node (node (lf 1171471) (lf 963877534721294388) (lf 1171471) (lf 1171471)) (node (lf 105565532897460) (lf 8855355989767643299894) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321693) (lf 8707908112678497615880) (lf 6510321693) (lf 6510321693)) (lf 17114603713)) (node (node (lf 1261038683465875464) (lf 100066027552796) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953575609) (lf 1130531058946473992) (lf 12953575609) (lf 12953575609)) (node (lf 7852597349) (lf 8707800052675719594040) (lf 7852597349) (lf 7852597349)) (lf 3293509)) (node (node (lf 1035927981061849222) (lf 109964048269376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874766045380) (lf 1130504672546062372) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 132507057823917) (lf 3309943))) (node (node (node (lf 11074183301) (lf 1144003926019784732) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337364) (lf 7527082324569524437036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 1071975468972752984) (lf 135804250415255) (lf 135804250415255)) (lf 135805995245751)) (node (node (lf 14161191059) (lf 105558753960000) (lf 14161191059) (lf 14161191059)) (node (lf 1564827) (lf 1135012667535818816) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 7674584206371291693076) (lf 6510338079) (lf 6510338079)) (lf 3318163)) (node (node (lf 10537312397) (lf 10603888670) (lf 10537312397) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 137998105100300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1062963868517138502) (lf 15369543845) (lf 15369543845)) (lf 3178833)) (node (node (lf 7046897701) (lf 123158993305676) (lf 7046897701) (lf 7046897701)) (node (lf 59928820162629) (lf 137999849930790) (lf 59928820162629) (lf 59928820162629)) (lf 69826438324271) (lf 3539327))) (node (node (node (lf 1122313) (lf 1080971123556745246) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 9298077842039919706156) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 7969669054559328321544) (lf 6510288981) (lf 6510288981)) (lf 1908921)) (node (node (lf 98966046916740) (lf 112155823800387) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389107741) (lf 9372081008709192351820) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 7969930271034297679894) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391773)) (node (node (lf 12886196380) (lf 138550008840236) (lf 12886196380) (lf 12886196380)) (node (lf 1646665) (lf 1130493676355878932) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9076897092324469669996) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 7315234853) (lf 138554572243056) (lf 7315234853) (lf 7315234853)) (node (lf 16040845521) (lf 972878684984377400) (lf 16040845521) (lf 16040845521)) (lf 62129856946257) (lf 12215148598)))) (node (node (node (node (lf 1138821) (lf 16107044931) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260774) (lf 7896125283639350624284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948553) (lf 1130537660042870852) (lf 16174948553) (lf 16174948553)) (lf 16443662547)) (node (node (lf 95118293049483) (lf 1080971124496269356) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825655861) (lf 9372080992216517935150) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 936823494653034504) (lf 2056415) (lf 2056415)) (lf 14093884496544902398014)) (node (node (lf 963870385950048390) (lf 1144031966183538774) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341871) (lf 882790748243132424) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 7674674288259443916838) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 810742502000967812) (lf 131953475846196) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745161) (lf 882790749182656534) (lf 57730333745161) (lf 57730333745161)) (lf 68727060930637) (lf 3285391))) (node (node (node (lf 1409392645) (lf 878301993364799516) (lf 1409392645) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 900806792530427934) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 1130522267685158992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 69826975260727)) (node (node (lf 9961448981879698046982) (lf 1135014320561684532) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1007677) (lf 1135007169977679926) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 9076861008551869251592) (lf 6241755165) (lf 6241755165)) (lf 16980517057)) (node (node (lf 1261056277933621256) (lf 10469670940) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1581241) (lf 1130534357481406472) (lf 1581241) (lf 1581241)) (node (lf 7315693605) (lf 972885277557702724) (lf 7315693605) (lf 7315693605)) (lf 3260743)) (node (node (lf 2617548809) (lf 123158187999296) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874766045320) (lf 137999715713060) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 139104127590605) (lf 3375485))) (node (node (node (lf 1105927) (lf 810734798842003486) (lf 1105927) (lf 1105927)) (node (lf 134702591025317) (lf 7527091331768779194412) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 1130533264412213352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023657)) (node (node (lf 1220629) (lf 1080971125838446656) (lf 1220629) (lf 1220629)) (node (lf 2056371) (lf 9298239982621621616704) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 7969822183543728963604) (lf 15101321431) (lf 15101321431)) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 138549069316126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112713432342661) (lf 1130531059214909452) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 1108013059601662022) (lf 7986815079) (lf 7986815079)) (lf 3424597)) (node (node (lf 860169) (lf 14362001492) (lf 860169) (lf 860169)) (node (lf 100344827939109294114947140) (lf 1130522264866586662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507192090799) (lf 13087506460))) (node (node (node (lf 109960357789828) (lf 1144001175226966046) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107859607) (lf 9298239971626505338924) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 7969732104954111623176) (lf 15101272279) (lf 15101272279)) (lf 1024123)) (node (node (lf 2080563219) (lf 1135019269370642508) (lf 2080563219) (lf 2080563219)) (node (lf 16980123837) (lf 1135039055815114836) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 9076861016248450646038) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 15033958558) (lf 105564793733166) (lf 15033958558) (lf 15033958558)) (node (lf 40136939708425) (lf 882790749048438804) (lf 40136939708425) (lf 40136939708425)) (lf 15638257865) (lf 3539297)) (node (node (lf 130304812884133) (lf 8855148809891132719132) (lf 130304812884133) (lf 130304812884133)) (node (lf 122059750981774) (lf 1062950677531951160) (lf 122059750981774) (lf 122059750981774)) (lf 7584194641) (lf 12885450816)))) (node (node (node (node (lf 1138823) (lf 16913031292) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 963856087936303132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 138002668585030) (lf 5839167571) (lf 5839167571)) (lf 68727329300565)) (node (node (lf 112710479093893) (lf 900815587817930787) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362543157) (lf 7896125296833490157620) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 1098953083654291464) (lf 1728667) (lf 1728667)) (lf 9408965512754617893054)) (node (node (lf 5972877333) (lf 1144046257687216240) (lf 5972877333) (lf 5972877333)) (node (lf 12819292335) (lf 137997836664840) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 8560262118987189125158) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 1130522263792844822) (lf 114912455598217) (lf 114912455598217)) (lf 68726792233005) (lf 3178869))) (node (node (node (lf 4630814725) (lf 918841536836894748) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 9298077834343338311710) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 1130533262801600592) (lf 65426915254343) (lf 65426915254343)) (lf 16577880279)) (node (node (lf 96217938911367) (lf 864791188510081078) (lf 96217938911367) (lf 96217938911367)) (node (lf 94905178124558540946620442) (lf 918839882737614912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 7969930265536739541004) (lf 15101304989) (lf 15101304989)) (lf 1843393)) (node (node (lf 1286299) (lf 138548935098396) (lf 1286299) (lf 1286299)) (node (lf 614467) (lf 1130538755527983112) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 8707800059272789360708) (lf 16443580645) (lf 16443580645)) (lf 3162443)) (node (node (lf 860199) (lf 112163608428616) (lf 860199) (lf 860199)) (node (lf 1679563) (lf 1062939682415673380) (lf 1679563) (lf 1679563)) (lf 9298240007368016167116) (lf 3473789))) (node (node (node (lf 4764917767) (lf 900827138461597726) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424759972) (lf 7527136367765052981292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1108013062084804712) (lf 1777753) (lf 1777753)) (lf 16577798329)) (node (node (lf 5704491029) (lf 1144019866924638272) (lf 5704491029) (lf 5704491029)) (node (lf 4362575925) (lf 1080973869248577608) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 7674584207470803320854) (lf 14967038111) (lf 14967038111)) (lf 3178765)) (node (node (lf 10671546511) (lf 100067101294636) (lf 10671546511) (lf 10671546511)) (node (lf 8412634141899923931268) (lf 882790748645785614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 9076770976141740277840) (lf 7449927751) (lf 7449927751)) (lf 3539287)) (node (node (lf 11745468587) (lf 17046683732) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 1130533259983028262) (lf 114912724033677) (lf 114912724033677)) (lf 17114718443) (lf 11544059948))) (node (node (node (lf 1138699) (lf 810742501865848876) (lf 1138699) (lf 1138699)) (node (lf 105015642742935) (lf 8855247898978539700270) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 7969741112153366380552) (lf 778333) (lf 778333)) (lf 2056435)) (node (node (lf 5838921751) (lf 117660831105108) (lf 5838921751) (lf 5838921751)) (node (lf 12684992669) (lf 85221278965768) (lf 12684992669) (lf 12684992669)) (node (lf 15101272273) (lf 8560036937906308562980) (lf 15101272273) (lf 15101272273)) (lf 3522847)) (node (node (lf 352291) (lf 117659421818926) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 972862741596012564) (lf 57730333745223) (lf 57730333745223)) (lf 1080992019110461640) (lf 3260771)) (node (node (lf 1062944631225090188) (lf 7527055294175667142684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528078) (lf 107756837699611) (lf 130856783528078) (lf 130856783528078)) (lf 16175194349) (lf 13423370312)))) (node (node (node (node (lf 1204363) (lf 878288799225069596) (lf 1204363) (lf 1204363)) (node (lf 532527) (lf 7527046288075924013086) (lf 532527) (lf 532527)) (node (lf 16309182611) (lf 127553751547974) (lf 16309182611) (lf 16309182611)) (lf 13724904574675183108148)) (node (node (lf 918820095354028164) (lf 864790088998453300) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106115288719541) (lf 963869282075836468) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 8560262102494514708488) (lf 1810525) (lf 1810525)) (lf 2089201)) (node (node (lf 3825377289) (lf 1144052856904466556) (lf 3825377289) (lf 3825377289)) (node (lf 17114325167) (lf 972862740790706184) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 972878680487936056) (lf 1925283) (lf 1925283)) (lf 3547567)) (node (node (lf 127005338427527) (lf 123157516910646) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668971721) (lf 1071941933532561430) (lf 128107668971721) (lf 128107668971721)) (lf 139104127639757) (lf 3309941))) (node (node (node (lf 13221568645) (lf 1008892084880957468) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 9298239963929923944478) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1044953871208480856) (lf 65426780905495) (lf 65426780905495)) (lf 16577781975)) (node (node (lf 783713206178758790) (lf 1135014320695902262) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548443) (lf 9371864829330008408128) (lf 1548443) (lf 1548443)) (node (lf 1135030266232406172) (lf 7674584203072756809742) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3187075)) (node (node (lf 1286173) (lf 98966650126366) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 738675560435449868) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 9076770969544670511172) (lf 15906676933) (lf 15906676933)) (lf 3342667)) (node (node (lf 466981) (lf 138551887888456) (lf 466981) (lf 466981)) (node (lf 1663115) (lf 828753601303609382) (lf 1663115) (lf 1663115)) (lf 9298226494919463764140) (lf 3383707))) (node (node (node (lf 11208302727) (lf 107212987596830) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424645268) (lf 918828887621337132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 6789068426640514777096) (lf 53332287348809) (lf 53332287348809)) (lf 16443580633)) (node (node (lf 99516339626117) (lf 963880284506996808) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 8855401037858544992332) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 8560117995003019984918) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 12953313437) (lf 11543412780) (lf 12953313437) (lf 12953313437)) (node (lf 12027664485213765386246) (lf 1130531059349127182) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 9076843038133824847960) (lf 15638257831) (lf 15638257831)) (lf 3539291)) (node (node (lf 15772016811) (lf 139652339056726) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 882806692436803640) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718383) (lf 11677491246))) (node (node (node (lf 9597722763) (lf 900827139401121836) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925158) (lf 7896026214343152943150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 7969822176946659196936) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050675216444)) (node (node (lf 118209782145171) (lf 138549404860500) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 1130484879457419272) (lf 4362592311) (lf 4362592311)) (node (lf 827459) (lf 8707691955289546227748) (lf 827459) (lf 827459)) (lf 3309863)) (node (node (lf 1400995) (lf 139649654702126) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 1062934734143586324) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 3309929)) (node (node (lf 1433647) (lf 8855247889082935050268) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1130517868833275972) (lf 62128917192781) (lf 62128917192781)) (lf 16175194321) (lf 688195))))))
set_option maxRecDepth 524288 in
private def p24911 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x341e6f7849d01961082636c0c709390d261998348835301940be827b03511e9e2a883608f4b02d4014478388720d8a397cc6d039e0982393c5651c9518d62ef8dda87eb13146ef42619a0e340c19a83f5009e1e9c636805d00be335c679855b04c233e433586570cc234146858d090872099c31a42618f4e31b413087271a0909861fa87a718da017c679805d19ae0984681855b009e0cd468386550cbe342c684843f0c6b183431a872f0f491c9e1fa805d023a335a364c7ad0f050fd66818e690d9234141b58d0106ce0de43938c6c87e30fc424683f49cd319946834e4f8a6210b430f4e398e4e3402397c78f0e5e0d9236dc7ab0db538be0f4852d079a395203bc0770155331e0ab810a8e4f00fc036470d89b2361a36ec7bf0e1a0ada364c6dd009e341c68186c9198e017402f8cd719e6156c33586570cc234146858d09087238f430682670e4d331e68386dd18da331c0da8cf2998f31b40328cd71c9e19ac364ccf9198e017466b825f0d91331e6368cf91c7201940dc8cf28dff14d42bf85f50b7513f627e83608dbf190c14146dd8f4e31b4683866719f239a46818cf90dba3414038803b0246331a36ec3350caa197c6858d090c1a01c4015803f007634046638531048210b41a486c70c3d1b2608e8d048d8b190c22840a98e5a1e8c36f80a88d83156c02c8175066a01e41008e2f0d921b1436087130ec21eb439986ff0dba0d8c0cc80f901510d6619d83589cd30e9468281231ccf331c732c03b00d5398e1b08e61815638b43964e5f892612342254e5d807201aa72dc03900d93966249844a8e4f1cc439386349caf0edc1f94e558af21662729c14702cd38e671c8cf89ca3155c1b04e47828e010404f427980a238f213ac27504f20b523d3ce471a0d1dce3d687730a111c9e3b087a6834f05f40d346c78d8e1c9a3d0c6350f2e1eac3d04e478cca34140928e469c9f046c6824e4d8afe16ea725c271034d3926199802d0691391e3338cf89c8b1b9c3784e4383be0b52720c02d08a538fe2af8dd49c7b0cd42ac843706c538ee00c80e29c73046466b47298e521c8228dc51b0bc138de6fc877a9c6b051c0714453866614c4213834886bf0cd41af445188a2122c2294e3388520d2238ec33b0e3938c602081471c2d0a162ac843f06c50a0e14182c3050938be0298079001538b63d186de9c570044006810884bf0e94039425b84be0aec12d4e29826a19c426283110d1e35bc0a9411189a6112a086c111003204322e0c17b0086063a2dec3b707dd14362e0850d0b79020e1fa83ed010602fa713c07f0139389618b827c9c47030c0854e218a1614342f047298f561ca41b04e1f8186039a70ec07f017d06a62b281a89c370c546d74711856e1c7c38847a9883a135c225470b8f521c2a70cc33b0a8e0d6a70bc07f013d385609e8137013d384e39587998f5a1e626f8cdf10bc138460bf81d900511a5634a85e09c1f006c2914e0d8ab60d8619a83608f3b1e3c3ce4e0b84620b52704c04901c5381e0be85630a4538162b1805f0349380e02d80809c0337e43a34dff83ae08326fec42f0f6a1d3e3d4874e9bf7177c05f83ee8f630cec1cd803f06b11b363d886cd0eca13921a3c333068d0d7619a835c9bf31eac3944df78912126c1ee4df580ba01b233ec66f0cf937be33b8dee9be70ccc294837f068d37c60eb82d49bdf183c24e408183ae020405f40a58186038a051c0a3001e02926f6c135061203cc0a94deb85ca165c3404de98ed61db438d4de7894211942704de5888a1b3c37940eb82661394215814281cb039400880ea80eb05ec01e8545049e0652039c075001a01ca6f1c05d00e5378602483549bbf139c3488ddd8f7a1d8a371c7a90dc5376e18f86969bb314e41a94dd78a7615da6eac17d04de069a103c081040e02fa6e9c16f096e059a6e8c23905a9373e118827e9b9b01240734dcb8d6a05ba34bc6750d2d371e19d8dc69b930cec0bd804b0051371e1ad840706b11e7e0eb81f28f171eac3c546c78d8e1e7a6e2c54700960d5a6e1c7610e4d36ce0ab8109003e02fa37ec0c505a91b2e36586fc810b04f404246ef9b661bba6e0c5c3042536fe2a085ba9b7b19d40d485630aca1a5a6ddc565034d36e60be81a89b6f030c0844db5817a084a6d9c7bf0ec536c605e8daf83ae084a6d6c75509cd36ae39286d98f461b623c2c7a30f0936a63d687229b4f1e143d187249b4b1d8c3a8c7bf0ea1368e37387648eab35d43b247538eda1d52367c6cf0ea5368625c83e29b3f0bac6c847078e0e1ea43744d9d8e461eb43be4d9b8e0e1ea43da4d9983ae083a6cbc6d30f711e4e043858b1b211b4636887929b070b8c6c14d958f7a1eba6c9c17f03020b526c8c1d703f1363e33982f90b6a1a1a3b8c66f0ee136366bd83249b171c5c373c7b30dcd362617881f28e0b1ecc3824d87867a0cfc24e47f38fee1fcc0144d85882e11126c1c4b10b221a026c0c2311aff075c17882d49afb04cc25881429af735d438b4d79882a12723b8c4b10cfd1c762a183588dab1b5438e46bf8d7e1dc42844d77818600a26bac7b30f6135ce38a8d718f7e1bba6b7c7c50deb1db437a47bd8f7e1ef26b6c2f103e91bae3de87bf0e291b4e36986ea89d704cc25382db028513a609a84c70606054a23bc4eb08ee13a26b5c58905a212726b4c3bd07d9) (q (ReplayFast.packedGroup 6 0x32bc3a581c11a191d2e0188caf19aa34ac3a581b51a31335601881cb195d1d2e0188caf039e358c29d8cd7032a33bc12683a582263352018c03100e61d2c1d28d63036e346465dc05f1cb91d2e018874b1d1235723a5c0311ace34ac3a5803f073601c402f8d19036e19ac6b1474b99761d2c6778d4100660f24039803106ce0e946a88d6300ae17c427e474b997600c47348d4100e60d9c1d083a51aba1d2c6b14d679ace07346b14d678cca00c26b2c231062e0a026b0c50b032533061788d9080ef14ec0c9403180ee00c2360c429069101de03b8d0d015b00f470c4077838606ac0df8d631a32335c69540319aa21b040188cbb00723584228807300ee358c05681b71a3102b61b38cef0872330402980771ac615441b1872b1b52017c0568d5d072e350438f8e6519a902b603b8d6319de10e41fc85f113b618242ea8dc480ef0d9c67784391982014c1d1835f0e5a1ccc1f88e2d0e0215740568d1900be0fc40d28e6503fe01da056c0530402156c05646c1806232ec054c03900b601aa018ccef1ac200c466080a900b63a32054cd511ac233bc0188cc106ce015c21c84510d82358c2a880a91c6e0d8a360c087073a0e8c6a08d5d07be0f244e240a980b607340db81c31a563464686879500ea35946b385eb1c0100c66778d6100f201cc1b3803102a21b04732805300be354468c84390ab6080405483628d833a2c67740ef834e06940ca8cb3032500c6039836719de35846a88451087204744a48d2b022e03bc66a80310d82346402f8e64806300ec01880331a1a35041268e918a8e0652747c21b12ed3a36036803b1d17045c66a4e89874201ca743c547032539d601e806a87cb016c73a43df87be12141f24e858b5a18226dcc20b0ac636e23cac20b0f2935ae18c82808f07015c3c1474b87921eb4392874b0be2100a03bc05506be201439687ab1c5a01dc6b54e8380660f2427e4e8189ca1ce43b244fd88061d243a38da91bf213f273fc3d906b5398602a8de1040a398273ec565034939ee0ef85229cf31df42b54e778922126c1f74e6789b605725d7c7ad07922eba728c4df02dd36ae2968079006607a40468dab068d2ebe5d784029c7f0edc1ed4e3986360b52056c0ad01e60662717c4df02d1386602e806a9c1b11846f94e058dce13aa700c5270ad537ce23389ce8f5b00cc3d64deb8a620d226f1c4db06320572005c00b015536f62ea83f09b6708cc0664d8380be01ba6b5c17d0ac6069c0148d07846e03323d1c7a319fa06dc678400b9c5a002a680c3b707b91ca62a88728975f1d2c3924bad8a7e39b23dfc4dd02b90eee1dd80848f672eb45d7849c89fb13f41a344058aa217c41b08e0108091eb61e48df286af14fc1ab47ab8916124c1f747a3839a06cc67b47958ac606923bcc4810ef11e3e26885bc8ef312141f740eb894e03aa3bbcd871a0d1dd60258e188edb01846d9476b82fa36f23b0c6791ad51c8e19d87228ebf17a47174285866a0a123aec66f1bd5050e099814282ab04d40aa46838cde1a0a0c3c173030d05160998144828304cc0a0434586660d121a5c3330695054e09a8152833305d40cc4363866a0d8a346c6710d191a4e33886928d1f19c4347468b8ce21a2a3adc66f1b0519fe337867e86cb0cd41b246818cde1a02348c6710d211c7e1c18d008def1c7c37b46ed8e3e1bb23a2c76d0ed51c4e3b687448dc31c4c37046c38ec21b0a398c7610e611d0e3ca87428e6b1e5439a47398f661ce215bc7b3056d1d063d987408e771efc39d47098f7e1c22117c78f045d1d2e3d1874a8e1f1eb438747038f561c0a35ec7ab0d7914263bc85088eb31ddc284473f8eea142223fc75f08fd1cf63ae847e8e771d6423f47398eb611fa1dac73f07691cde39d83b48e1f1ce41da47038e6e0ed2361c73d07690ade38782b6845f1c0c117400b8d86002a35ec6bd0015378602a8e509bb3017472e427986f209e26e2c17d1c09363e02c8e0c9b030cec6f04d0b86763762681c55f1bad081e0318206819b04ec06646138cee184a0f0c17f03c106960be81a4834705f40d1414f826e053a0cac17b032906460bd8190832705ec0c941a182fa06821aac33b06a90d6e19d835a8b1319e42c4423d830208f2210c33f0841063e0bd818e82bb04e40ae46878ce61a1a3b8c2e70ee10d5e19d835686a70cec1a9427b80ca09ea31ac4d90c69335e0328e3e997f0cec6e2472f8972363a391c3d706ad098616582c504fd07f60fe872f19ae017413085671bc601ac01f8471074d07f6681872300aa32fc3978cd700ba055c0358011021507de0fb82bd03f934262ea860899af1c8c66b80571a0534162f2856a9a0300d46844cf98afe16da679c03f074d1c8e13081b70e4532ce18b8d808e470984681872f19e6017c391836706da38e2391c72f19e6017c733872f19e6017c1308cf91a161cac3d687230cd2341472e8cb3005e34246808e75807e01aa6ddc5eb0ad5342e3978e731a16017c1308d030aa20cd41b18285086a335c1378dba9ce7017c39347018e261c0267cccf9039a0982738c03b1be939be1dd83e09cdb0edc1f04e6b80b601b2734c03f073637d26b4c57f1ad136ee397810f002201aa13dc17d04f636ea725c49308a938ce26d8ddf876e0fb2393c17d0e4d376e3b2874d8f661d32684c3330a5238ca3c1c3350f05) (ReplayFast.packedGroup 6 0x122416684970ec221cc10782710382073c0e58787089e2eec628860b17e51e1e1668497167e2d345a1860b8a76157c3938a60889f122424d85fd0922125c3b082d1058e21cc10782710382073c0e5844f07c600ac0098015057e07e43058787079a2fe23c3c1e912b9182e3058c050a5a1d7c1e6836f0f031e1c6e183468c17155c19a81e90af2157c3c48ba517be14ec296875f079a148c3c088810c161afa3c4c55f059a125c66b87270f1214ec530c5230f173bac30947898922125c22a8ba9170a2ef41e6843f14c1113e0258b6484e30b441638873041e1224248849b092e1d842fe8013002a0b34138844f06823be40e181bf164a2c2c2af85390e4e148c3308612889f09c457c81e9057e0b440fc849b09120f8c4468b0e84e317f401e8875007e0afc16881f9058e21cc1078b810922125c1388ef9038606fc6028bdf1ce6335c12f8c11171e3004227843b12c109c616882c710e617f401e88750912126c01f83e30076083c0ff802b057e07e4138888d167d09c62f482bf059a070c0df8271079a2d3459d8b430cc21b2e5a9825d085a090c52442718a5a15e409b89f50b321e043c387890f16370c36585cb0696061c2a5855501b6069c5b5827117052e065968efb0076070c0df8b8118a22fcc66b8b9f04be045c6234efb965a00f45dd4ef99df2012c01f8b029df32c3c01e8ba89def09bc7154b6580922d9409d8139023e044c5d28b8504de0422439c8731dee3be477d4efd898e3b4a77dcb031742073c0d2855f17653be677b8873174207040e181a50abe2c9259ecb3b02262cf277bc8731dee2cfc0e181ab169a3bb45a04ef78912126c2fe803f07c60afc16881f910e621d401f8ef7111a2ea277bc03f038606ac4ae83cd180a3bb45e14eef87962572776c55f034921ce244849b027a04ec6e483e30bfa00f415f82d103f221cc57c81b5168206942af81cf169921ce0f48873111b0f344ae4873961e06d45e181a50abe073c60245fd857e0b440fc8ef50bfa0afc16881f902760b1c09e8873041e05f401488750fb521ce4398883893612441fb487590ea3bb45a8487583ca07a45db4873827a04e405f45fd857e0b440fc82c710ea3bbc77c820d10ea126c09d8489027a3bdc0f4887304423bd47788efb005222342fe83e111053bee24d8491111e17f41f74ef5827604f477a4ef99dde0afc16881f910ea126c24483e907c2220c77bcb41035606dc59f80771699220e09d813d03d2220c5a483cb1b922f240fec1ab03f93bd60c9817b0a2200a2779c3030649220e09d813d110622140144b4996920f2c1e38b4496932d241e68bfc97432e840d581c1160d2e865d081b516053bc677881c3036e2e82778cbb303562f42777c2bf05a207e409d813d1dde00a45a8817b176e07943eb4eef857e0b440fc887517aa3bbc0d58bb69ddf14440c94875827604f40be80290a2221d45a88eef03262eda777c1e50fb521d6244849b06760f8c43a81e7110a3bbc77881c316993bc6244849b06760f8c0f388851dde2d141e38b49057e3bc2777c1e706760afc24483cd07962ff47778c051de317f4447858f112219643434eef83ce17b42ff888e90eb144443a81e90fb521d60c98b3e90e704ec09e887510e600a2776c1e7167d3bae12781908b4b02240a2459b8b3616942914ee9867e1132773c4a51b1a1a026dec40f017a36f2385c2ff04d20c9438587188b0b19e42c2849c9dcb05fc0be820c9dc7129c7464ee181fa040c0144edf898a19c409984a70e713b760ee82129db70cec19e83da959b130c2628acc9db31bbc23b4ed78a861c741ac8ed5812e053a246c493091a113a769c1551da31bbc2724ecf8f7a35c41888ebb02aa170c05383f69d9b134c72583f69c5318ac0768e289caf102c72b4ecb876e0f8a764cd3519360dbc6a24e4d8bf23932219c41708ba10ca162c4d307ed08562ef8211842a0b141084e998c7618d23aec4a31d321d72763c5a907b53b16315827e9d8715940d14ec1883a033275fc06303413abe75787b49d7b171475dc311099a1a4275cc3bf01093a760678e9c8a37145c28d4eb7895a1a0275ac0a71b813ace256875c9d6318646cd4eaf8e9e10ca712c19b1c4916762d3859d0a453ab6182868e9d570b8430c867e888b1d0c2224ea98b8a1a42753c23104b13a9629f83588e271c4c1e74d9b85c2366c33f4ea38ac6068a750c7bd0d213a7e0f9854103293a7630a82589d37018c014467d8b1e19f274cc7b90e8a138274bc3110d1e3a566b781549d27021c2c581f89d1b03540a14d9b9b36091a745c25d1a7f0b2c0fa47b78686116c69f47538c661a3a3a1c7530f891c4e38987b887a31edc3a183d09d1307cc0ed85b69b8b011c6e24e69808e063a700c0ed0c560a026f5c53b0321375601e81929aef01846bb41e183c20b526dcc0631b71371606380e09acf17f42bb4d63885a37aa3cac0630f2933be0238cee8c23184411e4d5d80ca37526a8c0470a8a094c0ca41e18b0e07826a0c0c3049a039a695c5471a5534662a38d189a570e4c68cc04b06b1343627b84748e4714e41ca87228e3b012438e4723808a1c8a677c53b19ab09340ca4caf8a660d1a3a5c36f06c10ee61dc8588874b08c414040318e9633546b18031195e06d40e581c11a3234ac6868cd7008e0e946774cd58062073c657474b8062))) (q (ReplayFast.packedGroup 6 0x14342dc851501a517f65878b2d0c0614d416882c7089e17f4583820f04061b2c7758cef16622bf42168a45044e2a2a365c6850cd70afc1668deb1dea011c12c45fd857e0b342af8deb1dea069c312804705420962227cb03037e199c5854253805617e4129844f0a6a17f4726460b8c160de41b78c008c172fe41c28c1a8bfb1574069444f8056094c0298b250afe06d40e081cb17a22ecc5f5817d0ac6150477a844f002a148a129c05305a20afc0f982530bfa182c5a6866b187e06d40e58bd117d6158c6ae811b173119ae3358563036a2f42335cc1f00a2194462b8559036a2f443ca81a516ba07fc03c8e628c1717f4305866503961e1a305c64f092e115c248844b0aba0afc16881f3005615040bd85f90afe0b3432c86130a4619ac3058d03081a202c35ec80508b22002335c55d00560afc16881f30a8217e42bf869901a616da305c2d1058e17841f4820c8bfb014c01582bf05a207cc09e813b1b9205ec5878b250bfa2c7c3058029008e062457e84290c9e2c7c58a81370922125c59a844b086e2a7c06a8a168c1717f42ae8541002a182c58381a7032a0a84327813b09220b1c16684970272112c08582808c1700542fe8b1f162a15042fc8491092e06543058b35089610dc484822b036623341528b0a8c17195c0d98b0a8bfb15742a085f9073e15da129c13d027637241298b15161e2c941b58665163d094e129836f070a307c3328c1a84a72fe460283790cca30020c8c2530831014e029813b027a06442fe8dc90c160e1c1c68bfc8c172c641bf8b0e8bfb06440298363071a0dec60a419180a60d9c01585fd070e0dec0c88bf88bfb014c1b3802b162a0db458781918a7e064220ccb0f06da2c52129c38706f62fe2029c1cf04a62c7c3c58053165a17ac20c8b0f15f22ebc58c452f893612441f6445380f23982029caf9036e07345838b0b0ac606943ca87271aba07fc57d8b35160201e42a780531cc62c5220cc13b027a1062129c13b027a094c0e78b0f083337241b1c1c316050d2e028836284a7073c1294271827604dc02380e284a707342948af9161600cc0e181b716062c1c129871f08a62bf46a88b3084a71c9c59a854f0e4236a46fc877d0ad617ac59685631aba2c043c18b1481d3094c07442438afe381a0c8c3d506a5061e09d813701c504c6206816881a7101c2bb402b8bfa0afc16881f9093612240158b5101a60f8c6048131165200f443a8bb7030e064461a83a3038631320c8c3c912b9061e611895b06d60db4621825f189905ce3c58c34826300ac15f82d103f204c40e78c4c826307045db853b036a072c0c88bd517de157c15081a681a7012c01f8bb703822ca2045c121188500ae2fe82bf05a207e424d848904e2182c36581e902620d2c01f83e3005621cc77c888d0746070c602402b891200fc01d849b07c61b2c0f4802b079a297c0458b770e062dc2045c13701ae27d2015c03f007607a40158ef918022dbc0458b4914ba11a452f408b8a5e05cc0f48bf9038630140458187037e090c5ef86611819022e19a86f90df61b641f48b5700f20154045895f01a61af21a5c2bf05a207e42fe860b0d9610641a583cd1df22c3c33586d68697182c13885fd057e0b440fc86cb02620d2c20c8b15163e07a401587031df22c3c0248afd168a1bec36c8b55011b01e40464703893612241a0836b07c6297220cc5fd0c160afc16881f90d960d2c24d84890e060d041e683e308311c0e77c8b0f072a1b5e0e18b2488330d9c2fe82710c160afc16881f90d960d2c0f483e915f61d8420c434b83d20afc16881f9093612241a54419826e27d458780490f122bf2098c2bf05a207e42fe860b0d9607a424d8489167604c41a5c3e11dde2c62098c60b057e0b440fc85fd04e22cec57b84570d9607a4015849b026204dc244813907f229841a083330a5a0f341f1888113ea287c27b83e914c62bec26384a709c601e43b1808d0dae1b643928b1506962d9435e84190e7615ec3814a61857e0b440fc85fd04e2182c59d86cb03d200ac77c8b0f02e6012457e8b45162a0cd45b283e915f601e45304b6580aa2d561f48afa968b14bc0f48187037e070c1218b0b164a19845984a6194c22bf259dc6cb0936122401f83e316761e2e09b81390f152cee01f81e9111b2d244ae487383d222323c5c4f702d11e2606b8a5e8d972be401f803d007621d459f81c3169a196459d8b3f168a0afc16686ca8c17182c13881cf169a15745a682bf05a207e40da81c103962d0459f8b43034e14ec15081908c1709c42fe860b0f121e2c43981cf07d22d72439c1cf10e630140258b5383822eca530c6f90df61af436c80d1011521ce1b787608f17073c60f4789893612241f0860b03d20afc16881f912ba0f2c0e78c308c17070430547878cce2f9a335c3c11a15182e3058067174207a42fe82bf05a207e424d813b091204f46e480470a7637ac1f1866b0f0e3bac0da8bc316d22f6c1e6842d14bd1e1e0da8bbe8cd70afc16682890cd5182e0e5860a8cd7196412c460b84e215742fe82bf05a207e409d813d0f2a06940d3866b1b9237ac30585cf1a060a841b38b5517be1d861e68daa8cd72e9466b8b850cd6046c5d8460b802a0afc16680470a7637ac703844f0c420962227c2cd092e1c9c3c542718bfa004c00a82bf05a207e424d8491058e) (q (ReplayFast.packedGroup 6 0x310c074808b1812308c2a8852902f60d9c09d82bf059a04f409c8b7f006a1b043908df90f062e7402e80290a22065412c82a1021103a60168419186a05cc59483a1188601d45f780e902462dfa074c13b026e03a21acc11b173905ce01680670ace022c0b983ac840304845bf408b81162dfc02482010117106461a802d072e2ca41c9808a8403061c5bf402d805a01cc594402d805a0f5c626402d84023024016800d03922edc2a3835887af0804604802d001a106461a872305a20afc0fc81c100ee2eda100c02d0402017c0328b29173a073c0e081cb189a2edc37c8bee840308043658bd484032f541eb802d083230d41688491058e125c02d805d0f162d841068c23173a310c226820108722a1a286c12517dd0f5e611836b188605ce20c8172805b00ac611850d189a106461a872d07ae30241b68419186a1cb41eb8c0907821434626852f0a5215440168703068d1cb616882bf026e04f404f80a3008607d2381c0510e4237e43a5450d80561434297ce5b16511436381855f034e00ac0e081cb176e2fbc021853b0542065220cc50d08322d441fc82d1057e07d424d8137091204f4051809d008a0f6a286c41916a20fe424d813b091204f4021850d07f2126c24883ef00b62ca42978703836a2f5237fc0a707dd14be1fc849b092214bc03183ee8df333bc0898b7e8a5f10645a8813d00860fe4244849b027614366e483db1c291066043841916c214bc28686cb836a2ca2297cbd500c6014a286c41916c2021c02d802a8833029c1fc8e76880b13340aa439d8ad636743d6435f89620b9c34042679ae60c92129c3730809080e09b813902cd05d60da81cf17a103460e58bbe8017014c006800b15f6018c0ba82bf05a203440fc8077174103460ba805300162bec0318b0700c20b441638253165a083c101864f01a1094e0ba805300162bec0318b0703662c2c0cbc01b003a1574129417580a6002c57d8063160e06dc59240d196022c1c58a8491058e0b3424b8b35050e115421f826714fd002e0058b1480f30f0c39d404f88322c92017c137027205a2005c00b163e029c24d8137092204e40b484f707dd002e053849b09220fbc029800b160e0194580843908ae124424b844d15f20b4415f802f03fe0814596804f03f22ca40f48960809f014c2fc85630afe17840328b01003a0b3424b8ea3022e2bf40278b2503862c0c2a08d511c0e1914309404f8afe158c16382cd0a6a1b2c7038639050100be029800b160e0194580843908ae124424b844d15f201e4053804f05a20b1c017819b033e084c06885f9015638b4396836506be15441b38b250a6a15da068c43915f20b4415f813903f22ca40f48a5301e6288a017c05300ca2c0421c84570922125c226897680170cd457c8079014e014c027800d05a204dc1638175032e08041068ba1036e06cc5928b0b0a7633bc0ca8afd049e00bc598842b13f2034400541fd8c76112a0f2c11716d1014e0298137027213ec0b441838f2a0fba029c0530a5e1e5473b40d3807a3bd2029c0d30a5e3bc401582bf05a2034c0f980530dfe37dc01f839d1d4904c62ea820e81a7126c24883ef01a604f409d8dc9093612241ee8053005604f409d817b007a00a428e85410936124409c87fb017e0fb42ea85b710220ffc355880a81a72f240298e7503f9014e06980531632126c24883ed07de06d43ca8bc880a700ac02980d30262126c168813b057e124409e8183078207941f683ef0dfe07cc6e487950a1a0f240da8bc28a1b06d40e081cb16822cfc5a18cef19ae2cf20f2c1830782014c06981310056126c168813b057e124409e8af907922c3c6e481f30a19060e015805301a604c429a849b02761244244813d0df22be458a8183160637241ee8b0f00660da4297857f0bea16dc1f78685166214c41a387211bf2363c3ca8b0683070afc168818303e61be4015805301a604c409d813703ca2bf429786ff1c1237da0f2c0d3093612441f682bf05a2060c0f98af903ca00ac02980d3026214d409d813d0afe17d42ae86ff0b7237dc19d857707320d3c58f8029110e10ac3428b308df7170c1f646f981a6014c09881b50396126c24883ed07de1e543338bbe8a1b1bfc1f64131893604ec244813d02722d345928c31183e0dd409886f903ca2ecc0bd8dc907ba0eac46d8029008e2dec0da81cb02262f442868bea8df32d345928c31183e04c41ba849b027604dc244813d03822ecc0bd8dc907ba0eac5058a5d11b600a4023818916f6035454a4131827604f41e4813118091b2e0be825288a7133474b42538a6a0b3424b857f0a46198432b861281a7014c0698b2504a60b4409d82c7027a307c229820f0262307c5928c0506de1b2c3c583ac8daf072c5f546cb827604f409c87f30382072c5d98beb008e2dec089850d9dee2e62229c05301a62c941298c51169a04f409c850d180a0dbc22980bf16b9143609d813d026337245a940d381a6094c44140d3827a0afc16880d303e600ac3018253026e0b1c09c80bf041e04c468140d38a1a034a335c6b702d1143609b8139081205a21cac3950a1a256410e89b08a1b086c1118964872b254c1ca897a81a7199c0694395845225ba069c50d00560e54069866b0bf9143601586030d0a14322fec1c103962e921cac53507aa0e541a940d384a600ac29a86030bfa) (ReplayFast.packedGroup 6 0x7ca5f5c45d1b092f9e321810505012f7e02d8e6697b713346f64bd5895a0f2c3404bd180ca3b325e6c09b097639b25e4c7ab08992ece1188b7f196619dc5d94bc385fe0a4c1924bbf9afa1dc4324c0cf0c9106a626e832103512ef616e867e9777192c34b4bb78baa36d25d9c23119660c5c33c8a1e942f0bc450b8254976315d41d74baf876e0f8c5318d18975b077c2c44b29965211325a4c62b0c6906a60d48b4915ed2ea6342825a974b29fc3e3470385860b2c3814b9f9ade054a5cec7b31c02054a5c7c4db0baa2e3a5ccc48309260f8a5c7c0bd1cad2e2e0c08b3a970f3aec75a8404967b177c59e4b859aea1b9c17884b10f5a125c3408b8385963a4a5c0c67903b60b525bfc2f10316189c12b4b7b8b86029c2698e569663026c5984b5181722d425bbcd750d011e9605d87a496e304ec1198d7e96d712c41738b6b02852d0e05b8b4296df037c76a4b6b9b2e1dc25b4c1891c2d2d96306817296c301940d24b5d9b4e16625abc0dd01be00a25aac2f1059609240f94b53884212725a8c0b3005106a60d4876b00c60e5a5a6c47108a12d266dc876b00ca05725a2c2cb057a095a5a1c0b100512d0619e83f687ab0f541d64613846a184a0b9c17300692cfe12b8259008e064a59ec31f1b6116261de8588967708cc0144b3585e235fc6c982350a452cc625d814e965b022c12e46498c2a0972322c6490c892ca624983ec960f083c58382129633364c73d82d4960f018c0d34b03846a0b52580c33b074d2bf650b825c95f70cf41f6426784ce37b257cc3af074e00fc70c4af789ba0c8434b46458c8a148a1dcc1db07712a7e20383de952b18f431a4a8785fe363253fc6d50649298e2038e6c94c30bdc04d81f894a70bdc04d8d90948b0c6416a4a238b1e3ada50fc5230c82067413f4a17859607ea320c6390c82148a505c5cd0ba2148a4fcc2311ad5233626983f2911b0bc40c585d383ae07d22e7c5cf0ba6148a441c3691d050fd633883f491030e8c6c1478785ba3b9a3a5c5430f0d1c8e1878ea88a9b0edc391452f898614ba1b1c54d06c50146028874a90eb0b7c746487380c2331a117c179045d1c3e19b870e876b0cdc1da46c3866e1b0a39bc3370e6d169617185a48f6713343d9475386161d4a3c4c4d10f11125e1738496891312cc2444037806e32ba2e5c4a91d550a161c28e40806b00d46b1405780ae0a122abc5e90aae08142bc85ca8ec3136c3b043938a860e4a3f9c04b1d0d167e339813705f61a1c2d7859f093a106c29147bf89460ffc27345a5895e16923d9c3110d1d1eb617384b10dce35d40a18e9d0ee11e2e25480d705ce050a3a9c4c90ea51e261db840907e51e1e1a984bb1dad1d8618e80bd02b91cb626284e48e472eb41ee47038466143237cc4c3094e139236bc1051bc51b2e6f281528d8f132c07a81528d83118423b4655898e19c427383f50ec6170c6b88e1b014e05522fec4e50a673774347452f88b23612286c20f042601fc74d449b85e234fc12b449789620512244c3b708120f82227c1450dda1eec340441980923a921ebc40b1cd90e5e19087be872701241ad43638a4a34120cbc13b027a065a1acc4070b790b1e1638c1b182a0df45fc42c7858e30041b88bfc858f0dac1b48c2c84e30074707425f8a6a17d42ae8576840316dc04c85b88347036406b8924832f05ec021802882eb14fc0228e7e81a314a41a3402d9b5a1a02015c02b0017034400581970116014c0ba80630059065e0e78b52805b002c24d8491032e0fda005c0d1005a002c592808b06c5065e06881750ac6061c6ae81cf03822e645d985410116014c0068195049a044c5bd4187839e1b5a068c201011600b400581a3032e034432a81cb030d068e32b81978346034601682010116002c029806501a2065c029849b092201841fb41a383460804045802d0016157c33380d08347199c29a82010116014c0068195003a00b4005817b05a20b1c16684970502034403181a3042615fc29186210c2503460da80d08117010c0454201805a113c33385fc83cb170c1fb41879716046c5f341738d8e393a069cc1f06de3012045c54103e2064a016c02d00ba3764029402d84e2061c12f81730116124424b81e5089a00b41ac820100be014c0df80d317090d6602f849b0922122424b8053037e034c3d9420180be080402981bf01a62ec2100c13d0276017c0be802908722012016c201036600b2100c1b3170d07965c58b6b022e2f9a0c3c1e501162fac0c381b317a107960458187039a06dc5df418780be061a045c49b0922022c0c3805b00be01745c381b71732065c1fb41879cba014a069c1f101a5022e045817380720034029408b811601ac24d849101d3016c1f7408b80e601ac1d083a300be061c01681b716f6045c61f402d83ca2f32015c139083230d40168367011630240158bb7006e14cc0748b2907420e8c6218c4d184615440d881c717aa2fbc1008b9d0f061cac6d4817284e300ec0c342019dee38620b9c13b026e1b045bf803b01c503a609b813901d2310c0b4841909ee30d2074c359005a019c0458457075a00ac5db81af038a2f5466b8bee805703a40068043005503a60168419186a03a462683a3073e2ca4621817319de14320b9c02d01d2313420c8c35073e310c1d18201165103a61388419186a00b40b98b290742)))) (q (q (ReplayFast.packedGroup 6 0x196c33486b50fe6096c02484df0c1214fc6c6835a84970bc41254f6f894612844744d8d876e0fb426d816e9903119c4a345fd898a17f250bc0df012a06240268a170cba2bf263ccd8d18f206dc0e68c7498f3363463c81b319013db625c83da96a708cc5a94f6b89be3da635a817096a70b3c11a8b529ecf3d94059816e9ecb0bcc5c5825904ae05ec5ab4f6382de02f479f4f619ec231dc0d58c6e9ec307040da8cf49ebf12ec1ed4dd58a823752007c00f001a02fa7aec9a7043e25c250dc4a5094e128450d4ed18dce1692745cd431aa60dec64c423b85e23a2a0f5c1eb047538e629f83528ddf1bbc0a94deb898e3b440a94cf7807a39aa0e4c675046238e20dec157019906c667b8f5d037a06c40e48dea9ebb33dc0e881bb1bd506f663581bd19e133de67b8f5d035a07146f54f5d9a2606bc6404cf799fa33dc0dc8c7095fb0bc4022804915f934fe03080631a7d3d6e26f81709eb325cc10d895c9eaf12942518a369e8b12945de4f3f9e8a3cfa7aac4a509462af259dcd9316760b5279fcf3f12dd3d4e2d6840b17993d4614987869e9f35d4759484b90b6212c759886a9e9b3acc4a74f4b894a128c2508adc9e93053c014848301993b4e26383031da53d1e24983f69e8b087c11289529e87119c4dc4f4185b20b744b344418986110279fc21912b13cf618686c684eb172c4e84207840e09d22a2c5450c513cee79c8e2c83c3007c11b81e09e73007c00c80be9e6f0fa41d34f3589060442598c2f716611a4e18586929e130c5c7844f279e4e3992799c6430215036e11680da9e63011c0f94f2f864605ba796c1050ec13cae16e86809e5318dc20d844a9e4f00640734f25812a053a791c2f905a93c862a085b681b70b7c06d8f008d2f0c6c26c8f1f0bae1a5a135c28f04d53c7e26c85230c8a176c34b4f1d8f261c5a78dc28b1d213c1e18a82eb1e0d32be1888cae974b0c145d2470b845a1c2a78cc31d017a3b923dbc6330f6d1c2e145870a847719dc11d82d4970f35c43de8b869b37186425480d91b351a4e26486929e2f0b845114f159e02365c2e54a7f85ce29fa789c2991bc621d253fc7c10f8e090453f424787d2399a06dc0db048d2eee01c809e95630bfc1828ab08b530c6c5dd43d7897216a41eb424185ce0902788c19b04193c3e139820c9e1b075c6c881f500863c2e29d81949e1335c43de8b9d05962e1a783c1d70f261f043788b869e0b14ec0fb4f03896221d2780c2df0956036c0a14eb18962036c7584eeb8ec209ec7754e9b8dce1c5c748c2ff06491e4e17384b10dce35d43c94b8786222e1a3c9c4970f261a026bec1d7063a3a6a383c04b1d2109063738d751afa09043b842478e0e091a341c4b105ce1a0c24b4ef9838607046404c158086010412a40a19df230540504b2d828e2cb20cfc19f029d16062c083f69dff029475a4efb84b2011c12b4ef9802e00340504ef78046005404e4ef5899a0c440a9440586221012778ceb5007a0952657c3251ae62f6a2efc4dd017a177c65743bb83ba02441dd4bc989a62f22775c0bd1dd53bbe2e180a704213bae2ea82109dcf04047124ed78a7a16e20c6c0df031a096a5d2cba50d21067e75b80df01ba2d0c76e8211033e00a276ac1dd1d713ade0bf817d041d3a5675d8311099a3a5275ac2551c9e064a349c6330d2537de6fb86909d5708c43138621143d390e33c8e429d5317642ee852283a71ef46c28671061204d46b887bd080a099405386dd03a6084a608c257008e304274ec10101f600a274dc0bd0ec23a1c032820c9d2f0964749c257008e0292132c30b099a1ecc1328152960719dc5814e8d8082010c12d4e87842608342b181a696df12ec1798b6e9d07399472e814e9cff107424e4e7b89a632ba73bc6f30dc604aa731c17b0302095a5f3c31917cd39863d78680973b13341888d710f7a2e72727c2550a8a0962726c62b08a9166e1db840b07e617342cd4a4584622912592c4cb08ba2c92720c2570a822cfa071c0c701c538ee25c85a90d0d38b603081089c57135c0ae4e0f8c7a0a02700cd7b0ee137de36987c48d071bb43414bb1881e2ec26f5cc7518d2071c63c459b88160fcc2e885230b36150c1ed4de589ba361a6f1cd8b06491b2e26586ca9b8712ac6e14dd989560b6c6e1c0d7028536e602d805f041936d626d8d8684970b2c12581f497bf38645ef806a9b5b0d6c3ba804503e536ae076876097df0bc40c48bee9b4f399401d8e3a9b3b023c0424d8d8396073c0da8d129b0b170c75d4d6f85ce35f26b5c41b0c6e18843094b9f8b3a16262c48522964b105c3654b0b862213345cf8eba830f061c59281cd1615358e1b68c8e98130c446044d3f846209f2685c483029d2efe1738bbe889f0b9c258844e8d071eec3414d0596a2399a677cb0d039a2c9a663c481090a0fda657c3b707ed315e24c83f698a3020470e81f8989b134c1f64b2989a62ca2623c0e304a9310e2b28063034930fe02d806b001e02fa07cc4cb06221d4c07c8b9e8493092416a4c3585e2062406f8254986308c431e827e984701740874b8585ce2e1260fc061010130260eb820d1b32029c2e18c090809306e02e805b02b93056008810e982302943b04c0d817a386a604cd6f1d7530162648722980338ac70c4bf983ae2eda5f9c31d1afd22362d3888c976f0c745db4bef812a) (q (ReplayFast.packedGroup 6 0x19dc3398545849e15127b5c12116f93d0e1b38f429ec713ec6174f518c9e2cda7a4c6651dd50d1e1e683469e8f0dec1c38bfa9e8734647674f0f86da34645884eed971a046c5f44eeb9dd62c8c60e836f18053bae7758b1106f22fea775c36b070a2c5a772cd1917f53b8e238844a9dbb2f2c02c8c169dab19e433b817b0676151c29145538aa2154c5e34ecf9842301c1b78b26981f14a42938c0e9d5f017c01e806e9ccf0ffc2c7802c86c30d844f3859713910d862c98591139500061b483c70a5a0d8400083469cc715742fd85769caf0b2c7874e478e5a39166f48e909b9717141fa4db185ca16440164d818dce35d43a280eb0ee1348606b8d6f1b4634823c0c3a11cb51d7e1e680330f021d7a690c4590df134764de83fb139108462628210936f10044db4d178282368c2714d0981e60c246f54cbf896e053a656cd6f1c8a054a381c2351d521c0a299c6250a6532ae25384a1125d32a62e586191d5d329e0318eec98fb0c3c2fe4c31854230c263dc31d1b61094e02a82528f6f0b6c3db4c5b85be3b8a168c0b51da90afe168802b0b160afc0fc4655862219522cfc4bd0b3d143675b850c976f133476744fd86d213f2016c4a500592eb61798b57171609725bbc2ff1ea12d06321844a83d713140f584e495070c1418082ff15052cb67bd8e8b19120dfc64f47eb85ca19fa3dbc2e31a2d1e4616e8b7688bf117c23288f68f1b123c1f746ef898a131c4a8465d9b2e3aca309c3030d8d18160328e228b9b3acc4ac455789a611322a5ce4704a9122e2458f4689371bbc273400980120fce26f8dca815f0c441fa40a188d63d0a026c27b089500261f980af0012028417885f707d617fc2fd84db009a19a42de87ab07de360419e865b0ca215b43098a0a87e702bc00485ff0bf617dc05084db009a19a42de87b6815f013400485d10baa17ec05787eb18f102be02680a100122ec417885f707d617342e885ff0bf6136c32e86530b7a1eac1f78e590c260cf42b6852280130134004860507e1002602684db1cae02841f98bad0cb619a424d8cbf031619945fc82f11cc6194435a8b4102a20fdc2498613173e152c7ae8a170012073463d836d18f900266568cab1952316c6458ca719260814306852b0af20ccc02a85570f1a1e443b986e1001202ba50bc1cf039634741b78d2087e72cb4050804d09b60fcc5fc8bad0d6a395c5a082f11b020fc430283eb0ada0fdc2498bb7142e3d74232845f139d2ede6b5844b0c7e2e7a2b6c6271a110fce5a082f10c0e15b42b8864f0cb218041f983eb0926184c5cf4b2d8cce19740508bf9009a2eb435a84db1cae2edc3028e59165a285a72ccafd06a934260c58548973f148c0ed8b9e976f01341f84bad881e0fc250bcf5d1ef616266448f7d193d028602680a10c0a17dc1f8453385ea1a1a108c53309cd07ae75087628293131475640a19ed6162405085ff0d6a136c09c804d05e607ac32d8f3f176e08443b0831d1dca3b7416582d300ca052412c41eb85e6136c02685890bfe2d0430386b5014204e479f8eeb176e08443b08bad063a3b9476e866d03d60b2c16980651d56043c0a480111d69162635a84df02e21ad405084db009a0bcc2c48a1696d30efc1f745898ae219642fd8b3f168208d42c44a179a123cfa3f5cea3034a0c640808e6683d7136c0cfce5907ed02861978f5b0d6a3d24334865305421ad417984db009a2d0472b83f7092612141df844b03d63cfc3b0831d0142067c6ae41eb84223cfa026c6b503d601342fd879518f11ede1d783ab0cb61dd424d43eb82f63e0211dc2f103ea2da40fc41eb89be05bc7b182f1009a0fac2e685d10bfe17dc34f84df02b6055c15086530cd205c42288bb1179a285c1aa823b05a607ac0fa423b89be05c45e68a1706aa055c334865308a21974150815b017202cc09c82f11b26052411d81eb83d6200440287eb0ff61fdc3db881a9ee312f43434f638d6a01347a4c5d51e7d39f618283f49b5b018c73e4d8d891e12641f64b07859608c45834d1785ce296a522c139148933be3fd83fb0fed2cb62358f5c809b1ad426f804d02dd2bee67781cb039e2fb2026c6b51ec6137c026840b0b5a2f340b8404d8d6a3634026860715f6055c0ad80b9017a39f463c4afb817202f4150866903423d742358d171ee107ae0c5817b017202cc09c82f11e922d440f58522809b055c05c80b309b61ad47b18d8d09be2bec6d686091c72013426f817102ae056c05c80b3017a39f47c281b0809b1ad4178865d02e23e140268b8b165a07cc0bf8f48809b037c04a804c9f0b05ec04581891e9136b635a86670cb2180424d81891b593e0e16d81449ef73dec69d836f1a953e060bf81f49eff3dec6448f7d86da32427bdc37b070e34ba7bcc9cd07f627027bbc46713553d261798b5717163d227b1c6b51ec516262b685710cb2180459f8181059616227bac3fb12b539f675f8e7d07493dce25184a113853d367a6893a9b0332fc1a98d810a86096a0a4c1491b0e2d5a7accf591351345e0da81cf1a2d3dc663b81b7193d3d8e26f8f629ecf12942508ac69b5b05bc05c8dac9583119c2308ac095d7119c2308aea9b5b3d9c0b84a0d894e128c2508a0c9b1b103c5d885750cd2196c1d58dad1b192bf60258afc9b5b0bc43048e850a7e36b43ba8b449b1b103c2ba83ab1762) (ReplayFast.packedGroup 6 0x30f42a28b7480af078c1a380050002000c61985291dca30dc02b8c390af217941388b4b079a2d741424271800200140018c330086073c0db8b1b1796086602f806a80af00040028c37068e000c61985290aa23b940e781cd036e17b458d8be5179639cc2b18c3d1aba2e542b58e3700ad01560e781cd163601d45f24003800a363400080050a7619e433b817b0aba148c00a86790cee15741388499091e0fbc3ca8bcb036a01ac58d4001868e00141ed8679093219dc247867502f60e7c000853b0aba09c4291801500ee000c2fd85e107de1e5405e805517ae06d40358b2a80ab0b2433a83c711e6302442d40038cf219cc2fa85b680030d1c00083c70792198c627808b169d000600283db1dca000430d8663189e0d742f78ad306960eaa000c39f000a0e74000808b169e195c32f8b388003178c1cf83471dca198c627800116be1e545e981b506962c9a000c52d00aa100c27e87490e8e000c3648da91bf21b6c00080ab0a0208642cc4663873e001424c848f07de197e3ca81b7039e0d2c58446578932123c37f439d8cbe0d1c2f1839f000a0f6c772808705a60b040fc8657073a313c5af81e90f2a29745e983a7036619a45f6465f8bee0e7a1cec5510a520e7232bc0551105186e33c86731e41151611f8b64868f0d1c1cfc0051b190d1e1cf8347180e14ec33b86790aba1e545e28271036a39d4588439f800a0d7624c878c868f00145ff8ee50aa20d745ac83470e621dfc77281cd039e17c45f08b1100ea303c2b5435d8aa200145ff8ee5039a073c0db85f117c22c445e2803d00b601d43938c0f182615ac3bd8df900ae198a1a5c05b1ce90d1e02a87a6868b15746c6428580660d1a13cc499091e03a403540ad8aea2c02002c345073e02b40028b270e020e7c0028c07015a2c9c1a28c55050a1c846fc827918b204943298bec800b02b400281cf162100161cf80ad0cee19cc57d8545073e0d140568457075a154457d85291dca19dc00285410cc2073c5998aff084e06dc01a88dd161236a4121877d1b762cba002c345073e02b42a88afb066a3b9430d834b084e073c32985ed000a2cda1a5c1cf165502b61a2839f007a02b46a880750696195c1ae81cd16d9195e1cf8345007a02b403a8c0306950d76772839f068a00f405680750696154438f87211bf2195c326835d17e9195e091834486972fb470c811d173502b61a2839f0696195c32f80ad1735197e08e8bec8caf0d245be80ad022e2e6a1a5c34b0cae197c3298345036e04745e0465f869600f432f8e19171206ec5c6465f807a0d147728663015a2e2402c834916c61ca438f46578696195c32f46639c322e4232fce7500ba06dc5c44657868a115c6078551073e3b943c187310efe15ac2f18bd90cd90d2e02f8e74868b0d2c331865f0cc60d2c1a2865117ea07440dd8b370cae2f72331c345073e3e1c620434b8cd20d143298c4a869300f41268f26868b0e7c4de85e315aa0d141a48c4116f20eb21a4c66915a90d1656a89bd0bc615641cf8ee51646198c1a28c07181e15ac3bd8df900ae2e444b8834916210d163318ee5172e25c45e783451f0a0d2c30dc1cf16650d2e29485e30ab210b42b5877b1bf22bfc1a4c34b086a34321a2cee513710016294860d0ad61df46d487991c920d241a2861b000a2caa5e7c39f172e198c7728c55137210b47c28b7c972f123c315849508aa3432591c9bd0bc60e7c6208ad516f2073c5914ad5937a178c2ac839f1dca312456a8c4117d214a40dd856b179e1dec6fc8057172e315c0e88eaf1645315e05683ac95ab2b541cf8bed15f606cc32b8bd295ab31244de839f0a52178c2ac8ee518ae06ec2b5877b1bf2015c56a8afa98af2bec0db83a11d5e2f0256ac97115a931265f0839f039a301a601c1cd17c126f64de8bd98ce619d419784fb0d7526f64de839f00e62bea56ac657171126f64de8ad5073e310433c86730bda101c7908c4495ab0e7c56a89bd075a197c5bcc03d180614a42ac8ee500ea31242b5877d0ef636a46fc8f8100ae2de46a08b96937b0e7c4de4ad5988226f61d0866915f525c601e83a11be919860238cd48cbf07345f44657807a0e846c1439f8cc20e7c32f86570a7619e433b817b0ade148c24784950c56112c4028437087e2e5c0da81cb179e335c5f446578cc20e7c32f853b0cf219dc0bd856f0a4609c400a8f0b12e2195c4de827b039606d45e049bd83963bb24b8cc4b12e2069c150812517e925c60da8bdc8cc3198429d8d671dca0b4c16486071a06083c4b88675138217144de46618a76359c32f86071a0606d45ec465f8cbe0e8c67b848f0a76359c62b465f8cbe3d445998b110a763b9433c8677091e12540bd862b0cca2c8c2258427086e2b5447b856f0a45197e6a8865f15fe2c8c330812316193d1e33c86730c0616da7a1cf4306ea0dbc5ff4f4396360da45884d678aba359a772cee51f120d9c68c8f4887b7126424383dd01160f6a772cee51f123d0a787cf47162e0db45884ee59f120d9c7728f0f162d3b961b3838706f63b927c4c36700e53dae7b58f89183a0da46174f8986fa0dac60b4f6b97f62ffc1b88c02831f0b4c160818f032a15040fc47019aa23daa0ccc7010331163620387f686bb10dc1ae40058b1a00143b94f878ca231627c2c0471a813e061b680349c9314a41c38e489efb))) (q (ReplayFast.packedGroup 6 0x23e213cc33b191232141bb8c8b04d6193c646843708d60cfc13c41fd89b207f2135c33b1dd60d1401a834706d60de4587826a869332141c18c92868f0d1401a833b1dd60d1c58a826a868f0d1401a833b1dd6182c135434586763bac15b82c904d70cf419f826a85930cec1648c8919220da464c42c986760b241ba83811a5d0b2619d8d3306de350a15bc33b0c162c7a0f2c4c70612126a084c82f0902009c00e810f02120b1c424830b02ae127c19e81e5056e119c41d41e588ae07940f542c783fa1a7c351869908ae11c44208833108a20d4200829305ba391423b42b7893e1204013801d067e043c417844b03fa18ac424830b0bf909c62598eda830715e45ae405580aa01c427c833b04e2060c27d82c684e30cec27d8f6a84d713cc276849c806b00d419d82b682e70e1c6b1407180aa0d9c00e801500e205cc02a833b04e209ac15bc285190a0dc4643428586fa0dac647426b86760a1464c8c87191e0db41354285850a0da41bf8c910cca324a142c33b191232141b98665191500d61c2803484e301a402a426b8cca3b2203ac0751add065632e85a482e705cc4004179803a0054036417782ee05e415b417387f20154405846508ee015e3b286e70f15015602b880b09f213d40ca8173100201547b1826b09a2361a135c4fb1859093e1748231053e1eb20fec33f03f90936116826a80af06540b984b100ae11dc27380550982130c2628457067e23dc0fe890480af093402b87f706761d943738d75092e0d7c043858b153d09360ca824d0eca1b9c6ba8497079a0d7a126c173096211dc2738457098a130c260833f100a112c31d881a83a30cfc43081fd10e1015e0b984b100ae139c260827080af06543b2805711d106560b987f7032a0934207880b03a2093a138c33f08ee139c22b84c3098a23ac0fe88f283a30744408424d82e606543fb82e709620cec19f8d2d04e2093469983a70c9e34e421b82798222241a138c173067634b45fe8bff032a1fdc258813f026619ec337827109ce1d8c3b28d710f7a1b9c6ba8d6f092e1dc41af80870b160f7c25f8d8709b2134c13c84db050a1cec1e2807b0af61c3c42d88f30e5610146f08eba850b105c21e885f0f66241213cc8eb11ee0f14212873a84e30cfc26084c709861314138886110e211c40fe4271867a0fbc0ab827108e2243c351817084e33ba4402424f880e1fea0e8c2e70962399c511858f08fa1c4a0cac4fb06762ffc5fe818282e71fdc17384b1032a07440b9824d88ae11c4239890711f2105c6e180d70dd21d3c2184173832a115c258817301a209320b9c19508ae12c40b9824d8eca11c4074417387f20cec3738d7502e5074640087f7032a115c25880570eca0744238880b01d303a427241d188e606520ddc305064906561fc818f86760ea400e801500d5060e27784f51b0d05ce24b835f010e162c1ef878b11d103a6261880481a30b9c046c6e71aea2f5424b40759b2e0d7a02bc6e71aea35bc216877080ab109c2148b6a806b0cec1c583791a5900ce2bf85830425000e1728591094a1a02000c00300ae00045f28033039a30ca000c0550006015c61780010e0e08fc76a85470fe63b94127866118762dd43ba842b166200cc6198527006a30e42f58e8505120b0433982a505422bbc50c8ac5155a087c1738e911e3a2a2a01ac5630ac2305c76e8035187900ce02b80330001019e31f844a80af000402585471b8d01560008d2b00ae000c02a8c3280af00041cc8d1880ab159c33480010a8e1ec457d4031984a10dc01840358c1a38f4709861e80070fe40008ed50932123c001803500aa2c9c1f68563036e2c2202ac3f90002012c13c403580020fe4019c3451da9000e01a806707f2000476a80330aba000a019c3af006500d60e780011daa000c2b18033073206d45e940339a320002001c3f91b190006001800100ae00cc00140058bce3952001c001162e00f4035800307f2126424780e8800700040028003006a308429d8b170746359c02a8c26806b000c0008c210067199c00081cb17c5000e0008bfb000a00cc00185ed000200d40e68be2806b000c29280011dca2c5c01a8da90efa15ac2a785531ce630aa019c0330ace00140008ee500ce309c03a808d1efa19a46148c1d075a109c2ff8ad6811b00040e88be280eb17b40014055807a170c24c848f1cd60fda019c033000900d60008bfb1dca01d4614803506922dca019c00100063b942928bfb0ebe2d1c0db81cf178e32ec58b400380023b945fd8c250a8201546108173162e00f40ca823f0066309c2f581cd17c601d41268c2900062dca019c173162e37540f1808b168e00cc02a8c211dca17e430d83c101a21c9436c808d16b61e540db8bc682e7015402bc1cf184101562a08f470c06015458b81b5178e101c6814055807a22045e381b30cce2f8a002c001182d000e294803502e636a42818e7880033b9400283470002000c61985510a52015461d818f186e015c0c18b4b0b8206ec1268b751f0236a43be85ed0ad506ee0e68be4830700141ed83470002000c61980551876063c02b8c370a5215447728499091e0a146d4877d04e239a41268be503762f2c1b18183187109c629482851b521df41e68c3b0ce62dd42168a5f15ba16442b5418f9dca022c2a081cf039a06dc58d8be5179600f47398661031e) (q (ReplayFast.packedGroup 6 0x4260db81cd1a1d034e40580d30212013c2e0836702f1042633280a481a710041fd88ec815f147428c80af09a2178402786570d5a05ba057c5190a3a17840278673073e361c25a84ed0cae05a2027c0a509ee0f9c0528545015e0d9c0bc8413009e153c40583f908ae170c19e84770ec61ef41d184c5176e1a4417e830b0a8e04e41238d8708ea041445f80550211013e052833b0972361c332819101a6013a057c54510160f9c1fc80a508ae02bc209854f06ca11dc25c87631b0e04e40e840af8a8a147428c83e70bc202942e18407015e101c40583f908ae147428884770ec61d943de8d75029a16dc198813702be0bb46c386bd02963642198c3a3066213143488841106e21141548a22829b115c40584770ec61ef4276881b098a1a44154880108ae202c23b87650dce370c3e740af8a8a202c1f383f90a3214742f080a508ae170c23b87630eca1ef46ba80af09da05c2057c80b015e0fe428e85110b6e05c436481371b0e052c0a68d91073a0d8c262869105521a022a2c3e7014a19cc35d833b0cca151425fc36702f212fa2a2c80b0cca0cbc3398545082619841b2454587422bea25fcf0f1d9d074619e88e5176e215a057c5f90ce6154a052c387014a02bc0b8414585c607a40a240a5814a0744003858c814b02944004347870e202c2628904814b0e1c40580e90d5a146428e85e1062a07441f380af070e202c2a283f90b861444013801d002a16dc25f83a3098a139c3b187650f7a1b9c6ba868b0c560d1c3058139048e361c052810f059e0b0433182a31d6a17b42e585588c170e1c40583f90c150e8e1d1891e815f07441fc83871016001c2e1851d0a32144409b865f0bc20f9c27686610b6e154c3618d8702960534368815f015e119c23b8d910d7902be48280af10bd1b460e8865f07ce0e1c27686ba8d870e1c40581d10cbe0f9c27685c3000e147433085110b6e0fe436186ba8d93235473e891e8d87154c0af86630d7a139c26284c710e11af63b187650f7a35d44258ebb073a247a331c00105a60b040fa466189da0fe4203854f11c2238c47282c105a600042628db110fe026c0f9465f870e1976074880a8c3b0cf419d84bb01360f720e8c3871016170c28e851901d2178432b865d03a2246411588d883a3197c1c3880b03a2001c19f8ebb06221f1437a874502a603b42ab861d0d8e237a30ec311070e202c0e88155014e1de419f815301da155c30e88cf0c26242230ec33b07520e1c40581d10f7e187400e833d067639741ee465f90ce08ac42a465d870e202c32b80e9000e063c47285e710ae0c441fa84a50d5a238a32bc33d09b602f41f7461d870e202c262833f10b60c440a980ed0aae1b1c475461b8a3a144419e833b1dee0f741ef84b90b71182e2a283f506221f522f7c61b102103a635180e883fb057c1a240e981d21fc208fc11f198903a630585f30cea13747ad854f0a761a640fe849f0d7a03a43b28d750ff6205c2f78a228c370ffc3fd42c785ba288a0fec60b0be6137419f81fd0c7611c422a84570d32041430d8365080211dc3b286e70c3a0b1c417461d885613aa30dc69f0be607f423884dd0bce0cfc31d84550cca137c33a84dd0a9e00546fa84130b821fda305c69f1021138e25384e28c07184c6b98ef28bf3127c2a281371b0d17ce3518e508bdf0b7434c88168bdb211478088ae8bd7136400e833d004637ec1f645e7902210043fb45d39a3a0ffc4db45c186761704764836d06f70dec64345c1867634b40b98d448b13118407a8dea8af737a4192456b9da21d9229dc1390a75159e3738dc28ab3228443c85a51051151e2a3881e8aa7129425188ee89c7138c2a8cda318b5153e09b84bb1b0d151e02a886a8a8b129c25188368a7719d46f243db89720f6a294c6750e19149e14c83248a4b18ac1d245038b56174a280c2fb029d1266174849889fb1894279c2f504b113be118831b1c1d13b63398137097a361a24dcd8b02851266118829f04b1117e16e8bc288b708c414f843d862609f2216cda308ed10ae02a80d7120510a618781ea884f0c142fe44258eca35d42e541d18982131426384c303a1108e18d8c308807035c68b43db867a0cec76343c58faa3aec40d43a380aa21221c3c387081a063a1cfc01d002a3854029439d91e63acc449439980022ee40e18c4e870f001c3fb436591c6015441a436386c623b42cb888e86c7163c2c88884869708b47584349899e11321a2c7cf0663015440b40ab862a37fa01ac6e10155001e00a8367003a01b41b385190a220cec01a800704d6181c2bb42c99bb610c215bc79d0c3909ae7bd8379071e0e146984007806a001c303826b06760d2413cc36b06ee322a01ac035059109ae19d8588800f0cec003826b1efe196464f426b800e09e41b583830cb2324a003c26b000e10d41a585110a320d9c19d8f7f0aee327a003c27906763bac1a282b719460d8c47b834311d6001c26c8d87097212ec48680551079001e13c8423068609ac48384a112121f2419d8f7f193e14c416483f919222c745908331121e13143278de7194a1d8c3b485590c1a1cec36880070afa15ec2f940078ee6142439586c3000e0d921b1c34506763dfc64f833f09a60d8a1a2c27906d60d1464b43638c9e112a1a2c279084e09ac1a2434b88be241c22d88f8868f0cfc088434588d6) (ReplayFast.packedGroup 6 0xa4c657433d837e06ac5e0433b8cb2095a138c66704e20cec0398b26867700040e08bb4866300ec0a7427180e609c217ecf4f0e2d070e0e181ab17a509c600081cf03862c120dbc001036e070c5d142638356070458442058532180a0a0c0d7028107f6003831703ae08c46598b71027a0afc60a80291a7e3c42074cac101d1071e003854104850666003819700a506160c28199196e0f1c65a419987960f3469941859aaa32e41e48d3c81d32b0c22e8aca80ab08c45ce4007830a001c2338800800f001c3f8805501d2206a077c62b0a5d01561828055102e129416e872d0ede1b5405fc29d06490156354822b1021013e253872d1bd20052013ce050ec9008e16b8526803b3b4c10281ea802b0b6c0dd4007802a001c40d869d03f9001e077880b003a1fec2518015038e1ad44088007004e131427387630f7a1c8c60687e0803b00540af87cf0272015440b8673097236d200ac7d50d6a204400380ef10160cf419d8015004632ac3e78055102e16d47b6869d07f2206c188801c804700543ea86b51022001c077880b067a0cec09b84bb0136187429483e307f2206c2da8311102e129400ec6551b961f8200ac01501de202c3fd84a30d6a17bc3ea8007003a008c13180bf033209c200ac0ef10161fec25186b50bde1f54003801d002a008c04f8263017e013c138c6551035098e077880b0ff6128c35a85ef1022001c013833d1c360fdc3f084d9061a372c40d420786221b1c2308ed883cf1d8c23b41c78d6a03bc405802707f238cc2f74199804e001c01b8e1b026e0bac28c801d0cea18d410381a680630c4c018418f853e373a0c1c4c50e4505e61878dca806f0c546cc4007806e001c3e7403781de202c25380370eca1b9c3ed82e31b86200201bc0ef101605e401b83f909ce11dc22b84670d3a0d1a0bcc007068901661718dc280630a7c1d240078d5a1ad4077880b006e00c407480590a9e202c203817909a611d40034059865e0054288819300b2147428885b9003a0054035818319fe072c6394183837e0704641410986221b1a037c7a3037e070c0d58d12806f00dc28e8511067a0cec35a861b1ebe1ab42dc403781de202c0848cef0212007400a833b030600dc6a38d3700de32741b787f6806f00dc28e85110c0216ea01bc51d0a22063c01b85ba831f060c084833b1a8e34dc6ac836d0fed060e35a86ad00b1042601383f1014e0cf41f684db09b213040c7845701de202c3ea86ad0aa63bf427283110eca247c6ba839c806f009c28e85110c121abc2df4031804e3634339867501de042401b8007101600c40bcc3f9080e21fc471817911c900c633981090a3a14442dc803100b20e62084c40f081600dc003867311c621fc018851d0a2216fc46d8597073100c6339851d0a2206642dc8183006e0004160848f059e0cfc33386590c9e2cfc225840700b22ee4622803102110666207818387f200dc00386730cea21fc47188e50c0e03bc4058179898a36c447040378cca05e40cc86730a3a144401b840b0b7100de0bc8199090e0cf419d83e3073212fc1e08001004e0cec01b8c0b1756301c2f281e7111e104443f4037804e071c296800118a62ed42f4803703ce060a0e3c01d0002070c0e78781160905e60cc81c70c0e0cbc57d83a102f1071e28e86730a2216fc0008059177219943348c4f038e2fc20e8c6cd0d0106660138d8c83230dcc1c68c84804f009c0c2c80b01df13e41c340a58952105c06c8ca880e333c40da8c6a804f009c03880a50946061446140a5814a009e35a8026814b02940c884c501de139a0c2c0a5032201c42e18f6f1cf904264538185111502962e18191004e01c43fd85d50fc20c3c251810903d602946774191804e1a7c40d414d87f2139a077c0270b861d8c3de80ee8297131434541098bfe009a069c30b07e902b6233840280e3009c19e833b00e202b42fb8f5e80e3009c03885ff07b501c603880270d3e170c1d184c501a6129c1fa84e705521d94373842b0285034e013869f074601c42e18845094a0fd418286b5106502b6205802680e3009c19e833b07f20f6c0388f5f0689029622b80ac80e301c401385ad0b160fe41ed869f1036205c05287c11aea129434082e50fb5029626280270b863aec348830f0baa2132038c3f9004e0f6c2c585ad00e202940af8109102e1294069868082130fe401383db0b1616b403880a502be1a7c3d787bd0212224c46c821b171e2262084c0270b861314077c691060a0c3c2ea889481a70b74172887c814b009c34f85c31092211441084c5094a0b942ea868110461ebc1878ea080e3009c1fc83db09be01c440b405986c62454448859311dd013e0eb851d0a220bac0fc869d0b6d009e027865d004d013e01380a509ee17ac278853a804f170c052851d0a32178402780590cae206c3ea8311004e202c1e287c50dea1d1422b84770d8e179c2388804804f195c3ea8027003a005419d84d1096609c4239846f0b161fdc0368805021603d40158d871e862e4a02cc0a509f20294332880b0bde0162057c31103d5016606980af0a3a14642f0804f03fe029435d86510cd203bc0848d151ab63514692855b00b2363c13181990e6503be28c851d0bc202bc40585530a2216dc0278657014a115c2e1801d002a0cf4105820907de0d7424884c109c21af417580ef03e9))))) (q (q (q (ReplayFast.packedGroup 6 0x27a0d5c31f05a903860be8ef301c21c5c478891b1aea12b479540e1849a3bca038c0710356070463a400b862a002a04fc6ab02dd014e23684508027004c01082bf00a6038404f42bf82fe05ec15f82d300a50afe0bf817b05de07cc00d427f8b8a2c2a100c6e70eca175a06dc0db04fe080417883230d66014a13fc7cb057e1a8406d86b304fd0afe14487cb05b6036c15088bb05fe0c9415f87ca84ff09fc115891684ff0a24182827f002a098c17887171aea23ec3ad8886857f1c5c3738dd911fd09fe18282db030205ec258827f0c92126a126c7151ae21ef4126429b85ba2a1c33f427984f20ac46cd428d898e37b213fce010649098e16d858c849b10147778eba838f129427241c388ce156a0dbc31f026305f40bf8130813b12f428040538fda1f5c114880c80370ca4197809d00361ad4029817d0302193c13f81b7044e20320dbc17d02f621dc43d828d067a2e9a04ec01b058206040bd809d054a0cea04ec01b00a705f40bd81b703862ed200dc32d02fe060416a80130036008409b809d00a5002e0bf818105d60fac00582d481c316d417c83ea804b0a8c0be801b004a060418981c70499036e3f180250026036c0b280e100360a6c193832b00d61f2c06a817d02fe06040bd8ba105aa098c5b3429b804a004c070801b00d60afc41c82df05350afe009801b00d6035414dc17d02f60a6c03881ab199509360be81810879036e06d87fc849718cc12640db8d56144c0be8013004a14840c0862901ce0f141f38167057e036c18c86a10a2a204c254824b104a22944588dd909921b9424d87bd05123b14756424b8c320d8206dc6ab078a0f9c0b382bf01b6146416e8619104a226c6ec824b1d351466355881281b71464455884301b622ea28cc51916d6209228cc51916d620aa28cc299069708b46cd42bf913a20c446882bf09561864374874f0866232428a88b504960d2a28ac17d03020c640828643050d0f9e35581610fc61fb440983e70d4221b4182827887cf0c0c13cc2790b950f1606c87e286c305f4666817b0356332216fc0d701b22092169c2f903e50afe4188f0111890a1616f8f1284f31eec36a802284970a3c149889c8403004c012818102f6311a0f8c1370ce60bec6c941c79e6609fa06dc28b01b5065e18b81d7042604dc17b82d5046e08e40e3808f012a00a20c3c0610ef102d61b0895d12ca163c4b34017802e0afc18a81d705d20b3413c825904aa19640cb8db9030d005e169831503ae0ba46c98d7f016a0a1418a82e904f202d40f8825b03ae2c0c29e82d3002e137c11d820116e20f1404a80bd1c5d08060f8825b0a7a1a146c98b710afe17dc10085b70806026c0b4423b8426090c1064017816a09e411d801703e22ea200bc31505d208ec05a82d3196635fc0eb8d6d04961a1c021872f097a005a11dc0b5062a0b4c6bf82e91b26075c11d82859ada062c021852c802f385c00b8e86847702d418a81d705d22c0c169827916e207c412d853d047602642d183c507ce090c2ae806e847709e405a81f104b614f411d831505a635fc2db85150afe2c1a11dc0b5010e0c540eb82e916060b4c6c98b710d5e1ae4446839d1c360f1404a80991d1a08ec4f189330c2a162c34140b585a632cc18a8d7f03ae0ba40f98189050a146405a8e86850b0ba40eb81f3062a0b4c66085411606364c25f8e1b00c600da13cc1d705a60ba418a864116aa0afc16a426b84d62cb414282791909190618a82d300822dc471a41cf8c82073c0e681cb18e1073e3208cfd039e31aa320c1bf1df1187640e8c09108d186e1b1855d074d0b4e16782e90002095c12a83150cb2189c30d80df01ba0b4c0be806e85a70b4c30e842b0419187633c867705a60d9421582128c37369c57d460b84263adc2014017802e003404f460789a60d62301c2311c4917fe2da8a608bf319bc25487388bdf2f241f880ed0b862c2a2f6c46109c917ae23881108bcf18ac36545e58986156a00fc01f003214a22ebc4610df1173e1db82fb097a16d4397809b14c61d2c6d045c18b6a294a2dfc4c509421b342e545bb860a008a0e3c1d7041a36440e381f28b73075c04780b51d71126e16d849b0029167e6b884e88b3b0c1416b84b11e25166e73b81528b1b378c6e1451781ea2c920f7c5db0bae0d8a0f6c1ed03de0b5203fc7ab0221001e03f8041000d0e8628a82a10462145c28583a08ab712842724553899a154a2acc34f012e0f72244c49706be021c2c584888aa70c446b887bd080a1a4405385c30f11153e6bd845e8a8f105c26184428a8b0b3c33982c100020954314453b808a05d41ad85430d0d001e0038d768a5b001c3814529800e3d92291c007175914760038b9e8a33001c5c54511800e2cea286c00716ad13c60038e9c89db001c78f44d9800e1a5a260c0071d5512fe0038ea8896b001c2cd4491800e282a247c0071a0910ae00387a48823001c5a84403800e2d0a1f3c00716690f6e0038b188793001c5d943c7800e19121e2c0070a19065e00381968487001c12143a3800e16721d0c007143d0e7e003859e873b001c2e74399800e19021c3c0071dc10d9e0038e1086cb001c7034363800e148a014c00700510d761508dce83a3129426281d086ab12a46544347807e0d52138c07304e20d160008345161a06fc5824345800207040e58ba6867f) (q (ReplayFast.packedGroup 6 0xcdc09a84c71d01143620e80fd01ba36ca0e3c4c7038d130602981708887128425188e6838f04d419b83390cde129439c8765038d0ad619c833709ca0ad43b182af055a1cea220c2d705320ad619c833700260acc15a8e808227044c3ff439b845222221c9c2fb097a14ec04e804907260d6c29f826e822713c42208333066a13045fb8441098210d40298335022611d460c41138882130425084c9066a0e6c272833306720cd43b187650ea21d34221811308610e6e60c839b1625126e150849a89831284264867106720cdc740449182be1f4a220c4c100a60ccc19c8335088220fc26184a10bca1d8c3b287510e9a110c218842f01ee033c06c8615105a209c24c81708883144c28a849110de014c48984c309520ce419a850d08821794459862b0ec61d4422180ed01ee230418c82a107491246254805306720cd42488863098614342f2884f0ec61d4422180ed01ee06dc429444186720cd42208da50bc912460af84a906660ce424884310e9a1d942f284f0892312a4286866f00a60ce419a83370a32227c45482dd0986156c74087630ede0acc3a886d50921146627884c30ab60ce419a83370ec61dbc3a8873b0daa110c15982ad01da03dc08a8325036e22da28ac05306660ce419a8911123a130c250855b0ec61d943a8874d088610c407680f701b222f40db88ac8a271a6440c44f180a62022260c05306720cdc09a84cb01ea13043ab86cf0dee054c15a873d09422022029c0530d6e1fba248c443022a0c92029c6b309a2203c27887f90d42206402987d304461f7c05e849080a7014c138830509e21fe42a987150452008c3ec87e50d560bc440a845f09da088c3f4828903fa1f7a286c3330672172c30c8dfc89e313c4359880e8a030bcc75344f189e21404256c333066e12b2281c305050913c602983fd0fe912b616e84ad09e11406355881489e708c45f344f18b1e1c4c51144ef8aae2ca45e4841b083a17ec79b83c506a20e7a029c7ff00a61f4c0b087cd09de1a8440c8305053a098a277c7ef02c61f4c029c6ab00a61a8448e84cd09de242c35b88d30c261bcc36784c108ba2402277c4fb00a61a8448e8473099a0c44229c5ef014e055422986f50c561f146c2840d09d3397c62640538d42014c266881880a71adc3508053026a13a419b83390bf21ffa274c30308e61bc46f681530d8e03b440186c50fd1014e46b813506720cdc27483110f821bc43d981530d8e18ac0768053119513b616e8ef289d317e446344d98b1e0d7a260c339066a03d422144bf85d2382a25ac1471e62039a255c6151aea3d1215dc39d02b9010e0eb82bb046e07d46c880430035126e11884f287a70f4c6368dcc88f710243c7402d85ce00b21aac4670b960d543dc847b0e8a070a216c78b08ce10b2248c4090b7906e621d843719b106b60d68c7f035e33ea0d6c1ad037231ba0e2ccf5038a3442247c4d10812377a21eccd919c210dc66e42d38afe1602005c00b05a5001e005800683df002c0f7442b8016186a0cbc00b032d0e8600583a083fb002c0fe44118016148a070c00b01c1100e005850c87d7002c2784025801600921f3c00b09b105f6005817c8793002c25f43c7801612d21e2c00b09210ee6005848e8747002c215439f801610421cec00b0805008600580208733002c1e3438780160e8a1b1c00b073d0d86005839c867b002c1cc41bf80160e1a014c00b06c5006e014800b8036002a0d9c1b3037e31a2005c00b044a1fb200dc01b03c6002a19dc2f103910cb60768e4c86570b7419f409f935e267c04f898c864f12e4343427794c2162c01641a584ee09cc16a417b82f600a40ee83671ac2069218fc2371d810c1e31c823905010b7e2418dbd0ef21db4226426f85f63dc2136c011001a043a066c26f04da0332100c20118b50b4e2788760859b0b6c38a87171ae21b9c274811702850b0e667811318fd05f6150817c858319dc2a242bf88b2151a0f6c00103d9093625d8558840b0b5c1024141895605020f8c13917e505ce1bf817283c30b0c72b401f8022007a0c7c313031d06de15084ee8303168c1dc417f827607820bec317098104c671c8e5881c3124428e40db859a2d4a04fc2d70e15009618d84ec80430a841e440138af61392005c7d702fe0604005801305d60fac2c5802b00420ca401b402185d60fac04f802101b6057c01240db82ca057c3ee87e710261f442c580f3060e201c25284c702a61bc43f18d7505c21a02010c2eb02fe05ec0f9809f013606040bd8021054a152a04fc81302fe05ec17581f3010e0fac2c5844f0f95004e00580130fd900de3398f228027087c3ee400b81b61f5c0bf817b006e04fc005801311a2027c37687bb06be162c6b6889d1e2a231204fc4b102fe05ec24b8875010e362444e40139e3219aa005c6730016004a01bc7d7006e19cc005809e806f1f5c0be817f02f6038418a803700160bac05586750cc607cc28f851302fa175405e85b701361872070c7ed01b71f5c14e80da802705ec00940db864605ec070813f01b6004e17c85030025036e070813f0646036c0b840e18646147c289817f02f6027c3e582f707d607cc04d85b70262147c2898323013e1f2c17b83eb02fe05ec0f9809b0b6e06dc2c58317063a07c407082dd102507c6434885910a2117c25687910e2d027e3e581f1063a) (ReplayFast.packedGroup 6 0xe640c58b4483c303ac26286a313bd043e114896081d7043c07586ab13b1043e00a894901d6276419c89dd01d6276408789ad03c21a844ef41fb84c6273a0f0c1fb13b60c140f0896101d6276400a894905221f04391869112ee170c63d41fb81d61acc4ec41e18452276c0ca89c5002a25245c78e8e821f00544a482ad01d700544a480eb04ee0b240f082b912c2043c4ef89ad03f6276a087c9ad13b60c1409c85cf138a128c1ff8e7d1b96170c4bb831d03ae1d8405e8037042e09cc064c0c9021d0ae60f089ad05720b26354827784ee277c4ee8015129207844d682dd0d3e276c73389c50bbe110213bc9dd01d600544a482c903c226b416e833713b6399c4e2822312ee0c743b080bd1662030c0eb85b90976026c17b8277041a07cc1fc80651b92340219bc1e1135a00544a48bf9043e25da164c9dd002a25244b082e503c226b411489db043625dc5c789c50b2e13020f0c0eb002a057c4a440eb81d6078434e89ad0d36276c00a8949066e25840fdcb3d088107864ef81fb13b603ac6558931002a252409c82c9138a12443df83ff12c21d8c3de872312ee075c18e8761017a00dc24680c901560784087c065021d0b2600a894909b607ec4ed80eb0ce604e425c83b7066e258439782c9135a1ddc3b08440866f07ec4ed82c9045226b2164c6ad01d507ee35480ea83a716ac26d81390e5e12e41db840b1eda37bc2a183c51c6503ae0e989db01d607ec4b0801512922cf44bb82c90d4603aa0e9c69f01d707ec4b089dd09be277c0e989db0d7603ac4bb83370886262a0e9c1fb12c200544a48bf903a507ee4ee893103f627744988195138a00544a48b8f12ee1ad4244448d935a370473e40eb9262060c3de80ea83f7276c0fd80028913086c4d6433792623c544e7429185ce0cda00ac291002a276219bc6e71aea288c24489c4802b1a8400a429182a2137c148816e8593088c4d640eb85ce1b943b187af01d61dc215cc22913b50a46351801484cb0c4433881351ae21ef413286dc81d703ac4e7428b85d208c43d682c8802b00544bb828b0442276a145c01503a725dc35a816d843e26b200ac9df03a60a2c00a86a913b605b427483368517258435489db04521ab44d641d383a62584145822713b50a2e4b086b5091909063e280a70dea10120e9c9dd13be0054120898b05c2074c4ed816d03ae0c545c387af144627142568165094a27620e9c9dd13be09044c582e10d6a26b40e981d706220c5c5c387150a4d090622189ad05ba005409b802103a70cfc4ce416d845626b200ac01513ba074c0a886ab02d9005649881d3135a0b6c2668311096225840eb8291131629fc34885c305161e4c12082b9002a2e1c38a428b86221bc438b8405064a029c1458213062e2672258c1d3091b08944d6429185b6133418882f10f261f0437887170d1e3bd4192862b01da0a241488d651339074e49881d313ba1ac424689d883a70c541738f0712c212c40e9899d05463c22258c4b10dca1ebc0a2835e89d30c5426681d70bfe2e1c4e287630f7d13066f981d0895b0c540eb8a61170e162c73044918ad61efa246c1511c5d110e15280168883088c4bb433982c224c219bc16513b10b2637887c10f663bd431580ed00610ab60b189d883f70b9c3dc86d31b86273a029c1fb00a604fc26041fb83f60ab2159c457059107ee2788053094e0ce419b867102661314740846708821bb443a82b308860c44185885d03f6228c45c810508ff190c018444386720cdc2788053098a129c33881331d0207ec02984f1094e04cc19c83371dbe1d9433884c51d02139c1fc84570f8205d2159c4f1098a014c2538339066e19c40998e81056613c42628053094e0ce419b8edf0ce204cc74084410dda1c5c16d8305064a048c275444180a613c4253813306720cdc33884c508fd10be31f863700510f660ee83ea87370a7c00b4113876e101c626405380a6044c404434d89ae04dc20383b70c0e1274126841d073d09e614c827882bb135c0df815c86670fe4164c48d119905d6348868f0b8618ac274409785f60e6c3a58175013902460488097003509be29b853504dd0ad66f4845e8567119c46342ad8d4620620fdc46108ce23d2089c11308ce1ffa0e3cf29074e0d341e2411382261f340e384f105921294338851509220ab43f784a506720ccc26284e50eca1d3421786150ede1b540fd80cf056a117c14483d90a021fa2156c8c7094a0ce419b8671098a3a0415684e50eca35d433f876f0daa0acc2fe85070a0a13fc220845f0f42187a19ac6af02dd0b260e384f10f9a0cd40af87d30ce20b2428a4335902a071c27884c5066a033c0fd87fe87b30c1401187e48737012438e8ea504dd0cd63f786a90f9a13c40e3844316620274262867106660ce419b82c909ca3a043b2874d066a09bc30a842f073623f219ac333066a0f645fb4443838e13c43e684c50ce20ccc19c8335066e110c1c98bf71d010b2625087fe83f70ccc19c84a10592156a0bac17504dd071e3e681130a2620640e386a30fdd071e40a80531012071c0fd869f101d07ee1ff84ac838f071c40187d30ff218ec57b869f064213542528675101e08a43ec8b31019e1464795858b01362cc417b84bb026e0edc5e68baf093a0f8c12381fb083a012408183668a330ccc19c87b50e9e10c43ff45158672))) (q (ReplayFast.packedGroup 6 0x1e542c040e18262038435489e9045626d20a6c22b13d104c620c80e1026207347288393077e115c7b98305098a0a0c38a871b0f7a1d140a6817485071aa41828283051e0ffc15a8e7c877f115c25e85331ad616c42d080a109e210bc2b783ad08a2150c70c41cd8832038409883051ee607ac396876f0daa073472882b58b861aa418282830b8a31ec182802312d50a3e01189868507008c4c741cd826210647b980e10d5212f426f85331ad613c40b7830505ee135c29d854502ae15240a7413189be05bc0988983135610644d484a3098a038435489b10f7e0ffc3b381790dc625bc7bb80d9039a002c4ca41cd851e36ac095413189be05bc4d584191352128c26280e1097a135c0e187630f7a1aa42998d6b09e626c4278899503060c2c4b7853b017a16e4081840307e90386098835509be05bc0e68305098a04c40708419050627544e589bf0a3e1dbc36a85f68507073409884191e960a0c2d182b48723011c0a742b588323d2c09881cd01c2028439682b507210a0e16e8305098a0bdc22b872d084e0744009876f0c56162c14486d508be0e4436b810517ce0a0c03182cb046e13fc0fc4391933616fc4c041cd8262131420c8f4b135203844d383fb09ce1d946ba85d48263038420c8131136a27ac4e689d713820b741a1846507f611dc3b4876f0e6a1b541df89511de6072c0e68390877f13cc22f89a48263394407084190262137c1df85070a26104c03980088a0f0efc20c8f4b01c2028427982970262137c2838413037a087c4be45139e96028414b89d5139626fc1a183fb1a65141e7a58457052e27544e589bf13460d0c1fd82930cd2346a14bc72d052e1dba1dfc3bf09e70a8427943bf8832038409889a9134e26ac1fd84651e9626542cc80d30c56170c28381570a26037c1df45078a1a135c17b87610a0e149c059839f0172115420180951a1505664a385cb127d038626f80e105be05640b742df88ce275a0acc2df09be1aec238815909dd0b7e070851d1eee16d416f85d08b6b038428e8f770b6a0b7e18284c50c560b7c347451d88ce275216fc7c7052f1b5405fc30505ba02fa070c4df02de11c420c8f4b05be1b5c14b89b513d6273428e89a51ad6174422f82ff052618fc38d829b0f0e1d1430a858b0b1e11dc4f483f901c22f2457e8512852f0b7c36b847108323d2c17b84c50b32139431587650ede35d436a85d108a215142ea83050bee0b7479583250b16364414b85088bef008c4c845d5935626cc2e589828ba311c4228854505ee152479a814e85bf11c416f85a3820a1b1216fc2df06aa11c420c8f4b0b3218ac2d142df88e210647a582f70a1a16d431586430b3226d44f589cd134a0bfc14987870b1e27a405c839f09fe0b7a2dac4710b47055c22845998bfa109c18589948b1b15140b7435593ae264c06c89eb13ae0d544c9458184620a1a2bdc5b30b4600a228ec51d13d515ce5c083308aa7070c4e94485894a12844ea44198b9e137c7a986ba87c3189439743dd87ba10641f0413185ee1d2c0984249800209221bdcec902e60dec69643f585ee15140a7848509ae0efc1f785c307f20fd2042c103037e0d9c042454981be144a2a2c08f0a91144e08180fd0a25121e2a9839e82b3055c2a2809502b203f408284d705ee04dc16f8f29047a2e041988571029e0efc241848700ce37c22b8cdcd00760eb2198c56f0ae600a216fc4d7081e0b7c1988bb08adb18fc22842bb863a0aea2b5c29305322a422acc0d906a9154e20e85568a97124c6264545820603f41b38544877f135c17b83f7198e0efc0a78549812a06fa2a3c4951dc609c22a2c0fd05ee06fc073808f029e1214042453b8c7e392c29d4543812a00ec04e453b89be18fc228845708e207ac20986fa8917122c2ab453785ae3c6a27fc08f09fd14b626985571c52112a120c24102e9149e6b580e10c7e174476640e1870e03842b8856c8a472af455b85cb1525148614c84670025146623885188a3f0fec6f3451d93ae26944c9834b851e0d2a28cc40f02e914561cf81030a2706fc19cc3670671142610f896a8a0f25bc4da89b1135613140c184011bba379a277c40f09dd003600c800d01cd14162e1848a8a0304dc0eb84b5018a00da064c0c904190f1e1db8def078d13fe04a801a85f30e5c137c3bb07d5085e25384a3141d002e17c831d026e075c25886730b7202f43b0800b034a025410b8393013a0f24023826f0c4616c42a444f18b62168401444e9848e2bda260c4a509ce1d5475944b18cee3742029c5990f0a014c39f44ad80a61422246c0530eb1122602986be888307641f54233861203cc06b8cac84270a4c5d241bd83ae0bdc18e8139111a2c0c5f783610426182c06e8b71046612540de43c596de0bcc11882a11d4e3b9c00f8403073a0eea19cc3bf1b390cde180828485930b8473342b98dce35d43d6849717060d7a133c29304cd0ab611887ac85170a7c14542918136367a13bc46715d907ee2338ae883c318ac0b6c0310c0a063a087c387008503ae25c872f076e16d424e860f173239b42a18dc70022108200ac0eb0d3e00540b68976802b276c07581e1135a00544a48b3d021d05b60f0816c81d7277c075893103c226b418281fb03c20a744d640eb81d6277c26289d9002a05844a441e1802a25240b181e113b109ce17581c9053e) (q (ReplayFast.packedGroup 6 0xd1622c85e4865f0c4c25f40a588ba0292125c30b04950ca60038014863f0c5c1d043078afe10aa125c0f7049507f617881fc85a70c04182897e8567001c4ae425b85ba0b6c509424385320b5c009423d898e1f0437887650f663aec77a840509ca18ac2e180ed014e0aca046c2e7011a1d92040cefd03d6029c04042398946128456d420b8b1e3caa0d6c95312e606b44bf41ef88ce2bc20e7c4c11d66165c23e83d0839b13144d981cd098226a20e6c00712b1067e34f8394815b3d5405681cd098a139c3b286e7033e27cc2608a02833f10b40cf8ab6815b2af45688a07158e296c26280ac839b28242168ac8838b1c6c3a282df08ed02b625180ac837f02244ac41ad898a13020d1c2d91785068622f89a0833f1edc2d28dc314b102b604480ac8303021c0a041138226259a0accd6b0c4e00a20a5c4710aea06fc5d8411388be255a088c6530cd21142087c0071e7d01860eb810e8097268c3c98926801f119c4e94007800e003c2218239000e003c18a81d70d5a12141aa84c50096018427284e708ae32041fc8c090bde14b4105854a80c31d8c3b28b871aea0182025c04b001d041e4a880e19a122692040c5c307e101be60d825a80c305644a7400f800e1ad400740458b8a07aa01ec03f06b5003e00384d3001e11c479482eb09be0cbc194806102d201145ef803d007207cc16581db17ce0cc40d0806e808b137c0308169000e0cbc35186ad090a003c23884d3008a10bc0e281a107f231e40e6864f033e170c233808101a607ac187896c810325fc11089e880c71714214406189be00bc003832f001e11c435684850d46057c3778061187e044c1fc848109ce1d8c3de814b06aa121c1de86c480c3001c0af84df005e0ca4197800f08e2134c17580630342190c27486c50a8e073c030810680c7001c35186ad090a137c0178329065e134c00784711e520bac63c83450c9e0cc45a6811103b603b403087ab0c0e0fe40708481063e0d44243400f800e137c050800f04e201cc26986ad065e0ca4017806300c202046538c431b5a073c22a81a3047a37140f78d19142e15a4631408198f219940d6856d1bad018e03986a3085e0684169400f800e137c09b827100e6134c175832f0652057c121800f030231e43ca80631b5a020420941818c9e19940c0856d07a615da121c329065e09c426986a305d60b4c0d0864309d2073c08383071d9a11541408e2104861eac1658a610825041e0d08137020e2d842b18cc685a7134c63c82d30c9e19940cf414b86a203b40a54487934a0b7c684448389fe051c7604481929a24f40bc8950881f279c4a78ebd13d50e4620089d284731a8c003419993d20ffc4e641978afe15742fa85e0821f066c087819905a902ae055819b032d043e11c819d021d06960cd80aa820f0c7c08383910349052e228848b0c56170c0a543d38a6a3c1212dce651cea096a1dece19180208c461a408389aa16a2030c157001f003c175876d183e018425f8c511c3a3a7a031c79500c6020a18fc107063d0d46296850516150c7e36b816903f313fc0a380ff063d071626983f107de397c1de85610d29019e241848100cd06b60fc81ad038907de207817480973cb46be4045808a101c1d781570c9e2d32022c6ad0d6a0bac1e98b4d0c9e121c1d6804b008a0d440fb442f8dae05a21e9c15702d10b4e7108e62827704ec37e41f79d1207da0d0cebf1d4606847618bd083f306b463b411388e2134c08940e181c207e416985b6822701fc08983f10f5618fc2c285e08303387403084508227120c2ab81110ef2190c79d40e183f215040f940819662026c09b800d076e134c25d8113030209c407083d303623b2c25a85b3010210bc76644ef8336041c36f444d88aa194422644e98cca157c5b086c4834b03fc1b381a4881f0b9c2074419940a2b143c58ace881f1f046c087c480af015c0e143f58c4a3a4c27e43a7874e00fc1d743df83620e8a1eec2310c860c5c1508e9707490efe1b2826087271e2c4eb41bf881e33cc0df4357932e0fec4cc434186820f7a1a6c3b708160fb20e3c471038d0ad61498e46838f102c2698575038e044a123c24713ad06fe20784d309de06fc0598b68851f119c5174283807e0d5a123c93913263c544f5423d931e274c49a8f1513cd07be49589b9130a3c544df41cd93ae274c0bc8974836304ec73f4007800e3d6a0d1c1a3125e03544c441ab875e0ea429c835a830f19d40eb81aa81c30a0c5984007800e1a7c070400789be001c0b7403b89760d32003c00701c218ec57b83970642135417b8b4d048e02e422884550906106c20e81ef09fe0ee42a6828f007601242e9823c810b01846db400781c2137c04280e10c761a7c74c818709be39c4003816f01863a6426a83210cca041408181cd0cd21dac02381b0830f137c1c984830bd6137c1c98b3105ee104c0c382b50ef2151470e439385ee16340a7400789be1a7c31d84d51e52112c1c9809b000e104c3d54393818605bc0ab832115ee07343d585db0092104c2bd8b98856b053c3bc81571ba502160b784710c7613541908084851f13540a7848308a908f626f80e10c762d3411e8e990cca0dec7ae42838976026c1db83dc847b05bc19084e8810b04142a287a905ee04dc2258e5f0906053c0ab808501be3ca42b8823d0ae5073628a83b88263) (ReplayFast.packedGroup 6 0xe6c4bf404b8096057c00784a3002a118408780d101561abc4a683ff010102ae0078015098a128c27287630f7a057c3a986af0ce60bb409b84a3129a25041ff83130902075c1cd80ab006e02ec11b84ff08a108563b187650f7a35d43a989571d66268a109c633088908464d0818312d9034600780d107fe0054251810f0d6a1162068c4a3098a003c00a846109ca1d946ba810f0916003c00a84a3098a118427287630f7a1d4c08780d1001e0054251810f0d6a13140af84a3129e253424082c9073624fa068c15f1281012e356804a811b257c3a686e708c2128c20b80d702823b7c1e184308097012c0f38461098a128c27287651aea023406885011241034637380d10b4a259a046c1e70946131423084e50ec61ef43a9804b094613943b286e7085e10b427e8921049e259a025c6ad0d6a079c02583ff13ce023449a404b83ce131423084a309c21d8c3de87530eca1ad417582110096128c4d0817912d908460f386b5098a118425184e10eca0bac109839b042224d449b82c91249084e2628461094613843b2821309c60a8c10a89e702f225f210acd7509b20ab44c74213926a05e4491421189c61e4c4c841e7801e00520e7c2a10c4a2dfc77d833d07d60e920ddc6150865043e1888588811b02342eb40a3861a1622007c10f1d32028c00781bb039e079c15982d9139a13140038211094208e41148a5e83cf1aa400780a30376073c00383511e96079c108c3bd0399079e26289cc839f0c1417f8aaa839b004c1498998831b100423b40ff8c860c5c09b82f305420c7c1188d6b04a213bc721802901fe05f4727818d0036095c0ee8248838b0c0c13340a38146003c4d441bb89d6137c051816e835b0b6c25384c70606079c2728013059a37aa0ccc8751525044e5018abf14ae2adc26281ac81471a8c00789cd021e044c35a800f02be13140038315014606ec50682b3033224b20ddc4d707f2174c05e82d108e20fc40ae8f29074e1764198419985c6139c3b286e71b86270a089c1130d46003c4e64113801e251400784c513860cb40e140d387f208f2056c7650dce00b64968875130d003e007810f005a135c3b08635017a111c224804d042900b6007810f000e00b405683f907fe034c0cc8965017a3cb426282d907e226842e1821281a702b4007810f01a636f47bc40d3805a043c00780ad0a0e0b642518f2d02960d5c05082b4815b00b4007810f015a3cb4069800712d102b6056802d09461314273876f0daa13c408982d9045206ec14989a0822700b4056800704562592056c02d001e043c35480ac81a7269416c82ff0526071419240ad800e3cb4056896913d626942cb8b76815b3d0425184c509ce1d943b78d750daa044c0dd8eb30526268a016c007001e043c056802d07f20ffc0cc89b1098a02f4796815f07e226841d085c3061637da016c0ad001e043c016850502be128c4da89b1098a164c27387650e823cb44ca80d30616170c108862b017a0b144d583b309260f3c1a185eb134d00b601684df01131ab40b8402d801e07340568007016a00b41fd84c50112073c4f543fb8982279c2488936805b24844b38969098a00b2056c00f015a0fec35a814b134d141e0038dbd1ee902b600780ad0d5207321fbc4d7017a0fda0e6c15f136a057c0e64505800e057c4ac40ad8d52001c35a80ac8a033acc49b44fd924221d44aa44f1801e13ae796810e801f17cc00743f38d4605ba007c3f3001e13ac1ff894c89d7003c1f98951000e020625184c509ce1d946ba894d12763d3435682291285003e1f984a309d60fe41ff81990622003c04044eb87e613ac00384c70946139c3b28d7513d210ac4b482290d5a26d2275c4a3098e139c196c32d0ec513a60e1894689ab17344d944bf862e382a243ce651de11146280809c882700040304251854235920fec2a103f9079e16d81e704a23bcc372811d0b3d079e27582db04a2048c77941538dce0162087c15312e63dcc0a9810f056608744e4410f82a6043c35289cd02a60ef40f3810f02a61314272876302be0cb44a241758f8a05d21dec4671385079e08786a502a6273426282b3138624b40d6c1c31b4601620cac32d03cd054e08784a3077a06b41fc83ff08a2078c20989e712f611f40ca87af0f7224d46b8874502a611660af894c882711440d683f9077a128c087841312fa065475986a5124635d44bf823d02be24f2209c45103c606b41fc83bd0946043c20986a513d610ac0ca87af0f7224e46b8874502a6057c4a8441388a206b41fd83f9077a128c1878413137e052c4a7851d0101104e26282e51d66165c3d7845903a1054e263830d02aa054c27280a701da104a228c1ad07fe0fec1fc84a3021e001c4a9895b12ca1a944b4830f0296257c49d84670101073e25181ce835b114400383bd021e1a8c0d6445188a20ef40878487000e1a8c1aa448b82be3d32243c007094613140bc84e70eca35d423ec9e71d6625920d6c1ad12f911663de8519014110b623b87650dce10b2228c6b5021d10be4ab875d134510b62d2875d126d10ae4f58eb312d1104e22b8bc887a7158c5b043d181da029c2e18ecc877b1ab4087432d8f7a35c42698bb71dea1ecc249832c874324d42d28964811324e4044896886ab25a410e89e886a30b6416e8a66859b04540134251894e0b32124c2510491)))) (q (q (ReplayFast.packedGroup 6 0x96c2ce81bd1e8a2a64532861500f100b60078043003a005409887630f7a1d4c3b28d750dce00b45008aa9154e125c3ad835f0306021c527858b1b3e29ea016c043003a003c03080151396010c09887651aea1d8c3de81391392060c001802d05d2062c4fa802113ed01867a5806103cd07361828f2b0bd207aa030c10f0086251200ecf730039013e3a980f704250076354801d0086273200ec061009e010c007824f003a005423081310eca35d44e584270c560c14262804305ba3d140098615051207340dac2f3064604dc18c823113f201e47538efb04ae0fac12481dd1eb100761278305098a010c007801d08c2043c11e8a36803b0c142628ae114660b741338aa505422b64233855b003a1d8c7848a8880c3010c03086b5157d04a63e186cf17d501860278043001e0054087806102be26a2028c461082e04c43b2874d08621d9c37187630ea231f43158631074a12b40768731057e014409440618d6a28b2027ca0d001e010c0da86a904b6013c5078a15098611841828060809f096c0e781310eca1dbc3738d750daa3e0c6ec88751786013c5738a9d15563cac0ec81e914d1013e230829d009d0766178818b15b9073e5718ae1098a015c56c41bd8e5a05160e887650dce05120dac0430d6a26a20d1c671061e31f4388862d0c6208ba016c6e7008600b20d0c1dd003506660cc8a0283170a84156417b942a043c4f640fb81ee18cc5f5407985e204e418c82a104623a9c77d825717022dfc124833d055d010e007804300f203ec34f84a30d32005409887651aea08ac23e40fb8946003c07d871b0e8a04c400a40fb801e010c03c80fb0d3e1a642518b3d002a130c23084e50eca35d40c5897d0d3e005434c84610986128c27287651aea05ec0c5cb3d09460684105821f02d62a2c13c8a768313025404783eb057505ee11189e682d718f40db842307a62bda098c4c30bd904b609c833b054204c45a240bb81ee03d44a0407980f2010c00780bb002a1a6425184c308c213943b28d7509a903ee05d8e5080f3010c251800f00f202ec00a89950986118407b84e50ec61d943b387091aea1b8c34f89b10d3226cc51182a905560a5409681b504d101e6021867509be03ec1188079073632cc0f8813702d501e6021807912de1a7c11089b0829b35d43738bbe826319d41788a4503b20c6c11881391702062c0c4839907d62bdc098839680f303ec02181e70d4a01e40bd861502be1a742518461098613943b28d75029a253433e894e82f70c6c33a82f1046204dc16a81d917020a7c61a82730a5200c40328dce80f3010c07d81e70d3a0a7c02186a500f2248c110893480f3128c23084c309ca1d943a686e70ec60bc415c807913a9053626184a30b12028c154897d1cce25ea07dc043001e02ec00a84c313061a644d9869f059226c205dc6a3008501e609984171b86050406b8078811b077425f404b86463942021c0bb011a012c251800f008603ec00a84c308c213943b786d512d2068c4d2410788c2004a07dc4a301f605ec00a8461020e06f40a6417b843e25fa07dc0fb0ad6128c00a84c308c2004c16b89928087003c025808d0176010c11289688087128c00a84c308c213943b18d710c26010c4a8821f045625fc0de89e88087005425184c308c213943b18d710c261d946ba817b12a2264c16b81cf13d605342d58042839f3c5c340825113d105ee00a84a309861184272876f0daa264c169802281f70bfc4d2403784620c6409c803703b20bc45c081ce811b07ec02584a303fa079c23084270e5a18cc04680fb042a255c3548229134103ee112823105e604dc2518461084e18ac087893b05420c644fc8dcf01f6040410f89531c8605f412b8ea71df605ec124408d844a128c230872d0eca023449040e78c4a039c299425985960af412c429787b22912117c22f091907f602583050946003c14b81fd002a118408784270e5a07ac31987630b861ef4354821118f625020fec2970ce607ec025800f0d5207f409b8cb3043e08ac4bd41fd802a1184339821f04560a7402781fd13f5068616e8e6703410abe22089f8852f07ec0258305098a128c007801508c2109c3198297047a268a14bc01509461184087821f052e253c4be813900410a5e251829684a3162c02141fb8096003c12881fb0d5208ac4c741fb860a1314251829905ae16ec009871b08c21d143df86a903f5094602584a3049f003c00a84610e5a1dbc36a8305098a17dc11ec2dd00c30a74009404b809601844da40e7948a0a842c18dbf1689018607380610096089e4ac82271361039e030800f0096005456684a308c213943b28d750d521352030c4a3001e012c00a810f08c22b3405d8061026e128c4a189b107fe13843b187650f7a35d43a98183132a25bc010800b0ba9018600780610029034609d80e680c31aa4251810f08c2250c4d98061130606f44b7830f0bfa18ac3198995054208c418c83a5186a040407d83eb073e0ce2030c0a51355010e0eb831905ee04dc6c881f50cc6023c03082d5041a02dc02140bb80963d6a040c6250935012e0258081001e005423084c309461ab4366842a8103128c00780bb002a1ad44f4808109860b2405540819326057c04040bb801e24e400a85d70eca35d435a89e909b202ae35689ea80f310c41578078810311844a881070146) (q (ReplayFast.packedGroup 6 0x35c0a08433086201ec29882b70e6d06261f0895e827f0ca45364079861e1314253813f002a11840f58c7d09ca171431987650dce1064174874d0dce01e43c5818b155901e65778a6f1566035c0dd807882ef0c3c26284a7018205dc0a9c4df0d5a03a2043c00706aa001c253830f010e257c23381eb0b8a2592043c30f098a129c171808703d613942e287650ace274a043c467010d014e00384c500a6054c02b895e82a70c3c26284a702a605de27281eb0eca1714373805913a5054e18784c508ae0284043840703ed021e10e89d280a7129c18789e70a3a0112004c13f0012014c0a98015031205dc20584a714e211842eb85ad0eca1b9c3a68af3082e035c0a08431010e0d02004c4db0272074c0044189802a0c3c26d84a708c2061e0f585c30699054e26d813f0272078c004801502a627ac0bbcd2113ad054e09c813f09b6078c00480c1802a0514230830f0ce2075417184a702661be40f58c7d03a21d8c3b2876f0b8e18cc2ca86dd0dce05dc0d180c10285051600a8aeb0df21d940a989d480a7001402986b51369014e2628139027e136c0038009078213cc0e3814512ce014c02b8a5080a70b9c18784c50ce2178c2538133014207ac63e84e503a2171c2e4862f0eca35d40bb867f0a56014a0a2c139027e136c0038009098a071c0c382e3094e02840a284e4830f1ad44d9417b898a015a0a6c4650319041e250897480731aa42e78394801312e417a83d71c7600241e380391c4d00de4eb875313350016002801f006e041c4b583e10452254a0a4c71b0e8a04b60e18974820f088c0024037800a00dc252822312d608a44a98329020e04c44b68765095601e201bc005044625f2002c005064604b40a489e7131e00dc1ca41498d521a7c169801f132227ac2798015090a04c43b184db08160edc26187bd0df61a42096c0050292279c096898e82931aa44d181490d3e27aa0a4c4c5003a0ca47a08bc30e361d140e189d4825b0c8c00f83e10729044e0e18a8c81f7102c07d4005800a1424252832309e6005409887651aea3d1430a80791e7d001600289a1000a0c8c08380e786520e52002c69f053a007c1e08a8301ce0b743c383250e2a1c5c38d87bd1aea1d147a289a5098a00140e18a7c81cf1a7c073410789860bfc16e84a50526041a073c0e705fe0b74252829308be1e1c14d87150e36162c29587bd0e8a25fc2628e47174a05240e184e708d6170c2aa85790c1a0fe4304861f0aea1e5c44b848881cf039c17f84a5003e0a4c22f83c10f0e0a6c38a871b0f7a1d14002829305fe044c49c826313ad044e252845f0e361d140988015003e2dbc28682df08ee0fe407dc4d7076e0e7c1f740058a56129426286910292139c0e1860d0c3e1e6c3c2821b0009039e4c080e705260b74748871b0e8a1294098832901f629e426281c314e903ee10d8a4d098a070c52440e78d3e263a056cc9b1d160ddc64740a581863822040c0810e861a4a040c4c901f5013e07a8b0a805b0b2c013c235047500963428e40803f002c34c80431396010c00f800f002a009c4cc84a502621dbc36a845f1351007e013800b0102007c01682f30cea2914027863d0846009457b8209072900b60058699004e007c040800b0086003c00a8f4b02621d943b78d750daa148c01689cb094a3caa016c69f005a162c05a84dd026e0bdc0c38d91046e0622016c02d1532088c539402d80460c044b9401f805a08c404082f30016003c31e81b708460a84032810b1c46007c727862107cd013e34f800a805b3944016869d001500b60058043001e1a8c05680e7001e010c00580ad0d4604c43b18d71009e00b451480a5146100b609887631ae2002c0218a95005902b635180ac81cf12947ab8f55040a2a6a056cae115722a5c13c8ad88103009c7ad404f946e184c55e402d8c26028c5424025854208c409c812d0676076c5bf86210049009e351800b80862734005800f002a010c4cc801d88c213141858633009e11e42fe400b803a06640168673004e12f417d81e70102002c01b80e68017007401681990086009c0f38081015a044c7b9830508c204c40f5876f0b8a1b542dd822914e6002c5234113860a11842628a9905ae0a6411c8012815b010c4d44081808626a4115814c804f06b42308199005a010c013831901020bd411882a1006e044c50683f50a4a109a040c043141a02b4098402788c213140da8081019e009c25389ed140603d4188829d0b35009e0bd810f0262009c51641b5836a129c4f68a03040a27f20dac17b021e28b42818a28835b0664016801d0086003c56f8ab9042e283c18281ad050a088c5198a9715121d8417a823105420fd20ccc6ad0059053651a8239021d01866ca8002805b3d2c0308043003a003c00a846102621d8c3b287bd1aea1d4c016814d0332268455481cd1545066602181310ede1b543b28d7508c206640da822b157906d602181310ec61ef423087651aea1dbc36a8199030604e400181cd14ae2a1401080430a4506662628abb15ca0c1416e842700263d142dd862b051218540da8a98829b00b40af8060805b003c021801d00c2005409887630f7a1d4c3b28d750dce11840168199029a2a8c0e68aa68333284c55e8dd915b905366ba86e7027206f40c18003039a280c0cc8a8514ae08c465982f1000205320decabb1422) (ReplayFast.packedGroup 6 0xcc11f80090d4603fc03480e913420c24079828d1a12079437a845700ad01a62638069094a01bc03c8a5514a2070c1db84d3176e1d8a03cc4a5098e000c6d88d7501a62692037c30901c23422034c48513461474684405189be005c0b78017129a00cc02880170d4624ec37780030f72019e3a284e880a3005c4a74045802e38ba019c6ad005b137c00b816e804f181c26983b707bd005e00f823f00122e3c00b402586ea352a00bc23f0012137c00b80250d4606dc0b8815716de0be2012c02502be0f1431286ba804b0a841188139063a05c41748e4302fa304424c4017847e00242ef823f0012137c022815f09762dbc35d86250a660f842d7802709be01140af86bb097614cc2d7801707c218945b78033047e002418e823f001200b4179802503260a2412e814708c202740678051068a11dc030c391137101463b386e3025604bc07b8069132d011626f803302e21ab426f8171047e00242218a1b02621d946ba84c3086a01ec022805100f218cc690899a804f02c405b81930821005e11f8009017a08fc004831d09be005c0af84bb16de1aec29983e10b5e009c334866717be1d841ea8af8804f18941798025832600945a28026808b286c09887651aea130c03080451346000c4ab4017847e002401984df02e20a9400b403380de08fc00480bd09be08fc0048015008605c435682a505d20ca418e8e2b020603f40648e870146030416581df006630540ac80671a32029412a406780ce3b2a064c015047e002418e8e2b01fa040c26f804302e20a94174865b01833a1c05182cb1df501be00a847109be08fc004804302e20a9417484d706520c74060864d0c9e01bc05e831d1c56040c07e80a3069e0eb2060c0bd08e21ea46b5831d1c56040c74380a30596077c1a7848706620eb2051c1a11d0d0156673843f1a85005e21a80170ec101460a28966802f005c174831d02be09b477f82cb019100ce0198ed680870c742868b6f073a0eec0ae401d823e319a007c0eb14750026007846100120ba421a8055000a007c15286ad003a0c3407a86c7014635c423c87630d9611dc31583f900a20c4c11880430062063c24c8e4f00ca286c160810b02263ce40bf83f080a3028c25084a50d5a1a8c57980f9155d0076004800500aa003c00e86b50d4608c4189801f0d5a0a9423082e9086a030409880fb0ec61d943d687bd00a2044c4f88c0513dd044e11882a516fe0c4c174813716622e0419e816c80a304c43b28d7501d601445208003144d014609887651aea1d8c3de8c0510ca289402887ea803b00240028055001e1ab435186b5003a1184060811281d728e40018a20803b28ac00e8a408087033c18684c3086a028c07a84790b361b2c144862b074a18146e7402f8782010a007c01501d6002402a8005005e003c3578055061a1a94269840b090a038477e80a70b7900be351830d005e038622b800f098e0b7c0508607080e090202bc3f902ea07ba017c6ad090a1a8c26f86ad001e00bc003830d098e3bf42728deb014e1d8c07686070f7a09c42078057027e03840ea82e504ca084209fcd0912ad03ae0048055000a04fc0078141038e03aa0a0c00f02821ab406084290b86050e269834c82831a8c4a8413f8d5a1a8c060813f1902018c4a6413f948228f4233811380c6254207dca3f00c6290a075c46b051d03a625284a115dd030625284a1147501564b5800500121a8c49e80550182119c4ba40c1894a342406040e7821e25fa060c4c7094a13943b18d7112fe0c442fe8ef50c5603b4018896c80ab131c35682a5151e03046b8828d15020c4c02a40db83d62dec77e40c18ec6044a02bc0a7065e00c422d86471cf638842c3836480133944002c00500120304356897d02be015c49140c18d46001202bc97502f625fa002c009000a25ba01cc0571311002601c8009000a1a8c4c1405382be260a01cc009000a260c01c805302be0ca423089931956018c4c74053800a00244c186ad001200144c1803902be014c10e895480a7002c55089ff1496014c06040398012001435a8982801300243518038810f24d43c589d280c3279c49a805713a5011650d813101ee1d8c3b287511aea14bc49789d312be1d6c4ea40398012001426f817109ba0c8433a84df033e001c0b581a9003e04e45b783b70976026c598849d01ba03a406d839f08420ee42878c230b7a0d646e3847507c607b47b040098012001402286ad008a24a401c801e808b018400f80eb1eb62dbc0228087002a1184187801f1ece07ac2e180e680a30c3c23084a503d6171c63e862d0c2a185c75380cf00a1039e26d834c808b018407580e7061e11844d989b1094a0112075c0611369021e28680fa80c3057c04380eb000e1ad403040eb802a1184043830f003e03ac655830f008a24d2075c4db1436061a043c15f1271018649a8937124201840c1407b926a24dc001892080f31b9c6ba807915e601645384079894e0b9c02b868114d61644578400980160014004808700f2383403d8015010e383425386f90eca1b9c07582e30286035c4eb40eb810e383437c87650dce136c09c867312d2275c0c080ea80f7005437c87650dce0e4c4f54079876e136c1e084a7026604e433884c5061e05dc03c867b0ce612e40a9849d03d631f427284150b8e17143b28e810dce1d3409f862d0312))) (q (q (ReplayFast.packedGroup 6 0x162c2d3802b003d009e29a8cf8803719dc33c8028802f0a7414a89948027000c4d78963043625e2007c003131a09d44f1400b89a21272003c9e30007005c00140058cc6004a001c003000a006c26280070071001600280070d5a2642001c00700062492003c00f0016001c00d851d1e2a118419480270b3a1ad44d540279e2a316c37687bb06be034c2c889d2801f002c0018467125d002e00d84c50016000c003800f0037001c001806f048d003e007892e802704e418b81d705d6367c16a8099012608dc1ce81a50035003e00185bf126d002e253855109c9001e35680059eb6000e037800b000a001c5c78003002e003c2338988801f003c0028007063a000c00b806f1326263c4c48305094207ac2e180bd045236bc4aa400f800e000c00b8052800f001c0018017127e262418884a108ce16246f58efd015e02342fe40078006005c0378992800701bc0058007000a000c1918062800f009c00182d7053201bc0058005002613142dd8ba50e2e1c6c2e18d750e8a070c0198007005e003c05e8e7a805f000c019801700de002c00284df005e3cba019c013098a000c2dd871b0e8a070c38a87bd004e01bc0058005002a1b04019806f006d00ce1fc89d3128e10044dc83b70ec202f4126826e802701bc0588013004e00cc002806f0016005c017403380de2542017cf2d0075004e00182d7053201bc00a80450986019c25080d90386004c3b2876705621c143718245038204ba013c00302a2012a001c04f0d6a013c019802f08ae118423380150652057c01384a513a6034c4a380510005009e027802f02be009c050402f809e00cc037800b000a00bc2ac82e113a607442c585910522034a017c04f02be00d4019806f001612ec09b83b7004e09c4030801509a635e401740358122013a017c02f0942274c4dc8401032900be1888135098a19c4017800503fe3a046f581eb1dfa15f403e83b501e200d2030c04f00660244087820709420182013c06f00160edc01984bb000a101c1268097002a009c23884950ce614b44a74097809e00cc048810f0d5a1212048c6ad129d0236072801480c72e3c728404f818226cc354804e8077135c18e82fb0ce612ec09b83b700761d8404681b1093a025c08183630c22024420d8b990a7a0f6a027c06f001600144d985c1044d00ce051806f015626d200fc1d7062e12c41b081d7062e12c46cc819d08260e1c0fa400981f22652002c009009e00cc262801f000a248c62d86e70eca04b2027c00902be00cc262801f000a25bc0a485ba8067007c037897e803f01bc005804f061e13140048005076e007c205803302be1abc052801500c6316c37287bd0d22170c62640a5801200cc0af801f0d5e00141008063926e15644974033803e013c18784c5001200143548063002a00cc0a580a080c7002400f86a9009e0c3c262800508c200ce06484850485007e02784c500120014019815f003e316c37286e70f7a1d940c18552803f32ac49a801f125d00ce027830f098a002400280a50942119c0198063136102964e982231355013e0048005009e028e2ac806780de275a027c04f00de02aa027c009000a013c051806f12720cdc4da404f809e01bc0058009000a27ac4da89d7002a19cc180802300761c6c35489c10e8a05344f4404f80120014261806f136a275c18084a100670b5c290401f88ce018a004c01f001224fc4a3801f009e1564019894e803f019c027801f014a0c4405b80150622121406d81c7014102de2428588814b01bc4eb89eb001215644c940a380de129c05140678066013e03786ef009e253449e89510e46019c3e2404f802e013c08380a5002a25d4037897f0622119c0f580e90bf90296083806f01cd013e052801f009e005407080b7061a274c2338c7d085203a677e8deb01cb18ac1e840e1861a131c39187c50dea1d140aa80a701c2128400a8607014206344dc40e1898e0c3439187c50dea05540bc806307f2115c05385ef0029013e052804f021e02de25089d2809f171402740a580de264c05280b193d615644eb40a58d5a3942037c06f0be600142ef801e80df029434f806f0be6007c2ef86a3072901be34f80b701620ca4037822b13a502de2f98699000e2bac19484c301620b5c11f8485003e0a640098301016e25f2069c55912bd02c605880070d3e1a8c74c8394819326cc060c559135502de190867505ee2cc40eb813b00f502c635180150d3226cc03789aa814b1a8c7ad40a389422872046c5dd07ed002611f800880f712d4072407981fe0f72028c4c70f5e1ee46b887bd0e8a101477a87b31d76139c05380ed00a101be212834480d333a46ab84391a91015e3a986eb0a6d01462e1862b066500b609e808c802f005c26f816f005a08fc2218008808b118413b403389be0cd2016c02d0d6a007c00b8e5100a200cc00b8057002a118407a804500d2129408785890262342415487630eca26843a88d750d4619fc578861500dd01a6074810f0d462bd2022c057002a11840288017008a129408785890262342415487630eca1d446ba80030cfe185407a80690d46126453580ef02d901a63518a54808b011402b801500a200cc24280f508c208fc004831505e604dc00b810f026234243b1875100d208c43518e4315e605f4037c52f03c21262034c6a31569015e0228051098e) (ReplayFast.packedGroup 6 0xdac015406f86d200aa022c389005500ee022803a804f17d401340638d56000a030ccd300c232c202cc1230309014e1be802a80a311a4015404b801e001c2368352808b028c675843f1abd00ee6728d4b0876353a01cc41f079100de0058002806b39bc012c4b30005007601a8025003900d600e82c3022e046c62f40318abe001a017c26b076200aa016c3fd0055009608a811d02323182009c2590a21003e1d780250055001e1d58087005500161a1802a800700c40018005001e0bcc09b82a1005a19d40e481b70846020c032800701be03747118367052e004a003c00f000a000c01d82a1006200b434c8083002a001c254863d026e0bcc0e4804b04623a9c72786150c4201645de8af70f5e00dc01c402d8062012c0178305016a003c00182a1046200141798137062e390c0be8efb001e000c150800505e608c412b8001007600b403c83170a52005430181010336117420b80ed0072179c1ae4031800a057c01c8035002a0114017800f0006190c07f803100a203b477a86f50f8a3af40314045800a003c001829f010500de07a84cb1ae21d4479e8beb1692014201ac00502be00e407a84cb086a003c001829f05e600ec351802f06223bd428b86f10dea18ac6ba87c502da3a9c30a8063001e1ab4003803b09521c8c3f58051088600d2001c003008a0052001c00307e600da022c053008a00ea029c6a3006d011622e806f000e014c01b804b0d3e013c114803500ea01142a782c680eb014c002804b052601bc00382dd01ee02b404d808d064900de017807500de001c002805302be00e401d84a901f200540798bdb16161bc42e18d75006e00d41728eb30fd61a0402286150286027a01bc00502be00e40298bdb0dea1f14007803708860144391806280eb00bc037800700960b7401b8053038a00e403a87150f7a1d4c04e407580de001c025845f00a501be02986990d5a012c017806f0c6603dc050803a80df02740b74037899a01ba007c00f009600dc01d8075009e09e40644075801e08ac025406f815600e2007c6b5009e025c151800502be00e435186ad005e133400787af0f7a3c24037402b80ea269c35b802a80eb08ac02786b3005501861e683cb19a101662c383be806732f466c8cdf00c2336a002c1711ed2001402c8169006600dc351802f009e014c04e844300a21714040803a806705a400280530066026478186e50e12000c00a824b011100160b8805902d200cc35182a30d6a00bc02780ab0d5a001c05887c10e4601441cd803701aa01d42c58005012102c63738b851e0600da056c2ff0616012c044c6a3005d01667b4804f006a00cc02c8089000d02ae264809c81070bcc09b823106360724325808304c20a042b180b716c1009605580ad004a02c464840bd80360f6a005c4b3076e002a05bc20904c10276001801480fb000c04e815700f9027600184fb07e101f627c84fb1651010e17b8f24800701f40258003000e010c01b8279007501f6001800702be00cc02180371e2a00ea037c72300a1000e044815f00061d8402880bd0095000e0218037020a014c11680ed007603640af804b0d3200bc18282d70532008c00187170e321c143718245035e049a021c06f0086012c027807d013901663ad87b90da6016401d409d845200d2021c69f008501f6021869f00861a8c0b88043167a057c02580b700a101be35180438086057c01986ad000e1ad4027803b01ae01bc2c88035088601f2031c6b5009d010e05a876102e23cb402181030096014c1498063017e02742a28035018208a402740c1816a05c40258043008a3cb4029829300c61d8408180bf013a151401a80c101931aa400340c185b20bf4192409d808a0bcc0a7809d093e001c16e83250e2e35d43408eb30b16364401a40bf828e0b4420140bd8d5202de111804e816b012c10f8050816302b41b98c9e815b02ac012838906e2324a012c38d07160092055c0ad1d160e3c1bc8d44814b06e469140a3886e10e46764087810e0dec0b98190810f0dec043838106d2324a043cc8b06ea34c2027c04f010e1aac4f34087810e253402780a302c224d2051c0a51362028c38b86e71bb2274a051c04f0146029405f89b0810f021c4d880a58d6e013a043c0a513ce021c13c89d2814b1aac0274087931e013c04380a501da03d400a846f0d89021e4d0804f0146013c35589e7010e0cac4d840a5810e02ac4d84087810e02944f48311099a013c05880b502ca24d205ac04f0d56279c65680d713a502c607980f5134211fc00a408781da02944f48ef50de21b9c02786ab13ce059404340ab815627a477a8d710e2a013c35589e7015f0a7427640ab8d42013a052c6a7009d028e35089e8814313240948eac805311b42068028813f162c01a804f013e164400382ef064d0076050801d024a048c62e40a198ca33740908cc2813f02d43588045006a164c0274097812e02663568006812f014c01b834b0075024602780070b1e0112046c7170e3235d4371812b019e2cc404e8045058e001a03ec22100a101be00380750065019e2c780748007000c04f406380062ac2030c00304a5014e001899e80a3000c4bc404f80062782025c003135d011600189c68077000c4e840398006252a01bc003131900d600189628067000c499402f80062792015c003137500a62668452803f)) (q (ReplayFast.packedGroup 6 0x80c003801d000a005426480110ce2013c6ba84d9136619cc24e83b30e72105c4d540018046005c1018003000a005400e8689004a02bc02789430032059c00486c701ea018c378827f1aea25bc26a80210001001e2498005003e001c065800c800f02840118493000a005400f802f002e00743448025000602bc00389ab08ba1eac1f680a70b863a544a1808101661d845dd8e210a3600f41838184800f00bc00f800f0056000c0d5804901a5001600f802f002e00740128007083a001400589430f56055c1cf8b4d0c9e0e9a002c023002e00944d58003003e00bc057802d00a200141a383530a72003a003c0330052005c00e8025000e002c2f58943006201f431589950b860322003c023000602bc0278017004a018c4d9858f0066007c017802d0086001c0238d271ce201741a38e5b007100ce050844c8053008c3e286f50f8235d400b801d004a000c057804f01da3bd44a180811252136400d40278086355200ec025002e0072012c0230456013a002c005003e00bc699401d818226d200dc0631365006600c8311060626d200cc943060a2542009c04b015d0036050887307dd001e0118667005e007c007800d002a00cc01f806d00ba194c003400d8cce00bc00f800f006600fc06b806c80170c440144007804e00ea001c019004a0074006800b008a3404003825f0152000a005c02f003a0f9400c8025009a003400e8041001e17ec32c85390aba15dc00d80c1002e199c1a7800b032e17840388e6d0b0e01dc383803514c2059c01b815b0172004a026c1370272005c0b34007803a00640128d010152001a020c01d0f2a0032015c3a9005500de0208e3101c600da025c1bf1251011e023801f00960224048802f1aa9011e00f804b1a8e0264023404b803e325464e8083008f00bc05a4045804a006471f401385e2004a021c0430a6a1804050801f1ad2018c2db4043803e00bc019828301b500e602c8060806700e4019402b8056033c0158043191201bc64840438056022404e8d2e806b1fcc3ba8093006900e602180450071010e021808300a634c2021cd3500ea351201cc033011a027c6964033806634cc69780871a7500ce0198d4300f2354a019c06f0136352a001c0b7000500c603480028017002c00140298052000a00ec47b000500662048002802f1adc001401189ea000a006c48f0005002600489b48003000c25b813702c2075c17b80a3002e00040068e83003232fc598804309fe007418b84b1033a08dc05e82d5092a341c066827b006200443314031800611cc138401d8006069c153810d0a1600e427b835b0061006600180a302c20bdc0eb8e5303e6011c06c40118a6a14f4336400d801a000c00b805f00ca028c0cd82a705ee058465f84f900390006001801701460bdc0b084b7000232fc5988043043200440cd8065054e11bc00e4011800613fc0fc841d034e0134285855f09ee012a000c00105ee075c03d4001802e0bdc09b80110032107406280c30066069c056800109061e7a019c003099e159422a40238d66000a00ece530039007e27d8002802f00bc00b801f004602c4001864f09f601fa00fc003004600cc0178017003e0bdc0eb816100aa02142ab80c700f5015600184cf003a38b427d841d017d008e0018161003e028c00a80c100aa015c07c8109062235c438a89950046260202bc055132608144da4055928225444a18057127d00ce051801f054d00be27c8002802f000c27c801f0146005c001801f01460bdc0b084b7054e01cc6008e83081a016c5e48015014a02ec3278032804f01542f8804e803f000c35582f7012a2cc40eb8317003e3c34013820e803f000c25b80950086007c055806a803f0254017870700060bdc0eb8161197e2cc4047801f03e900b601680ae805f000c00384f7005d007e18b81d70116007c107820d01a233e41f4853f000d02560eb82f701ba0254798402f805e000a06ec31705ee04dc06e82f7026e02b418b82cf1c3e194c14340dd815a387c167827c81b7000c27c80b081b3075c74f8d90816302c400140d780ba0442069c6650cce0072038c071039606ca068ce03015207ca016c02d009d033e04c808300a63212064c30b0d1902be00180d100c6272c0678999015e26a40648945099a028c49682331385033e0678987015e26a4051892d01920a2c4a240af800602bc068c6a1139902be067898700c6272c16e80030192251419f899904620a8405787bd173a3aec18b89730d66171402740af80c6272c06489450e2a02ba067c0cf00c6272a067c0cf135209e44e140cf800605944968f151385032606480c113990326001816313520584496829d060a098c4e140c18d42000a040c161000500ae0158d33190e0244696402b818200ac0408d428183323c03a8c98817f112c327800e805f13ec01740b5816a328205bc473075102d60448d4c809b133c0268348816313ec00740ad83ae0c5c65980d081570c5c0eb8db880d3133c2378b4080ab01a402a843b086e338a01cc1470039002e1d1800b0072123a052c43d014a347c21f8d28814b10e405240a382ca000a050c4d1000500ae1c2802a813f0e0c015409d870200aa04dc37f005502661c5802a812f118c015409186f200aa046c377005502261ba802a810f0dcc015408386e200aa040c36f005501e61b6802a80eb) (ReplayFast.packedGroup 2 0x2e009400d8023000a005400f802f000602bc027858f000200b404b80268003008c0028015002e00740128003015e013c1018001010224a400387c1180a1d4c4b7899500c626cc2c78067089e035400980211305001e01180a1000602bc00b80250002020449484af0266))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24911 : (runProg 6 (evenMask 217) (s24911,get4 s24911 0) p24911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h24 h64 h72 h76 h80 h99 h103 h106 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1154 24),Z5129,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2047,Z6542,Z2047,Z2047⟩,(R u128 Z2877 128)⟩,⟨⟨(R u65 Z232 65),Z4333,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1409,Z5530,Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z6833,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z555,(R Z4667 u106 106),Z555,Z555⟩,⟨(R u29 Z1555 29),Z5966,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),Z7523,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4826 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,Z6218,Z1831,Z1831⟩,(R u113 Z2713 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4132,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z5215 u106 106),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R Z2133 u106 106),(R Z6580 u99 99),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z296 u72 72),Z4436,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u124 Z1443 124),Z5649,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2330 45),Z6864,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u12 Z580 12),(R (R Z4753 u8 8) u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1595 93),Z6003,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),(R Z7699 u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3632⟩,⟨⟨(R Z983 u84 84),(R (R Z4845 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1862,Z6350,Z1862,Z1862⟩,Z2769,Z3850⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4176,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1323,Z5309,Z1323,Z1323⟩,⟨Z2210,Z6632,Z2210,Z2210⟩,(R u124 Z3034 124)⟩,⟨⟨(R u1 Z414 1),Z4511,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1488 93),(R Z5732 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z7165,Z2382,Z2382⟩,Z3319⟩,⟨⟨(R Z693 u16 16),(R (R Z4772 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1712,Z6050,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z7761,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3672⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4867 u8 8) u72 72),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,Z2786,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4232,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1368,Z5475,Z1368,Z1368⟩,⟨(R u12 Z2249 12),Z6757,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z506 u76 76),Z4576,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1507 29),Z5805,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),Z7351,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3390⟩,⟨⟨(R u80 Z807 80),(R (R Z4807 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1788 u39 39),Z6150,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),Z7825,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩,⟨⟨Z1091,(R (R Z4894 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1974,Z6496,Z1974,Z1974⟩,Z2835,(R (R Z3996 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4031 u8 8) u72 72),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1187,Z5147,Z1187,Z1187⟩,⟨(R u103 Z2058 103),Z6550,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R Z2889 u88 88)⟩,⟨⟨Z267,(R Z4343 u106 106),Z267,Z267⟩,⟨Z1413,Z5553,Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z6841,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3211⟩,⟨⟨(R Z559 u76 76),Z4680,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1565 29),Z5980,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z7543,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3572⟩,⟨⟨Z926,(R (R (R Z4831 u8 8) u72 72) u106 106),Z926,Z926⟩,⟨Z1835,Z6244,Z1835,Z1835⟩,Z2731,Z3817⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4140,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1216 24),Z5238,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2151,(R Z6592 u99 99),Z2151,Z2151⟩,(R Z2997 u106 106)⟩,⟨⟨(R Z321 u8 8),Z4451,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1468 29),Z5678,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z6870,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4757 u8 8) u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6010,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2525 49),Z7716,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3642⟩,⟨⟨Z988,(R (R Z4850 u8 8) u72 72),Z988,Z988⟩,⟨(R Z1866 u99 99),Z6362,(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2774,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4188,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R Z5436 u106 106),Z1341,Z1341⟩,⟨Z2231,Z6644,Z2231,Z2231⟩,Z3043⟩,⟨⟨(R u65 Z446 65),Z4530,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),(R Z5737 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z7212,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3327⟩,⟨⟨(R u80 Z710 80),(R (R Z4778 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1736,Z6070,Z1736,Z1736⟩,⟨Z2574,(R Z7774 u99 99),Z2574,Z2574⟩,Z3690⟩,⟨⟨(R u20 Z1005 20),(R (R Z4872 u8 8) u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1937,Z6418,Z1937,Z1937⟩,Z2805,Z3950⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4246,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1381,Z5480,Z1381,Z1381⟩,⟨(R u12 Z2257 12),Z6793,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R Z510 u106 106),(R Z4596 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1527 93),(R Z5839 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7375,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3454⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4812 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1819,Z6182,Z1819,Z1819⟩,(R u20 Z2647 20),Z3761⟩,⟨⟨(R u24 Z1111 24),(R (R Z4900 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2013 103),Z6508,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u24 Z2844 24),(R (R Z4003 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4036 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1197 u88 88),Z5161,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2068,Z6562,Z2068,Z2068⟩,(R u113 Z2928 113)⟩,⟨⟨Z282,Z4364,Z282,Z282⟩,⟨(R u20 Z1418 20),Z5597,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2321 109),(R Z6849 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z563 u76 76),Z4703,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1569 29),Z5992,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),Z7581,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3596⟩,⟨⟨(R Z931 u84 84),(R (R Z4836 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1844,Z6256,Z1844,Z1844⟩,Z2749,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4146,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1281 93),(R Z5278 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,Z6606,Z2158,Z2158⟩,Z3016⟩,⟨⟨Z340,Z4466,Z340,Z340⟩,⟨(R u29 Z1473 29),Z5701,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),Z6909,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3306 128)⟩,⟨⟨Z618,(R (R Z4762 u8 8) u72 72),Z618,Z618⟩,⟨Z1659,Z6018,Z1659,Z1659⟩,⟨(R u49 Z2530 49),(R Z7735 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3649⟩,⟨⟨(R u20 Z993 20),(R (R Z4855 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1870,Z6374,Z1870,Z1870⟩,Z2778,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4206,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1350,(R Z5447 u106 106),Z1350,Z1350⟩,⟨(R Z2239 u99 99),Z6658,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R u12 Z460 12),Z4546,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1496 93),Z5752,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7249,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3335⟩,⟨⟨Z724,(R (R Z4783 u8 8) u72 72),Z724,Z724⟩,⟨Z1754,Z6082,Z1754,Z1754⟩,⟨(R u49 Z2578 49),(R Z7789 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3716⟩,⟨⟨(R u20 Z1009 20),(R (R (R Z4884 u8 8) u72 72) u106 106),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1948,Z6426,Z1948,Z1948⟩,(R u103 Z2819 103),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4252,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1395,Z5508,Z1395,Z1395⟩,⟨(R u124 Z2276 124),Z6800,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z517 12),Z4618,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1531 93),(R Z5849 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2474 80),Z7490,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3462⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4816 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1823,(R Z6198 u99 99),Z1823,Z1823⟩,(R u124 Z2665 124),Z3765⟩,⟨⟨Z1140,Z5072,Z1140,Z1140⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6516,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,(R u24 Z2859 24),(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4047 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5174 u106 106),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u45 Z2090 45),(R Z6573 u99 99),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2965⟩,⟨⟨Z292,Z4420,Z292,Z292⟩,⟨(R u12 Z1425 12),Z5621,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2325 109),Z6856,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u12 Z573 12),Z4720,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1591 93),Z5998,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z7625,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3616⟩,⟨⟨Z962,(R (R Z4840 u8 8) u72 72),Z962,Z962⟩,⟨Z1858,Z6270,Z1858,Z1858⟩,Z2757,Z3843⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4162 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1293 93),(R Z5294 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,Z6616,Z2198,Z2198⟩,(R u124 Z3029 124)⟩,⟨⟨(R u103 Z344 103),(R Z4487 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1484 93),Z5719,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z7017,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4767 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6032,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z7746,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3663⟩,⟨⟨(R u20 Z997 20),(R (R (R Z4861 u8 8) u72 72) u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u109 Z1905 109),Z6384,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2782,Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4218,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1356,(R Z5457 u106 106),Z1356,Z1356⟩,⟨Z2243,Z6668,Z2243,Z2243⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u12 Z475 12),Z4552,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1502 29),(R Z5796 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7344 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3375⟩,⟨⟨(R u80 Z756 80),(R (R Z4802 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1762 u106 106),Z6132,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2589 49),Z7803,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩,⟨⟨(R u93 Z1076 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z6436,Z1969,Z1969⟩,(R u103 Z2829 103),(R (R Z3991 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4320,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1404,Z5520,Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z6812,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z531,(R Z4656 u106 106),Z531,Z531⟩,⟨(R u93 Z1535 93),Z5954,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7514,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4821 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1827,Z6208,Z1827,Z1827⟩,(R u49 Z2682 49),Z3773⟩,⟨⟨(R Z1145 u88 88),(R Z5108 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2030,(R Z6534 u99 99),Z2030,Z2030⟩,Z2869,(R (R Z4015 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4027 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1155 24),Z5139,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6544,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z2878⟩,⟨⟨(R u65 Z233 65),Z4334,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1410,Z5531,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z6834,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3183⟩,⟨⟨Z556,(R Z4668 u106 106),Z556,Z556⟩,⟨(R u29 Z1556 29),Z5974,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),(R Z7531 u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3559⟩,⟨⟨Z883,(R (R Z4827 u8 8) u72 72),Z883,Z883⟩,⟨Z1832,Z6226,Z1832,Z1832⟩,(R u113 Z2714 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4136,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1210 24),Z5216,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2144,(R Z6582 u99 99),Z2144,Z2144⟩,(R u124 Z2983 124)⟩,⟨⟨(R Z297 u72 72),(R Z4443 u106 106),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u124 Z1446 124),Z5654,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2331 45),Z6866,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u12 Z581 12),(R (R Z4754 u8 8) u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1606,Z6004,Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R Z7703 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩,⟨⟨(R Z984 u84 84),(R (R Z4847 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1863,Z6352,Z1863,Z1863⟩,Z2770,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4182,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,Z5312,Z1327,Z1327⟩,⟨Z2211,Z6634,Z2211,Z2211⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z434 65),Z4520,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),(R Z5733 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z7177,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3321⟩,⟨⟨(R Z694 u16 16),(R (R Z4773 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1723,Z6058,Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z7769 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (R (R Z4869 u8 8) u72 72) u106 106),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1931,Z6410,Z1931,Z1931⟩,Z2787,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4235,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1369,Z5476,Z1369,Z1369⟩,⟨(R u12 Z2251 12),Z6758,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u124 Z3094 124)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4584,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1508 29),Z5806,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),(R Z7362 u99 99),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3434⟩,⟨⟨(R u80 Z813 80),(R (R Z4808 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1789,Z6172,Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z7835,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩,⟨⟨Z1095,(R (R Z4896 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1975,(R Z6500 u99 99),Z1975,Z1975⟩,Z2840,(R (R Z3998 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4032 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1193,Z5148,Z1193,Z1193⟩,⟨(R u103 Z2059 103),Z6556,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2893⟩,⟨⟨(R Z268 u8 8),Z4348,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1414,(R Z5568 u106 106),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6842,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z560 u76 76),Z4687,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1566 29),Z5986,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z7544,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩,⟨⟨Z927,(R (R Z4832 u8 8) u72 72),Z927,Z927⟩,⟨Z1836,Z6250,Z1836,Z1836⟩,Z2734,Z3818⟩⟩,⟨⟨⟨Z35,Z4142,Z35,Z35⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5254,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2152,(R Z6596 u99 99),Z2152,Z2152⟩,Z2999⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4462,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1469 29),Z5679,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2336 45),Z6871,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4758 u8 8) u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u80 Z1644 80),Z6012,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2527 49),Z7725,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3644⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R Z1867 u99 99),Z6364,(R Z1867 u99 99),(R Z1867 u99 99)⟩,Z2775,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1342,Z5439,Z1342,Z1342⟩,⟨(R Z2236 u99 99),Z6648,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3044⟩,⟨⟨(R u65 Z447 65),Z4531,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),Z5738,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z7216,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3328⟩,⟨⟨(R u80 Z712 80),(R (R Z4779 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1737,Z6072,Z1737,Z1737⟩,⟨Z2575,(R Z7776 u99 99),Z2575,Z2575⟩,Z3691⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R Z4874 u8 8) u72 72),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1940,Z6420,Z1940,Z1940⟩,(R Z2810 u39 39),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4248,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1383,(R Z5493 u106 106),Z1383,Z1383⟩,⟨(R u12 Z2260 12),Z6795,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u124 Z3098 124)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4600,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1528 93),(R Z5841 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7377,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3456⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4813 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1820,Z6190,Z1820,Z1820⟩,(R Z2649 u60 60),Z3762⟩,⟨⟨Z1127,(R (R Z4903 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u103 Z2023 103),Z6510,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u24 Z2847 24),(R (R Z4004 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4042 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u88 88),Z5163,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2082 u72 72),Z6564,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2942⟩,⟨⟨Z283,Z4368,Z283,Z283⟩,⟨(R u12 Z1419 12),Z5599,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2322 109),(R Z6850 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3237⟩,⟨⟨(R u12 Z567 12),Z4707,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1580 93),(R Z5993 u99 99),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z7582,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩,⟨⟨(R Z932 u84 84),(R (R Z4837 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1855,(R Z6260 u99 99),Z1855,Z1855⟩,Z2750,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4148,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1286 93),Z5279,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,Z6608,Z2159,Z2159⟩,Z3018⟩,⟨⟨(R u103 Z341 103),Z4467,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1475 29),Z5703,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2357 109),Z6951,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4763 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6020,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z7741,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3651⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R Z4857 u8 8) u72 72),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1871,Z6378,Z1871,Z1871⟩,Z2779,Z3875⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4207,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1353,Z5448,Z1353,Z1353⟩,⟨(R Z2240 u99 99),Z6660,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z466,Z4547,Z466,Z466⟩,⟨(R u93 Z1497 93),Z5757,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7267,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3337⟩,⟨⟨(R Z747 u16 16),(R (R Z4799 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1759 u106 106),Z6090,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2579 49),Z7797,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3719⟩,⟨⟨Z1042,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1042,Z1042⟩,⟨Z1951,Z6428,Z1951,Z1951⟩,Z2820,(R (R Z3983 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4314,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1400,Z5512,Z1400,Z1400⟩,⟨(R u124 Z2285 124),Z6801,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z518 12),Z4620,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1532 93),(R Z5852 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2476 80),Z7493,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4817 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,(R Z6200 u99 99),Z1824,Z1824⟩,(R u124 Z2668 124),Z3767⟩,⟨⟨(R Z1142 u88 88),Z5091,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2027 103),Z6518,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z2861 u64 64),(R (R Z4010 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4048 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1203 24),(R Z5176 u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2121 109),(R Z6574 u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2967 u60 60)⟩,⟨⟨Z293,Z4422,Z293,Z293⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5623,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2326 109),Z6857,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u12 Z574 12),Z4730,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1592 93),Z6000,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z7689,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3618⟩,⟨⟨Z979,(R (R (R Z4842 u8 8) u72 72) u106 106),Z979,Z979⟩,⟨Z1859,Z6272,Z1859,Z1859⟩,Z2763,Z3845⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4164 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1299 93),(R Z5296 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,Z6620,Z2199,Z2199⟩,(R u124 Z3031 124)⟩,⟨⟨(R u103 Z345 103),Z4506,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1485 93),Z5721,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z7029,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 Z3314 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4769 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6034,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z7748,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3666⟩,⟨⟨(R u20 Z998 20),(R (R Z4863 u8 8) u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 Z1906 109),Z6386,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2783,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4220,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1357,Z5462,Z1357,Z1357⟩,⟨Z2244,Z6742,Z2244,Z2244⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z478,Z4556,Z478,Z478⟩,⟨(R u29 Z1503 29),(R Z5798 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7345,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3382⟩,⟨⟨(R u80 Z758 80),(R (R Z4803 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1763 u106 106),(R Z6136 u99 99),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2591 49),Z7806,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3735⟩,⟨⟨(R u93 Z1077 93),(R (R Z4890 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,Z6438,Z1971,Z1971⟩,(R u103 Z2830 103),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4322,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1406,Z5523,Z1406,Z1406⟩,⟨(R u45 Z2302 45),Z6829,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3158⟩,⟨⟨Z550,(R Z4658 u106 106),Z550,Z550⟩,⟨(R u93 Z1536 93),Z5958,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7515,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4822 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,Z6210,Z1828,Z1828⟩,(R u49 Z2687 49),Z3793⟩,⟨⟨Z1146,Z5111,Z1146,Z1146⟩,⟨Z2041,(R Z6536 u99 99),Z2041,Z2041⟩,(R u128 Z2871 128),(R (R Z4016 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4028 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1158 24),Z5144,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6546,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u128 Z2880 128)⟩,⟨⟨Z244,Z4336,Z244,Z244⟩,⟨Z1411,Z5533,Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R Z6839 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z557,(R Z4672 u106 106),Z557,Z557⟩,⟨(R u29 Z1557 29),Z5976,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),Z7539,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3564⟩,⟨⟨(R u20 Z894 20),(R (R Z4828 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1833,Z6238,Z1833,Z1833⟩,(R u113 Z2719 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5218,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2146,(R Z6584 u99 99),Z2146,Z2146⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z299 u72 72),Z4446,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u124 Z1452 124),Z5674,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2332 45),Z6867,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u12 Z585 12),(R (R Z4755 u8 8) u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6006,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z7706,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3635⟩,⟨⟨(R Z985 u84 84),(R (R Z4848 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1864,Z6358,Z1864,Z1864⟩,Z2772,Z3855⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4184,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1328,(R Z5424 u106 106),Z1328,Z1328⟩,⟨Z2212,Z6636,Z2212,Z2212⟩,Z3038⟩,⟨⟨(R u65 Z440 65),(R Z4526 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),(R Z5734 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z7181,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3325⟩,⟨⟨(R Z695 u16 16),(R (R Z4775 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1733,Z6062,Z1733,Z1733⟩,⟨(R u113 Z2557 113),(R Z7770 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩,⟨⟨(R u20 Z1003 20),(R (R Z4870 u8 8) u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1934,Z6412,Z1934,Z1934⟩,Z2796,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4237,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1376,Z5477,Z1376,Z1376⟩,⟨Z2253,Z6768,Z2253,Z2253⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4588,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1509 29),Z5812,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7364 u99 99),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3451⟩,⟨⟨(R u80 Z819 80),(R (R Z4809 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1791 u39 39),Z6178,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),Z7844,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩,⟨⟨(R u24 Z1107 24),(R (R Z4897 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1976,Z6504,Z1976,Z1976⟩,Z2841,(R (R Z3999 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4034 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1195 u88 88),(R Z5158 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2061 103),Z6558,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z270 u8 8),Z4354,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u20 Z1415 20),(R Z5570 u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2319 109),Z6846,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z561 u76 76),Z4688,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1567 29),Z5988,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z7559,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨Z929,(R (R Z4833 u8 8) u72 72),Z929,Z929⟩,⟨Z1837,Z6252,Z1837,Z1837⟩,Z2742,Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),Z5259,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6602,Z2156,Z2156⟩,Z3011⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4463,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1471 29),(R Z5689 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),Z6872,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4759 u8 8) u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6014,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2528 49),(R Z7733 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3645⟩,⟨⟨(R u20 Z991 20),(R (R Z4853 u8 8) u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1868 u99 99),(R Z6366 u99 99),(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z2776,Z3868⟩⟩,⟨⟨⟨Z87,Z4200,Z87,Z87⟩,⟨Z1347,Z5442,Z1347,Z1347⟩,⟨(R Z2237 u99 99),Z6654,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z455,Z4532,Z455,Z455⟩,⟨(R u93 Z1494 93),Z5742,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),Z7224,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3331⟩,⟨⟨(R u80 Z713 80),(R (R Z4780 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1750,Z6078,Z1750,Z1750⟩,⟨(R u49 Z2576 49),(R Z7777 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3708⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R Z4875 u8 8) u72 72),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1943,Z6422,Z1943,Z1943⟩,(R u103 Z2816 103),(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4250,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1388,Z5495,Z1388,Z1388⟩,⟨Z2273,Z6798,Z2273,Z2273⟩,(R u124 Z3102 124)⟩,⟨⟨Z512,Z4608,Z512,Z512⟩,⟨(R u93 Z1529 93),(R Z5842 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2470 80),Z7386,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3458⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4814 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1821,Z6192,Z1821,Z1821⟩,(R u124 Z2659 124),Z3763⟩,⟨⟨Z1128,Z5064,Z1128,Z1128⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6512,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,(R u24 Z2853 24),(R (R Z4006 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4043 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),Z5164,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,(R Z6570 u99 99),Z2083,Z2083⟩,Z2946⟩,⟨⟨Z290,Z4380,Z290,Z290⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5608,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2323 109),(R Z6851 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u12 Z568 12),Z4716,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1581 93),(R Z5994 u99 99),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z7606,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩,⟨⟨(R Z933 u84 84),(R (R Z4838 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1856,Z6264,Z1856,Z1856⟩,Z2752,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),Z5281,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6610,Z2189,Z2189⟩,(R Z3023 u60 60)⟩,⟨⟨(R u103 Z342 103),Z4470,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1476 29),Z5707,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2358 109),Z6994,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4764 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6022,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z7742,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3656⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R (R Z4858 u8 8) u72 72),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R Z1894 u39 39),Z6380,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2780,Z3876⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4212,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1354,Z5453,Z1354,Z1354⟩,⟨(R Z2241 u99 99),Z6664,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u12 Z471 12),Z4548,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1499 93),(R Z5768 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),Z7285,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3339⟩,⟨⟨(R Z748 u16 16),(R (R Z4800 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1760 u106 106),Z6126,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2586 49),Z7798,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3722⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4887 u8 8) u72 72) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,Z6430,Z1962,Z1962⟩,(R u103 Z2823 103),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4316,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1401,(R Z5514 u106 106),Z1401,Z1401⟩,⟨(R (R Z2290 u76 76) u106 106),Z6807,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z519 12),(R Z4651 u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1533 93),Z5871,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7494,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,Z6204,Z1825,Z1825⟩,(R u124 Z2671 124),Z3769⟩,⟨⟨(R Z1143 u88 88),Z5093,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6528,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,Z2867,(R (R Z4011 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4122,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1205 24),(R Z5177 u106 106),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2122 109),(R Z6576 u99 99),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z294 u72 72),Z4426,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5624,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2328 109),Z6858,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u12 Z575 12),Z4731,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1593 93),Z6001,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z7691,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3619⟩,⟨⟨Z980,(R (R Z4843 u8 8) u72 72),Z980,Z980⟩,⟨Z1860,Z6274,Z1860,Z1860⟩,Z2764,Z3847⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4168,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1304,(R Z5297 u106 106),Z1304,Z1304⟩,⟨Z2203,Z6624,Z2203,Z2203⟩,(R u124 Z3032 124)⟩,⟨⟨(R u103 Z346 103),Z4507,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1486 93),Z5723,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z7057,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3317⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4770 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6038,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z7749,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3668⟩,⟨⟨(R u20 Z999 20),(R (R Z4864 u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6394,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2784,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4227 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1358,Z5464,Z1358,Z1358⟩,⟨(R u12 Z2246 12),Z6748,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z491,(R Z4564 u106 106),Z491,Z491⟩,⟨(R u29 Z1504 29),(R Z5800 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2424 109),Z7346,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3384⟩,⟨⟨Z776,(R (R Z4804 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1786 u39 39),Z6146,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2602 113),Z7810,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3737⟩,⟨⟨(R u93 Z1082 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,Z6444,Z1972,Z1972⟩,(R u103 Z2832 103),(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4328,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1407,(R Z5525 u106 106),Z1407,Z1407⟩,⟨(R u45 Z2303 45),(R Z6830 u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z551,(R Z4659 u106 106),Z551,Z551⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z7516,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4824 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1829,Z6212,Z1829,Z1829⟩,(R u49 Z2693 49),Z3794⟩,⟨⟨(R Z1147 u88 88),Z5118,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2042,Z6538,Z2042,Z2042⟩,Z2872,(R (R (R Z4022 u8 8) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4030 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1186,Z5146,Z1186,Z1186⟩,⟨(R u103 Z2057 103),Z6548,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u128 Z2883 128)⟩,⟨⟨Z247,(R Z4342 u106 106),Z247,Z247⟩,⟨Z1412,Z5545,Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6840,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3209⟩,⟨⟨Z558,Z4676,Z558,Z558⟩,⟨(R u29 Z1564 29),Z5978,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2502 49),Z7540,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3566⟩,⟨⟨Z908,(R (R Z4829 u8 8) u72 72),Z908,Z908⟩,⟨Z1834,Z6242,Z1834,Z1834⟩,(R u113 Z2720 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4139,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5221,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2150,(R Z6588 u99 99),Z2150,Z2150⟩,(R u124 Z2987 124)⟩,⟨⟨Z300,Z4448,Z300,Z300⟩,⟨(R (R Z1460 u76 76) u84 84),Z5676,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2333 45),Z6869,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3300 128)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4756 u8 8) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u80 Z1638 80),Z6008,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2524 49),Z7707,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩,⟨⟨(R Z986 u84 84),(R (R Z4849 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1865 u99 99),Z6360,(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z2773,Z3856⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4186,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1330,Z5434,Z1330,Z1330⟩,⟨Z2225,Z6638,Z2225,Z2225⟩,Z3041⟩,⟨⟨(R u65 Z441 65),(R Z4527 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1491 93),(R Z5736 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z7207,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3326⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1735,(R Z6068 u99 99),Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R Z7771 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3689⟩,⟨⟨(R u20 Z1004 20),(R (R Z4871 u8 8) u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1936,(R Z6416 u99 99),Z1936,Z1936⟩,Z2802,Z3886⟩⟩,⟨⟨⟨Z141,Z4240,Z141,Z141⟩,⟨Z1380,Z5479,Z1380,Z1380⟩,⟨(R u12 Z2255 12),Z6772,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4595 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1510 29),Z5816,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7370,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3452⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4811 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1818,Z6180,Z1818,Z1818⟩,⟨Z2628,Z7846,Z2628,Z2628⟩,Z3760⟩,⟨⟨(R u24 Z1108 24),(R (R Z4899 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2011 103),Z6506,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2843,(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4035 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1196 u88 88),Z5159,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2062 103),Z6560,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z281,Z4356,Z281,Z281⟩,⟨(R u12 Z1416 12),Z5586,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2320 109),(R Z6848 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z562 u76 76),Z4692,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1568 29),Z5990,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z7580,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩,⟨⟨(R Z930 u84 84),(R (R Z4834 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1838,Z6254,Z1838,Z1838⟩,Z2748,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4144,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1278,(R Z5270 u106 106),Z1278,Z1278⟩,⟨Z2157,Z6604,Z2157,Z2157⟩,Z3012⟩,⟨⟨(R Z326 u39 39),Z4464,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u29 Z1472 29),(R Z5691 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2338 45),Z6876,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3305 128)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4761 u8 8) u72 72) u106 106),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6016,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2529 49),(R Z7734 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3647⟩,⟨⟨(R u20 Z992 20),(R (R Z4854 u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1869 u99 99),(R Z6368 u99 99),(R Z1869 u99 99),(R Z1869 u99 99)⟩,Z2777,Z3873⟩⟩,⟨⟨⟨Z88,Z4203,Z88,Z88⟩,⟨Z1348,Z5445,Z1348,Z1348⟩,⟨Z2238,Z6656,Z2238,Z2238⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z459,Z4540,Z459,Z459⟩,⟨(R u93 Z1495 93),Z5748,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z7241,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3333⟩,⟨⟨Z722,(R (R Z4782 u8 8) u72 72),Z722,Z722⟩,⟨Z1751,Z6080,Z1751,Z1751⟩,⟨(R u49 Z2577 49),(R Z7785 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3710⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1945,Z6424,Z1945,Z1945⟩,Z2817,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4251,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1394,Z5504,Z1394,Z1394⟩,⟨(R u124 Z2274 124),Z6799,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z513 12),Z4616,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1530 93),(R Z5848 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7390,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3460⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4815 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1822,Z6194,Z1822,Z1822⟩,(R u124 Z2662 124),Z3764⟩,⟨⟨Z1139,Z5069,Z1139,Z1139⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6514,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,(R u24 Z2856 24),(R (R Z4007 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4044 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,(R Z5172 u106 106),Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R Z6572 u99 99),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2963⟩,⟨⟨Z291,Z4381,Z291,Z291⟩,⟨(R u20 Z1424 20),Z5619,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2324 109),(R Z6853 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3263⟩,⟨⟨(R u12 Z569 12),Z4718,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1590 93),(R Z5996 u99 99),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z7612,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩,⟨⟨Z936,(R (R Z4839 u8 8) u72 72),Z936,Z936⟩,⟨Z1857,Z6268,Z1857,Z1857⟩,Z2754,Z3842⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4156,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),Z5283,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,Z6612,Z2197,Z2197⟩,(R u124 Z3028 124)⟩,⟨⟨Z343,Z4471,Z343,Z343⟩,⟨(R u29 Z1483 29),(R Z5718 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z7009,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4766 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6024,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z7743,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3661⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z4859 u8 8) u72 72),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6382,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2781,Z3877⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4216,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1355,Z5455,Z1355,Z1355⟩,⟨Z2242,Z6666,Z2242,Z2242⟩,(R u124 Z3087 124)⟩,⟨⟨(R u12 Z472 12),Z4551,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1501 29),(R Z5770 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z7312,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3372⟩,⟨⟨(R u80 Z755 80),(R (R Z4801 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1761,Z6130,Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z7801,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3724⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4888 u8 8) u72 72) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1963,Z6432,Z1963,Z1963⟩,(R u103 Z2827 103),(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z4318,Z194,Z194⟩,⟨Z1403,Z5517,Z1403,Z1403⟩,⟨(R u45 Z2297 45),Z6811,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u12 Z522 12),(R Z4652 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1534 93),Z5875,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2479 80),Z7495,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4820 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1826,Z6206,Z1826,Z1826⟩,(R Z2677 u84 84),Z3771⟩,⟨⟨(R Z1144 u88 88),Z5106,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6533 u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,(R u128 Z2868 128),(R (R Z4012 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4124,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5213,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u109 Z2128 109),(R Z6578 u99 99),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z295 u72 72),Z4427,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1440,(R Z5632 u106 106),Z1440,Z1440⟩,⟨Z2329,Z6863,Z2329,Z2329⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u12 Z579 12),Z4732,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1594 93),Z6002,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),(R Z7698 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩,⟨⟨Z981,(R (R Z4844 u8 8) u72 72),Z981,Z981⟩,⟨Z1861,Z6278,Z1861,Z1861⟩,Z2768,Z3848⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4171,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,Z5308,Z1307,Z1307⟩,⟨Z2209,Z6630,Z2209,Z2209⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z347 u72 72),Z4508,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1487 93),Z5724,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2381 u106 106),Z7087,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3318⟩,⟨⟨Z671,(R (R Z4771 u8 8) u72 72),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6046,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z7752,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3670⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R Z4866 u8 8) u72 72),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6406,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2785,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4228 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1359,(R Z5474 u106 106),Z1359,Z1359⟩,⟨Z2247,Z6753,Z2247,Z2247⟩,(R u124 Z3092 124)⟩,⟨⟨Z502,Z4568,Z502,Z502⟩,⟨(R u29 Z1506 29),Z5803,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z7347,Z2435,Z2435⟩,Z3385⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1787 u39 39),Z6148,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),Z7821,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3741⟩,⟨⟨(R u93 Z1083 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,Z6494,Z1973,Z1973⟩,(R u103 Z2833 103),(R (R Z3995 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4332,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1408,Z5526,Z1408,Z1408⟩,⟨(R u45 Z2312 45),Z6832,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z554,(R Z4666 u106 106),Z554,Z554⟩,⟨(R u29 Z1554 29),Z5964,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2493 49),Z7517,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4825 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,Z6214,Z1830,Z1830⟩,(R u113 Z2708 113),Z3799⟩,⟨⟨Z1148,Z5123,Z1148,Z1148⟩,⟨Z2044,Z6540,Z2044,Z2044⟩,(R u128 Z2874 128),(R (R (R Z4023 u8 8) u72 72) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24911 ok24911)
