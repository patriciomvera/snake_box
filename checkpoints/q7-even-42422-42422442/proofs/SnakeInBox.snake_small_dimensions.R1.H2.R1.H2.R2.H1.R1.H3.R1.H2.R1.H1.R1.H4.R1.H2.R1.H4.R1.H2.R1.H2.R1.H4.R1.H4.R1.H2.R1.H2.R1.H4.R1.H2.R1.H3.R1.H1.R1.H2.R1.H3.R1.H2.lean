import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s29190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008895937332641822) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 7084360464600666636328) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772262603) (lf 1071941932995690510) (lf 15772262603) (lf 15772262603)) (lf 16712114419)) (node (node (lf 9731907719) (lf 1144014369366499382) (lf 9731907719) (lf 9731907719)) (node (lf 95119165653132) (lf 8265060173910305767468) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327135043605) (lf 2097275) (lf 64327135043605) (lf 64327135043605)) (lf 1040507)) (node (node (lf 9346855575561) (lf 6715398548333900709904) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 8265006135112823734324) (lf 65424767508503) (lf 65424767508503)) (node (lf 14967038111) (lf 90170020102166) (lf 14967038111) (lf 14967038111)) (lf 3375389)) (node (node (lf 118209782145171) (lf 9371720695450234617886) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114341567) (lf 116561655005256) (lf 17114341567) (lf 17114341567)) (lf 2023655) (lf 3318163))) (node (node (node (lf 1335435) (lf 1144006675268616232) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 8265060171711282511912) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 10403102742) (lf 114912724033677) (lf 114912724033677)) (lf 69827109511283)) (node (node (lf 13624254603) (lf 14227767363) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 139649520484396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1540295950055694418) (lf 8560036922513145774088) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 1153061708850118878)) (node (node (lf 14026940559) (lf 98965710602256) (lf 14026940559) (lf 14026940559)) (node (lf 1107989974220161174) (lf 136351522422836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843877) (lf 134151425392676) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 1279072875734794252) (lf 100066161770526) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 46734412161093) (lf 123159530176596) (lf 46734412161093) (lf 46734412161093)) (lf 1117020816129425608) (lf 3342701))) (node (node (node (lf 11074084997) (lf 1144008871808172067) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 7822203208151649861676) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712271) (lf 936839992360697894) (lf 1712271) (lf 1712271)) (lf 136905775308983)) (node (node (lf 95117487743109) (lf 6420178585559972954128) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369119578441187344) (lf 7527136368864564609070) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1810587) (lf 7674485122781442850828) (lf 1810587) (lf 1810587)) (lf 3219847)) (node (node (lf 3556941829) (lf 9150449830861283524624) (lf 3556941829) (lf 3556941829)) (node (lf 499763) (lf 116560447045686) (lf 499763) (lf 499763)) (node (lf 7315726437) (lf 140751447654456) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 123158188507280) (lf 116558836432926) (lf 123158188507280) (lf 123158188507280)) (node (lf 1026937276696404100) (lf 738675560167014408) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1639370194860736556) (lf 3383707))) (node (node (node (lf 9597689991) (lf 1144009973803499566) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 8264961094718503436332) (lf 15772000427) (lf 15772000427)) (node (lf 14027432081) (lf 1071964473856475204) (lf 14027432081) (lf 14027432081)) (lf 66528440393785)) (node (node (lf 9961448974183116652550) (lf 7822176171160722800656) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 8265105211006091182126) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305037) (lf 9529917454) (lf 15101305037) (lf 15101305037)) (lf 3178765)) (node (node (lf 47832447049751) (lf 6420223629252828135454) (lf 47832447049751) (lf 47832447049751)) (node (lf 499765) (lf 112163071557696) (lf 499765) (lf 499765)) (node (lf 16443547813) (lf 134154378182736) (lf 16443547813) (lf 16443547813)) (lf 3260741)) (node (node (lf 88255274414894044026257412) (lf 7527046293573482151976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1477237857751474184) (lf 85221546852364) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 140203773452463) (lf 918813493921341456)))) (node (node (node (node (lf 548871) (lf 774711505823563816) (lf 548871) (lf 548871)) (node (lf 100617059377319) (lf 7084369471799921393704) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 85222083723284) (lf 1679437) (lf 1679437)) (lf 16443662517)) (node (node (lf 92918464454789) (lf 963875879145463872) (lf 92918464454789) (lf 92918464454789)) (node (lf 129753983254668) (lf 8265096202707324796972) (lf 129753983254668) (lf 129753983254668)) (node (lf 134704470319301) (lf 7674476113383164837896) (lf 134704470319301) (lf 134704470319301)) (lf 16443613405)) (node (node (lf 44531361898505) (lf 7822203192758487072784) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855654) (lf 7896107282434980642868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 1153035863883120662) (lf 1843297) (lf 1843297)) (lf 3490077)) (node (node (lf 7896026205551422750854) (lf 95668115193886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 8265096220299510841420) (lf 12819226783) (lf 12819226783)) (lf 66527500509225) (lf 3473761))) (node (node (node (lf 872488965) (lf 819749693805658147) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 9371900844932887904296) (lf 7046766631) (lf 7046766631)) (node (lf 121509793800333) (lf 882795697320525860) (lf 121509793800333) (lf 121509793800333)) (lf 69826975260727)) (node (node (lf 1155085) (lf 1117010363385823299) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 8264952088618760306734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134423) (lf 1044909887320424456) (lf 14430134423) (lf 14430134423)) (lf 1148553160883421374)) (node (node (lf 14026940553) (lf 7379517363785671557136) (lf 14026940553) (lf 14026940553)) (node (lf 35737953558581) (lf 7527136373262611120182) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 936839987327336486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 1288081174635470862) (lf 7822284265248361283614) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 97926681115943859833552900) (lf 123159664394326) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1117020816129196200) (lf 3342703))) (node (node (node (lf 13221601413) (lf 819750793317302307) (lf 13221601413) (lf 13221601413)) (node (lf 92919873962120) (lf 6715425585324827770924) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040681615) (lf 1098969578946330662) (lf 16040681615) (lf 16040681615)) (lf 140204310323415)) (node (node (lf 774698310208405636) (lf 7526983229984559317008) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282405043) (lf 105564793733166) (lf 12282405043) (lf 12282405043)) (node (lf 1728715) (lf 90169349013516) (lf 1728715) (lf 1728715)) (lf 3318163)) (node (node (lf 12147925139) (lf 112159850332176) (lf 12147925139) (lf 12147925139)) (node (lf 11585104751533025017898) (lf 123157516910646) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7315693605) (lf 2097208) (lf 7315693605) (lf 7315693605)) (lf 3359035)) (node (node (lf 417827) (lf 9371909846634584522782) (lf 417827) (lf 417827)) (node (lf 1646727) (lf 882790748243132424) (lf 1646727) (lf 1646727)) (lf 15906676941) (lf 3539327))) (node (node (node (lf 11208351879) (lf 900818886352986164) (lf 11208351879) (lf 11208351879)) (node (lf 3020251173) (lf 7379562415175108132908) (lf 3020251173) (lf 3020251173)) (node (lf 123709085556937) (lf 13959913552) (lf 123709085556937) (lf 123709085556937)) (lf 1693419988264583224)) (node (node (lf 9731956871) (lf 9371702673355143708688) (lf 9731956871) (lf 9731956871)) (node (lf 99517816152213) (lf 123156980039726) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810637) (lf 127552879132686) (lf 1810637) (lf 1810637)) (lf 3244303)) (node (node (lf 10256777044238822162438) (lf 7527028273677414498334) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 116561118134336) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 9076897076931306881104) (lf 7986815079) (lf 7986815079)) (lf 3293515)) (node (node (lf 99517145063557) (lf 94569274638376) (lf 99517145063557) (lf 99517145063557)) (node (lf 15638077641) (lf 1044920335097200652) (lf 15638077641) (lf 15638077641)) (lf 16577896691) (lf 10939924496)))) (node (node (node (node (lf 1106053) (lf 819747502097350696) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 7527136365566029725736) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162629) (lf 1044920335634071572) (lf 59928820162629) (lf 59928820162629)) (lf 136905641205973)) (node (node (lf 11342585993) (lf 1116998268757762112) (lf 11342585993) (lf 11342585993)) (node (lf 3154436111) (lf 8265105209906579554348) (lf 3154436111) (lf 3154436111)) (node (lf 134704470204565) (lf 78074452492296) (lf 134704470204565) (lf 134704470204565)) (lf 17181802716)) (node (node (lf 5435957261) (lf 9150368766067990708240) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 8265060178308352278580) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348688) (lf 11006312484) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440927)) (node (node (lf 10067542152) (lf 7896017198347805163550) (lf 10067542152) (lf 10067542152)) (node (lf 1581121) (lf 117661435084876) (lf 1581121) (lf 1581121)) (lf 13282196222757233557544) (lf 3309923))) (node (node (node (lf 1409392645) (lf 954857689941966892) (lf 1409392645) (lf 1409392645)) (node (lf 3825541157) (lf 9371954888128416448552) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 1062939682415673380) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140204444672243)) (node (node (lf 5167521805) (lf 15033172035) (lf 5167521805) (lf 5167521805)) (node (lf 4362461225) (lf 7084369475098456277038) (lf 4362461225) (lf 4362461225)) (node (lf 778333) (lf 114358336749576) (lf 778333) (lf 778333)) (lf 141304358969569)) (node (node (lf 12013707411) (lf 100065222246416) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 105565330604086) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876131) (lf 114360350015526) (lf 1876131) (lf 1876131)) (lf 3244337)) (node (node (lf 8191210140077751713934) (lf 9150449838557864919070) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 139652339056726) (lf 117111478853765) (lf 117111478853765)) (lf 16040960235) (lf 3211639))) (node (node (node (lf 7231862348606289805445) (lf 900815587818102830) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127554691580040) (lf 7896017206044386557996) (lf 127554691580040) (lf 127554691580040)) (node (lf 1712209) (lf 114359611818040) (lf 1712209) (lf 1712209)) (lf 9372063017957968363734)) (node (node (lf 918828891648401540) (lf 9371657637358869921808) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308953267) (lf 109962840309806) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 107761535320076) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 14295670933) (lf 9371900831738748370960) (lf 14295670933) (lf 14295670933)) (node (lf 1466539) (lf 7822320312737077985344) (lf 1466539) (lf 1466539)) (node (lf 15906709733) (lf 127556503011396) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 1466531) (lf 136350046027806) (lf 1466531) (lf 1466531)) (node (lf 1892487) (lf 1044909888595886088) (lf 1892487) (lf 1892487)) (lf 1067481769849749676) (lf 774708755769425936))) (node (node (node (lf 1368199) (lf 864791188308672547) (lf 1368199) (lf 1368199)) (node (lf 7315234853) (lf 8265006130714777223212) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 140751448268880) (lf 14430150867) (lf 14430150867)) (lf 141303956300009)) (node (node (lf 10671480971) (lf 7379472327789397770256) (lf 10671480971) (lf 10671480971)) (node (lf 134152566751396) (lf 9372062977818008420398) (lf 134152566751396) (lf 134152566751396)) (node (lf 8523604055) (lf 1153056754067488782) (lf 8523604055) (lf 8523604055)) (lf 3178773)) (node (node (lf 14429642899) (lf 9150341752166807830558) (lf 14429642899) (lf 14429642899)) (node (lf 4228309023) (lf 117660629778496) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 135255768875116) (lf 7986798631) (lf 7986798631)) (lf 3424597)) (node (node (lf 125906229502117) (lf 7084333443002902364200) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 698140415144149006) (lf 114912455598217) (lf 114912455598217)) (lf 16577880243) (lf 1116971880478695440)))) (node (node (node (node (lf 1138823) (lf 1008898686447255592) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 9150449844055423057960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344237589254090412032012) (lf 738675561106538518) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443547829)) (node (node (lf 1138699) (lf 1008918477656555596) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 123156845821996) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098995421161226388) (lf 8560027915313891016712) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884496544902529086)) (node (node (lf 9731956877) (lf 7379508356586416799760) (lf 9731956877) (lf 9731956877)) (node (lf 135802505322663) (lf 117659824472116) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305041) (lf 8560172045895129923620) (lf 15101305041) (lf 15101305041)) (lf 3195173)) (node (node (lf 156134677839884) (lf 7527091324072197799966) (lf 156134677839884) (lf 156134677839884)) (node (lf 565315) (lf 136353133035596) (lf 565315) (lf 565315)) (lf 136904835899593) (lf 3342697))) (node (node (node (lf 4630683653) (lf 11544059948) (lf 4630683653) (lf 4630683653)) (node (lf 3825541129) (lf 6715398563727063498796) (lf 3825541129) (lf 3825541129)) (node (lf 1712331) (lf 1107975678689460260) (lf 1712331) (lf 1712331)) (lf 140204444672215)) (node (node (lf 81000834017446539126980612) (lf 17046683715) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020234769) (lf 100067235512366) (lf 3020234769) (lf 3020234769)) (node (lf 12765696389844770111562) (lf 17180983304) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 17248821441)) (node (node (lf 7748434236364146507923) (lf 7527136352371890192400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 9150485880549023481910) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990891) (lf 1153049059096592422) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 1581201) (lf 7896125284738862252062) (lf 1581201) (lf 1581201)) (node (lf 125908377182341) (lf 698134917183275016) (lf 125908377182341) (lf 125908377182341)) (lf 1071986469458493610) (lf 3187075))) (node (node (node (lf 2617319431) (lf 11677319203) (lf 2617319431) (lf 2617319431)) (node (lf 3020251147) (lf 9371756731943835041836) (lf 3020251147) (lf 3020251147)) (node (lf 53331750363153) (lf 17181139000) (lf 53331750363153) (lf 53331750363153)) (lf 9372063017957162926262)) (node (node (lf 25840603766799) (lf 6715371526736136437776) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579221) (lf 9150503890549486485550) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241820749) (lf 17181016076) (lf 6241820749) (lf 6241820749)) (lf 3227913)) (node (node (lf 30238650327059) (lf 136349106503696) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 9371846814931498893376) (lf 4362575925) (lf 4362575925)) (node (lf 16443613413) (lf 17181474884) (lf 16443613413) (lf 16443613413)) (lf 3522881)) (node (node (lf 55528894341157) (lf 6641602578033813061672) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 698139315498287116) (lf 44535120437257) (lf 44535120437257)) (lf 17114718443) (lf 819734300642795536))) (node (node (node (lf 79791760605864921497911300) (lf 963870381587324982) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 7527172396562072010796) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 16375832692) (lf 14430134419) (lf 14430134419)) (lf 140754200477940)) (node (node (lf 11745222791) (lf 94567664025616) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 1153035863748902932) (lf 1843423) (lf 1843423)) (lf 3162391)) (node (node (lf 12282159239) (lf 7527046288075924013086) (lf 12282159239) (lf 12282159239)) (node (lf 8523341855) (lf 9150593972437638709312) (lf 8523341855) (lf 8523341855)) (lf 15638257831) (lf 3490135)) (node (node (lf 8412490009117514285188) (lf 8264925063722461151272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7181279307) (lf 882790748645785614) (lf 7181279307) (lf 7181279307)) (lf 66528305913909) (lf 774708756708950046))))) (node (node (node (node (node (lf 548869) (lf 10940039198) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 7379508369780556333096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 140747891392526) (lf 13758980235) (lf 13758980235)) (lf 136905641320661)) (node (node (lf 11342520455) (lf 918839882200645667) (lf 11342520455) (lf 11342520455)) (node (lf 129753983303844) (lf 112161729380396) (lf 129753983303844) (lf 129753983303844)) (node (lf 12544308438262509879364) (lf 1071984265065775208) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17248985325)) (node (node (lf 1140973581) (lf 7084333429808762830864) (lf 1140973581) (lf 1140973581)) (node (lf 65424633258007) (lf 105565196386356) (lf 65424633258007) (lf 65424633258007)) (node (lf 2089183) (lf 8560027923010472411158) (lf 2089183) (lf 2089183)) (lf 3391773)) (node (node (lf 100615985488007) (lf 7084333437505344225310) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292335) (lf 117661166649416) (lf 12819292335) (lf 12819292335)) (lf 16577781927) (lf 3375457))) (node (node (node (lf 1335443) (lf 1144006672785104936) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 112161460944936) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960662733) (lf 1071941933532561430) (lf 130306960662733) (lf 130306960662733)) (lf 69827109511255)) (node (node (lf 11476787339) (lf 1117009263874179139) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 9372062976718496792620) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1540282755446358038) (lf 1153012773199069192) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 1153061708850118846)) (node (node (lf 9731940489) (lf 9150395787665754980368) (lf 9731940489) (lf 9731940489)) (node (lf 1107986125593821334) (lf 139650057355316) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 827459) (lf 135250937036836) (lf 827459) (lf 827459)) (lf 3211559)) (node (node (lf 1302559) (lf 9150404802561591132190) (lf 1302559) (lf 1302559)) (node (lf 42336097181701) (lf 136353669906516) (lf 42336097181701) (lf 42336097181701)) (lf 1117020816129425576) (lf 3162479))) (node (node (node (lf 13221568645) (lf 1144008874291871788) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 7895990184446622285868) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040730767) (lf 11141341222) (lf 16040730767) (lf 16040730767)) (lf 140204310421719)) (node (node (lf 112709673787525) (lf 6641539514444890226704) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 7822284274044454305838) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 1152999579327774732) (lf 1827027) (lf 1827027)) (lf 3227907)) (node (node (lf 5704425477) (lf 9371810759746200797200) (lf 5704425477) (lf 5704425477)) (node (lf 1007677) (lf 9371900852629469298742) (lf 1007677) (lf 1007677)) (node (lf 7047258181) (lf 15570108472) (lf 7047258181) (lf 7047258181)) (lf 3178809)) (node (node (lf 303139) (lf 9371900839435329765406) (lf 303139) (lf 303139)) (node (lf 1026937276964839556) (lf 747682759421771784) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15906726093) (lf 3408255))) (node (node (node (lf 11208302727) (lf 1144009971319988270) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 100067101294636) (lf 11745452171) (lf 11745452171)) (node (lf 15101206729) (lf 1098986071620747332) (lf 15101206729) (lf 15101206729)) (lf 66528440295481)) (node (node (lf 96216999387275) (lf 8264898028930557345808) (lf 96216999387275) (lf 96216999387275)) (node (lf 93089501971846011145191444) (lf 117659421818926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1843421) (lf 114358739402766) (lf 1843421) (lf 1843421)) (lf 3195149)) (node (node (lf 10256632915856606773254) (lf 6715371534432717832222) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499757) (lf 9150503900445091135552) (lf 499757) (lf 499757)) (node (lf 15369543845) (lf 135253889826896) (lf 15369543845) (lf 15369543845)) (lf 3293509)) (node (node (lf 99517413531813) (lf 7822194198753371848744) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 882790748511567884) (lf 14027399365) (lf 14027399365)) (lf 16040911023) (lf 954852740864573456)))) (node (node (node (node (lf 155659) (lf 783718705078321192) (lf 155659) (lf 155659)) (node (lf 96218610196615) (lf 7822239234749645635624) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162635) (lf 882790749048438804) (lf 59928820162635) (lf 59928820162635)) (lf 16712114405)) (node (node (lf 110510650499205) (lf 12885426211) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 6124958618387998687240) (lf 117112149942421) (lf 117112149942421)) (lf 140753864851676)) (node (node (lf 5435957263) (lf 7895990169053459496976) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 8265042163909842763828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401457348688) (lf 747687701855387684) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522845)) (node (node (lf 1237141) (lf 9371729702649489375262) (lf 1237141) (lf 1237141)) (node (lf 17114325167) (lf 116561923440716) (lf 17114325167) (lf 17114325167)) (lf 13282128667113555558440) (lf 3490145))) (node (node (node (lf 1409359877) (lf 819749701120606252) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 117659019165736) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886822541) (lf 11007123492) (lf 130305886822541) (lf 130305886822541)) (lf 69826975162455)) (node (node (lf 3020005387) (lf 1144031961552699459) (lf 3020005387) (lf 3020005387)) (node (lf 3154485289) (lf 98967723868206) (lf 3154485289) (lf 3154485289)) (node (lf 16577716439) (lf 1071931485487300616) (lf 16577716439) (lf 16577716439)) (lf 17249067257)) (node (node (lf 936828446616682632) (lf 7527091316375616405520) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279136309) (lf 7822284278442500816950) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892581) (lf 1044926379994841126) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 10671546511) (lf 7896071241543333707806) (lf 10671546511) (lf 10671546511)) (node (lf 117111747322053) (lf 9150593984532266614870) (lf 117111747322053) (lf 117111747322053)) (lf 1117020815994978472) (lf 3482023))) (node (node (node (lf 11074183301) (lf 819750800632234030) (lf 11074183301) (lf 11074183301)) (node (lf 127554691580068) (lf 7084360466799689891884) (lf 127554691580068) (lf 127554691580068)) (node (lf 1826959) (lf 1107976778201088038) (lf 1826959) (lf 1826959)) (lf 140204310323383)) (node (node (lf 918813498284261508) (lf 7822131135164449013776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 9150449847353957941294) (lf 12148170899) (lf 12148170899)) (node (lf 1728667) (lf 9076536751577721241612) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 14295408787) (lf 9371864802941729341456) (lf 14295408787) (lf 14295408787)) (node (lf 1564851) (lf 9150593966940080570422) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 140753058463800) (lf 7852564549) (lf 7852564549)) (lf 3391803)) (node (node (lf 1351843) (lf 123155906297886) (lf 1351843) (lf 1351843)) (node (lf 14430052487) (lf 936833943771676680) (lf 14430052487) (lf 14430052487)) (lf 15906676909) (lf 734173610343907344))) (node (node (node (lf 1171591) (lf 954862082686738484) (lf 1171591) (lf 1171591)) (node (lf 3020251149) (lf 7527136367765052981292) (lf 3020251149) (lf 3020251149)) (node (lf 1008921229187940496) (lf 1044949473161969744) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1693419988130267192)) (node (node (lf 96217938927759) (lf 6420241635954756255760) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322573477) (lf 9150593962542034059310) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510338135) (lf 135249460641806) (lf 6510338135) (lf 6510338135)) (lf 3293455)) (node (node (lf 10256777044239291965446) (lf 7822176178857304195102) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592287) (lf 9150539929242110165056) (lf 4362592287) (lf 4362592287)) (node (lf 7047274535) (lf 134155988795496) (lf 7047274535) (lf 7047274535)) (lf 3457357)) (node (node (lf 125906229469349) (lf 9150359772062875484200) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399305) (lf 1062934733606715404) (lf 14027399305) (lf 14027399305)) (lf 16443662547) (lf 9664225296)))) (node (node (node (node (lf 1138821) (lf 819747495654899752) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 7822284270745919422504) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 1071941933398343700) (lf 44535388872717) (lf 44535388872717)) (lf 136905641205941)) (node (node (lf 13490069641) (lf 1144019866924613667) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 117659287601196) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364932) (lf 1152999579059339272) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16376496348)) (node (node (lf 5435957257) (lf 9371729694952907980816) (lf 5435957257) (lf 5435957257)) (node (lf 135801968418983) (lf 112162266251316) (lf 135801968418983) (lf 135801968418983)) (node (lf 193520556818512) (lf 1044925280483213348) (lf 193520556818512) (lf 193520556818512)) (lf 3473695)) (node (node (lf 1302683) (lf 98966650126366) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 9371909871923351961676) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 136904835915977) (lf 3178857))) (node (node (node (lf 2483134469) (lf 1008900880973791267) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 136350717116456) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898132620) (lf 1071946881670430756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905775538391)) (node (node (lf 3020005381) (lf 16643981379) (lf 3020005381) (lf 3020005381)) (node (lf 3154452497) (lf 7379517380278345973806) (lf 3154452497) (lf 3154452497)) (node (lf 761939) (lf 8560226073697495678984) (lf 761939) (lf 761939)) (lf 141304358969537)) (node (node (lf 14161191059) (lf 9150404794865009737744) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 9150449851752004452406) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925351) (lf 1153035864956862502) (lf 1925351) (lf 1925351)) (lf 3309873)) (node (node (lf 1302673) (lf 9371810767442782191646) (lf 1302673) (lf 1302673)) (node (lf 125908377247941) (lf 136354475212896) (lf 125908377247941) (lf 125908377247941)) (lf 15906726091) (lf 3252619))) (node (node (node (lf 1105927) (lf 918829992434565166) (lf 1105927) (lf 1105927)) (node (lf 127554691563656) (lf 8264952087519248678956) (lf 127554691563656) (lf 127554691563656)) (node (lf 53331750395977) (lf 1269816) (lf 53331750395977) (lf 53331750395977)) (lf 9372063017957968363702)) (node (node (lf 1171471) (lf 6346436645261274316816) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 9371846805035894243374) (lf 16308920467) (lf 16308920467)) (node (lf 6510321749) (lf 114358605185036) (lf 6510321749) (lf 6510321749)) (lf 3383707)) (node (node (lf 117110136283269) (lf 117657408552976) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466523) (lf 7896107289032050409536) (lf 1466523) (lf 1466523)) (node (lf 16443580645) (lf 129755526299716) (lf 16443580645) (lf 16443580645)) (lf 3375425)) (node (node (lf 1351717) (lf 139648580960286) (lf 1351717) (lf 1351717)) (node (lf 126458200129670) (lf 1071941932593037320) (lf 126458200129670) (lf 126458200129670)) (lf 1957999) (lf 783715955024183312))) (node (node (node (lf 1122313) (lf 864791188510081078) (lf 1122313) (lf 1122313)) (node (lf 7315365933) (lf 105564659515436) (lf 7315365933) (lf 7315365933)) (node (lf 16309199059) (lf 15570526312) (lf 16309199059) (lf 16309199059)) (lf 141303956283625)) (node (node (lf 11745222795) (lf 7527046280379342618640) (lf 11745222795) (lf 11745222795)) (node (lf 134152566751380) (lf 7084369478396991160372) (lf 134152566751380) (lf 134152566751380)) (node (lf 6376054815) (lf 8560027921910960783380) (lf 6376054815) (lf 6376054815)) (lf 3195157)) (node (node (lf 10671546503) (lf 9371702681051725103134) (lf 10671546503) (lf 10671546503)) (node (lf 8523341879) (lf 9150548936441364922432) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 135256305746036) (lf 16040927463) (lf 16040927463)) (lf 3539285)) (node (node (lf 125905692565637) (lf 7379481348182792060968) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 738675560569667598) (lf 128106595131529) (lf 128106595131529)) (lf 16309182643) (lf 1144003925214478352)))) (node (node (node (node (lf 1204359) (lf 11275624488) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 9371810772940340330536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827885064449117683724) (lf 747682760361295894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443416757)) (node (node (lf 1006739467) (lf 13690830915) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 9150593961442522431532) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002017000365523092) (lf 747672308692598792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902398014)) (node (node (lf 114908697059469) (lf 7527082309176361648144) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968320663) (lf 9371909858729212428340) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821469) (lf 114360215797796) (lf 17248821469) (lf 17248821469)) (lf 3227941)) (node (node (lf 156136825323532) (lf 7822239229252087496734) (lf 156136825323532) (lf 156136825323532)) (node (lf 614467) (lf 139651667968076) (lf 614467) (lf 614467)) (lf 136904835899561) (lf 3195245))) (node (node (node (lf 4630814725) (lf 11543273516) (lf 4630814725) (lf 4630814725)) (node (lf 7046897705) (lf 7084333445201925619756) (lf 7046897705) (lf 7046897705)) (node (lf 16040730827) (lf 140748495478820) (lf 16040730827) (lf 16040730827)) (lf 140204444672183)) (node (node (lf 95117487743115) (lf 1144050653250650179) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362444817) (lf 9150404811357684154414) (lf 4362444817) (lf 4362444817)) (node (lf 1827037) (lf 1153049057083326472) (lf 1827037) (lf 1827037)) (lf 1157564758855778496)) (node (node (lf 1220629) (lf 7822284257551779889168) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750364200) (lf 8265060179407863906358) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1925283) (lf 1153052357631524902) (lf 1925283) (lf 1925283)) (lf 3424565)) (node (node (lf 1843345) (lf 8265060166213724373022) (lf 1843345) (lf 1843345)) (node (lf 1026937276964864197) (lf 698136016694919176) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1941613) (lf 3219847))) (node (node (node (lf 1543626759) (lf 11678277678) (lf 1543626759) (lf 1543626759)) (node (lf 7181017131) (lf 7084369473998944649260) (lf 7181017131) (lf 7181017131)) (node (lf 1513254010118275088) (lf 936856485035114564) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 9372058511608756486326)) (node (node (lf 25840603750411) (lf 7084306408210998558736) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638464533) (lf 9371864819434403758126) (lf 31339638464533) (lf 31339638464533)) (node (lf 761941) (lf 90169483231246) (lf 761941) (lf 761941)) (lf 3260681)) (node (node (lf 47830836371475) (lf 139647641436176) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575917) (lf 7822338327135587500096) (lf 4362575917) (lf 4362575917)) (node (lf 15906676933) (lf 127557308317776) (lf 15906676933) (lf 15906676933)) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 6715389554328785485864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 698140415009931276) (lf 57729259970569) (lf 57729259970569)) (lf 140203773485231) (lf 819744752043212816))) (node (node (node (lf 9740205152082650513412) (lf 12214255651) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739125925) (lf 109962706092076) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309182611) (lf 16375570548) (lf 16309182611) (lf 16309182611)) (lf 136905708437736)) (node (node (lf 11745353871) (lf 9150359758868735950864) (lf 11745353871) (lf 11745353871)) (node (lf 31339772796951) (lf 7379562419573154644020) (lf 31339772796951) (lf 31339772796951)) (node (lf 17114603743) (lf 6125057705276382412822) (lf 17114603743) (lf 17114603743)) (lf 3211543)) (node (node (lf 14429642887) (lf 7822194193255813709854) (lf 14429642887) (lf 14429642887)) (node (lf 12953575607) (lf 136352327729216) (lf 12953575607) (lf 12953575607)) (lf 16577847527) (lf 3539287)) (node (node (lf 8412526037914533249156) (lf 95668786282536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5167996939) (lf 936833944174329870) (lf 5167996939) (lf 5167996939)) (lf 13724918087124272316500) (lf 783715955963707422))))) (node (node (node (node (node (lf 90119) (lf 10603749406) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 8264952085320225423400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1925323) (lf 738675560972320788) (lf 1925323) (lf 1925323)) (lf 136905641320629)) (node (node (lf 13490004103) (lf 954868679756505152) (lf 13490004103) (lf 13490004103)) (node (lf 129753983303820) (lf 9150503889449974857772) (lf 129753983303820) (lf 129753983303820)) (node (lf 12544200348022960848916) (lf 1108016360619688046) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 17248985309)) (node (node (lf 44531361898509) (lf 7379481334988652527632) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633159703) (lf 9150449850652492824628) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826975) (lf 9076536757075279380502) (lf 1826975) (lf 1826975)) (lf 3440925)) (node (node (lf 118209782210711) (lf 7822203200455068467230) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 136352864600136) (lf 12819292319) (lf 12819292319)) (lf 1892519) (lf 3408225))) (node (node (node (lf 729663413244969092) (lf 783720904101576748) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3825541159) (lf 116559507521576) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 747687708499165220) (lf 121510062301325) (lf 121510062301325)) (lf 69827109511223)) (node (node (lf 13624270987) (lf 1144030862041055299) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 7084360467899201519662) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 936823494652919816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153061708849987774)) (node (node (lf 114908697043081) (lf 9371756716550672252944) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989974220062870) (lf 9372062981116543303732) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 843843) (lf 17181212708) (lf 843843) (lf 843843)) (lf 3227943)) (node (node (lf 1288063580368977934) (lf 9371765731446508404766) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 97926681079912863791333380) (lf 139652204838996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1049465172316979368) (lf 3285391))) (node (node (node (lf 10000375941) (lf 1144008871808360492) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 95669054717996) (lf 128104447402121) (lf 128104447402121)) (node (lf 1958091) (lf 1044926383417786406) (lf 1958091) (lf 1958091)) (lf 140204310421687)) (node (node (lf 112711552868493) (lf 6715326490739862650896) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 7896071250339426730030) (lf 3691421747) (lf 3691421747)) (node (lf 1827019) (lf 6051198665889813790732) (lf 1827019) (lf 1827019)) (lf 3260675)) (node (node (lf 5704687637) (lf 7527172381168909221904) (lf 5704687637) (lf 5704687637)) (node (lf 516147) (lf 8265105215404137693238) (lf 516147) (lf 516147)) (node (lf 7047258149) (lf 16375513144) (lf 7047258149) (lf 7047258149)) (lf 3211577)) (node (node (lf 319523) (lf 8265105202209998159902) (lf 319523) (lf 319523)) (node (lf 1761481) (lf 85221278416904) (lf 1761481) (lf 1761481)) (lf 15906726061) (lf 3441023))) (node (node (node (lf 1122439) (lf 819754092724666420) (lf 1122439) (lf 1122439)) (node (lf 15772016811) (lf 9150404810258172526636) (lf 15772016811) (lf 15772016811)) (node (lf 14027399313) (lf 1107993270875504708) (lf 14027399313) (lf 14027399313)) (lf 66528306077753)) (node (node (lf 9731956875) (lf 92368640737296) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 9150548926545760272430) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804045) (lf 8560226076996030562318) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 10256777031044682629126) (lf 7084306415907579953182) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 9371864829330008408128) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 17181573200) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 95119098552453) (lf 7895981175048344272936) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638012101) (lf 936833944040112140) (lf 15638012101) (lf 15638012101)) (lf 17114718383) (lf 963849490866397200)))) (node (node (node (node (lf 548883) (lf 810740302842593320) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 8264961092519480180776) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921869) (lf 936833944576983060) (lf 44535388921869) (lf 44535388921869)) (lf 16712114389)) (node (node (lf 11342520453) (lf 12886237248) (lf 11342520453) (lf 11342520453)) (node (lf 3154468879) (lf 9150539918246993887276) (lf 3154468879) (lf 3154468879)) (node (lf 134705007206597) (lf 639585917635510280) (lf 134705007206597) (lf 134705007206597)) (lf 17181868268)) (node (node (lf 1140957193) (lf 8264925050528321617936) (lf 1140957193) (lf 1140957193)) (node (lf 93696104703966975552176150) (lf 109963242962996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1585320401457348688) (lf 91270471270436) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359007)) (node (node (lf 1237129) (lf 6715425577628246376478) (lf 1237129) (lf 1237129)) (node (lf 17114325151) (lf 9371900864724097204300) (lf 17114325151) (lf 17114325151)) (lf 108807751456828358694338600) (lf 3514795))) (node (node (node (lf 2483101701) (lf 864785690750451747) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 123156577386536) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 11006861348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826975031351)) (node (node (lf 5167489035) (lf 15033172003) (lf 5167489035) (lf 5167489035)) (node (lf 4362461229) (lf 9150395804158429397038) (lf 4362461229) (lf 4362461229)) (node (lf 16577650839) (lf 140746615619592) (lf 16577650839) (lf 16577650839)) (lf 17249067233)) (node (node (lf 1543675923) (lf 7822239221555506102288) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 7896071254737473241142) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925349) (lf 140748628885542) (lf 1925349) (lf 1925349)) (lf 3178801)) (node (node (lf 14966579351) (lf 8265006123018195828766) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 9371954913417183887446) (lf 125907840344261) (lf 125907840344261)) (lf 7449976939) (lf 3195253))) (node (node (node (lf 13221666949) (lf 900815587817930787) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 7527082324569524437036) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1958031) (lf 140748629696550) (lf 1958031) (lf 1958031)) (lf 140204310192311)) (node (node (lf 918828891648401546) (lf 86871082516496) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308936883) (lf 9371810776238875213870) (lf 16308936883) (lf 16308936883)) (node (lf 1663131) (lf 1062926485121597452) (lf 1663131) (lf 1663131)) (lf 3449251)) (node (node (lf 12147925125) (lf 116557896908816) (lf 12147925125) (lf 12147925125)) (node (lf 1564843) (lf 136351656640566) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 114362363281476) (lf 7852564517) (lf 7852564517)) (lf 3506491)) (node (node (lf 1368227) (lf 9150593953745941037086) (lf 1368227) (lf 1368227)) (node (lf 1892567) (lf 10402988040) (lf 1892567) (lf 1892567)) (lf 130307497500845) (lf 756694357259911184))) (node (node (node (lf 11208417415) (lf 963869282075697204) (lf 11208417415) (lf 11208417415)) (node (lf 7315234859) (lf 7822284272944942678060) (lf 7315234859) (lf 7315234859)) (node (lf 1728595) (lf 1071971070926241872) (lf 1728595) (lf 1728595)) (lf 141303956300021)) (node (node (lf 11745239183) (lf 6715389541134645952528) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573461) (lf 136351119769646) (lf 134702322573461) (lf 134702322573461)) (node (lf 8523620447) (lf 17181032462) (lf 8523620447) (lf 8523620447)) (lf 3326223)) (node (node (lf 10671546515) (lf 8264898036627138740254) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 9371900858127027437632) (lf 8523358271) (lf 8523358271)) (node (lf 7986864231) (lf 135255500439656) (lf 7986864231) (lf 7986864231)) (lf 3244369)) (node (node (lf 125905424130181) (lf 9371720700947792756776) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638012041) (lf 1071941932861472780) (lf 15638012041) (lf 15638012041)) (lf 16443662515) (lf 1116971880478433296)))) (node (node (node (node (lf 1204357) (lf 864783498371137576) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 8265006128515753967656) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 1098963531162615828) (lf 59928820162573) (lf 59928820162573)) (lf 136905641074869)) (node (node (lf 13490266249) (lf 1144019866924638272) (lf 13490266249) (lf 13490266249)) (node (lf 7449468943) (lf 9150548925446248644652) (lf 7449468943) (lf 7449468943)) (node (lf 990909030104334484) (lf 738665109437841416) (lf 990909030104334484) (lf 990909030104334484)) (lf 2089087)) (node (node (lf 10035389073414974177288) (lf 6715425569931664982032) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135801968418967) (lf 8265096207105371308084) (lf 135801968418967) (lf 135801968418967)) (node (lf 193520556802128) (lf 1107975676205924388) (lf 193520556802128) (lf 193520556802128)) (lf 3490079)) (node (node (lf 1269907) (lf 9371756724247253647390) (lf 1269907) (lf 1269907)) (node (lf 17248559295) (lf 123158993305676) (lf 17248559295) (lf 17248559295)) (lf 136904835915945) (lf 3211625))) (node (node (node (lf 4630618117) (lf 1008900885470511148) (lf 4630618117) (lf 4630618117)) (node (lf 7046766629) (lf 139649252048936) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 1098968479434702884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905775538359)) (node (node (lf 5167489029) (lf 17046683683) (lf 5167489029) (lf 5167489029)) (node (lf 4362461201) (lf 7527091332868290822190) (lf 4362461201) (lf 4362461201)) (node (lf 761931) (lf 1153035862943596552) (lf 761931) (lf 761931)) (lf 17249018081)) (node (node (lf 12013723795) (lf 9371765723749927010320) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 9371810780636921724982) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990887) (lf 127554489745446) (lf 1990887) (lf 1990887)) (lf 3195187)) (node (node (lf 1581215) (lf 109961766567966) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 139653010145376) (lf 117111747289221) (lf 117111747289221)) (lf 15906726059) (lf 3424633))) (node (node (node (lf 1006706695) (lf 954858789453594670) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 44535388905489) (lf 127553751547960) (lf 44535388905489) (lf 44535388905489)) (lf 9372063017957968232630)) (node (node (lf 17043571204107) (lf 6420223621556246741008) (lf 17043571204107) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 7822338317239982850094) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510321741) (lf 1153035863212032012) (lf 6510321741) (lf 6510321741)) (lf 3178761)) (node (node (lf 954862087049461892) (lf 123154966773776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1400987) (lf 109964048269376) (lf 1400987) (lf 1400987)) (node (lf 15638241477) (lf 134153572876356) (lf 15638241477) (lf 15638241477)) (lf 3408193)) (node (node (lf 29140078370853) (lf 9372062969021915398174) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 1098953084124430344) (lf 1646665) (lf 1646665)) (lf 1648378493627318318) (lf 810737552788455440))) (node (node (node (lf 40134926016521) (lf 900819985864613942) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234829) (lf 9150449846254446313516) (lf 7315234829) (lf 7315234829)) (node (lf 14295916691) (lf 15838961772) (lf 14295916691) (lf 14295916691)) (lf 1153058410315284712)) (node (node (lf 96217938911367) (lf 7822194185559232315408) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098977826827436180) (lf 7379517383576880857140) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523603999) (lf 1153029266679037972) (lf 8523603999) (lf 8523603999)) (lf 3277077)) (node (node (lf 12282224791) (lf 6641602572536254922782) (lf 12282224791) (lf 12282224791)) (node (lf 4228243487) (lf 9371909865326282195008) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 17181884534) (lf 16577798375) (lf 16577798375)) (lf 3359063)) (node (node (lf 6641602578041397330052) (lf 7527055300772736909352) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035209) (lf 747682759824424974) (lf 128107132035209) (lf 128107132035209)) (lf 1108019665060905138) (lf 1143993478645571600)))) (node (node (node (node (lf 1335431) (lf 1116985077504344104) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 7896107275837910876200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114897932) (lf 882790749182656534) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9150688575524852891828)) (node (node (lf 9597722763) (lf 963886874261880899) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 9371954890327439704108) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653250196) (lf 7674593206973476683784) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 14093884496544365527102)) (node (node (lf 9731956873) (lf 7822230214356251344912) (lf 9731956873) (lf 9731956873)) (node (lf 855784546461073558) (lf 123157382692916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17248821457) (lf 127554355527716) (lf 17248821457) (lf 17248821457)) (lf 3309861)) (node (node (lf 156136825651220) (lf 7896026205547059920926) (lf 156136825651220) (lf 156136825651220)) (node (lf 680003) (lf 9372062994310682837068) (lf 680003) (lf 680003)) (lf 128108474212521) (lf 3244397))) (node (node (node (lf 9463472261) (lf 1116987273641295907) (lf 9463472261) (lf 9463472261)) (node (lf 7046766601) (lf 7379481350381815316524) (lf 7046766601) (lf 7046766601)) (node (lf 14027415695) (lf 91269867438118) (lf 14027415695) (lf 14027415695)) (lf 136905775440087)) (node (node (lf 112709673787531) (lf 6198817656675055681552) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362412049) (lf 9371765740242601426990) (lf 4362412049) (lf 4362412049)) (node (lf 1810643) (lf 1153056753664835592) (lf 1810643) (lf 1810643)) (lf 3162371)) (node (node (lf 3556941843) (lf 8265006115321614434320) (lf 3556941843) (lf 3556941843)) (node (lf 11511308769138242388008) (lf 112162400469046) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1990819) (lf 13153894456) (lf 1990819) (lf 1990819)) (lf 3506485)) (node (node (lf 1843393) (lf 112160789856286) (lf 1843393) (lf 1843393)) (node (lf 954875284611965060) (lf 698139315229851656) (lf 954875284611965060) (lf 954875284611965060)) (lf 1639370194860933164) (lf 3416479))) (node (node (node (lf 2617368583) (lf 11677491246) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 7822239236948668891180) (lf 11745468587) (lf 11745468587)) (node (lf 14027432137) (lf 13154607172) (lf 14027432137) (lf 14027432137)) (lf 2039929)) (node (node (lf 25840603750407) (lf 7379454313390888255504) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864357) (lf 116559910174766) (lf 64325255864357) (lf 64325255864357)) (node (lf 761933) (lf 1153012773601722382) (lf 761933) (lf 761933)) (lf 3293449)) (node (node (lf 30238650327047) (lf 9372062961325334003728) (lf 30238650327047) (lf 30238650327047)) (node (lf 532541) (lf 7896125303430559924288) (lf 532541) (lf 532541)) (node (lf 15906676901) (lf 129756331606096) (lf 15906676901) (lf 15906676901)) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 7084324435803647606824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 738675560435449868) (lf 57729796874249) (lf 57729796874249)) (lf 16040943791) (lf 819734301515366416))) (node (node (node (lf 9740205152083120300038) (lf 12215148598) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130303739125901) (lf 7822338316140471222316) (lf 130303739125901) (lf 130303739125901)) (node (lf 1089988771796639890) (lf 16510050422) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 140754200477928)) (node (node (lf 6420178585566483398790) (lf 9371720687753653223440) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 7527136372163099492404) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827031) (lf 738672806019235862) (lf 1827031) (lf 1827031)) (lf 3277079)) (node (node (lf 14429905047) (lf 8264916051025648255006) (lf 14429905047) (lf 14429905047)) (node (lf 12953575599) (lf 139650862661696) (lf 12953575599) (lf 12953575599)) (lf 1958119) (lf 3359067)) (node (node (lf 8412526040113556504708) (lf 9371729708147047514152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175328511995280900106) (lf 10403037198) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 13724918087124272316468) (lf 810737553727979550))))) (node (node (node (node (node (lf 155655) (lf 1144003926154002462) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 98967321215016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663115) (lf 747682760227078164) (lf 1663115) (lf 1663115)) (lf 16443662549)) (node (node (lf 9731907717) (lf 963875879145439267) (lf 9731907717) (lf 9731907717)) (node (lf 1062944631225090188) (lf 9371864818334892130348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262509879316) (lf 5239505895649074839560) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17248919773)) (node (node (lf 1140973577) (lf 7527055287578597376016) (lf 1140973577) (lf 1140973577)) (node (lf 93694038668630720082395158) (lf 9371810779537410097204) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 17114587295) (lf 114359276273686) (lf 17114587295) (lf 17114587295)) (lf 3473693)) (node (node (lf 118209782145159) (lf 8264925058224903012382) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 139651399532616) (lf 17114325175) (lf 17114325175)) (lf 1908841) (lf 3440993))) (node (node (node (lf 1089541) (lf 810742501865848876) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 9150539916047970631720) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323533) (lf 90170355810340) (lf 130306155323533) (lf 130306155323533)) (lf 66528440148023)) (node (node (lf 7453250302387237781643) (lf 14362001475) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 7527082325669036064814) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650899) (lf 9127264264) (lf 16577650899) (lf 16577650899)) (lf 1153061708313116862)) (node (node (lf 14026940557) (lf 7084369458605781860368) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 7379562420672666271798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942147) (lf 9003056033251550101540) (lf 942147) (lf 942147)) (lf 3260711)) (node (node (lf 1288081174635470870) (lf 7527136360068471586846) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 97926681115941660810297348) (lf 9372062998708729348180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9150634525732254580904) (lf 3309935))) (node (node (node (lf 11074117765) (lf 810743601377476654) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 9371729710346070769708) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663119) (lf 1071947981182058534) (lf 1663119) (lf 1663119)) (lf 135805995245751)) (node (node (lf 112711552835717) (lf 7084261372214724771856) (lf 112711552835717) (lf 112711552835717)) (node (lf 92487031301390908245950482) (lf 8265006131814288850990) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1826971) (lf 6125057699778824273932) (lf 1826971) (lf 1826971)) (lf 3293443)) (node (node (lf 10182981059645083369476) (lf 109960827043856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1007679) (lf 117659958689846) (lf 1007679) (lf 1007679)) (node (lf 7315693637) (lf 16509747256) (lf 7315693637) (lf 7315693637)) (lf 3277113)) (node (node (lf 352291) (lf 117658348077086) (lf 352291) (lf 352291)) (node (lf 1892553) (lf 74775045537800) (lf 1892553) (lf 1892553)) (lf 130307900154029) (lf 3506559))) (node (node (node (lf 10134610055) (lf 864790088998453300) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 9371765739143089799212) (lf 1417261) (lf 1417261)) (node (lf 15101206673) (lf 140750642962500) (lf 15101206673) (lf 15101206673)) (lf 1693419988264583272)) (node (node (lf 96216999387271) (lf 9150341744470226436112) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 9371909855430677545006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810645) (lf 1153035863346249742) (lf 1810645) (lf 1810645)) (lf 3162383)) (node (node (lf 10256777044239291965458) (lf 7379454321087469649950) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362592311) (lf 8265096213702441074752) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 1153049061915164752) (lf 7449944167) (lf 7449944167)) (lf 3457353)) (node (node (lf 125905692598437) (lf 8264916056523206393896) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490495625) (lf 10403020812) (lf 13490495625) (lf 13490495625)) (lf 1144045712696983726) (lf 9663963152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810740296400142376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 100066832859176) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551710789) (lf 10403086356) (lf 59928551710789) (lf 59928551710789)) (lf 16712114357)) (node (node (lf 110512261111941) (lf 12885450816) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468971) (lf 9371900847131911159852) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 7674485120582419595272) (lf 121510330671253) (lf 121510330671253)) (lf 17181868252)) (node (node (lf 44531361882121) (lf 95667175669776) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 9150485879449511854132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 193520556818524) (lf 8560036937906308562980) (lf 193520556818524) (lf 193520556818524)) (lf 3408159)) (node (node (lf 1220745) (lf 7084360459103108497438) (lf 1220745) (lf 1220745)) (node (lf 9371810785588483047582) (lf 8265105227498765598796) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 13282196222757367775272) (lf 3539297))) (node (node (node (lf 4630585349) (lf 954857684640038947) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 9150593959243499175976) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117504253868195217548) (lf 1044925283906158628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 113039213253971786519593014)) (node (node (lf 3020038157) (lf 15033720928) (lf 3020038157) (lf 3020038157)) (node (lf 3154485265) (lf 9371756733043346669614) (lf 3154485265) (lf 3154485265)) (node (lf 1108007568553951382) (lf 107761266884616) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249067201)) (node (node (lf 3422740499) (lf 8264961079325340647440) (lf 3422740499) (lf 3422740499)) (node (lf 66524816023607) (lf 8265006136212335362102) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 8560172046994641551398) (lf 1990885) (lf 1990885)) (lf 3211569)) (node (node (lf 12819095695) (lf 105563719991326) (lf 12819095695) (lf 12819095695)) (node (lf 112713432342661) (lf 136353804124246) (lf 112713432342661) (lf 112713432342661)) (lf 7449960523) (lf 3309941))) (node (node (node (lf 13221798021) (lf 900815593925050414) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 7822230229749414133804) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071978771065159822) (lf 107762541953080) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 135805189939383)) (node (node (lf 918828891447050372) (lf 9150296708473952649232) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 7896107279136445759534) (lf 12282388627) (lf 12282388627)) (node (lf 999920077649821850) (lf 140746884055052) (lf 999920077649821850) (lf 999920077649821850)) (lf 3514795)) (node (node (lf 14295408773) (lf 9150539902853831098384) (lf 14295408773) (lf 14295408773)) (node (lf 1564827) (lf 139650191573046) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 9076734940747651481668) (lf 6778560549) (lf 6778560549)) (lf 3522875)) (node (node (lf 1400995) (lf 9371954882630858309662) (lf 1400995) (lf 1400995)) (node (lf 1761415) (lf 1044920334828765192) (lf 1761415) (lf 1761415)) (lf 15906480301) (lf 774698303698001936))) (node (node (node (lf 1237127) (lf 1144013269854871604) (lf 1237127) (lf 1237127)) (node (lf 3020201997) (lf 7896071249239915102252) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 1098992668690514000) (lf 5839167571) (lf 5839167571)) (lf 136905775554793)) (node (node (lf 96217938911371) (lf 7084324422609508073488) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517749035156) (lf 139649654702126) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510338079) (lf 1153052356020912142) (lf 6510338079) (lf 6510338079)) (lf 3457297)) (node (node (lf 12282159251) (lf 92369580261406) (lf 12282159251) (lf 12282159251)) (node (lf 4228309039) (lf 8265105220901695832128) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 17181769832) (lf 7449927719) (lf 7449927719)) (lf 3391829)) (node (node (lf 99517413499013) (lf 6715398561528040243240) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 140747891376140) (lf 128107132035269) (lf 128107132035269)) (lf 16577880275) (lf 1116982327450206224)))) (node (node (node (node (lf 1335429) (lf 918826693899681832) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 105564391079976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551661581) (lf 1107970730417373204) (lf 59928551661581) (lf 59928551661581)) (lf 16443547861)) (node (node (lf 7379454313395251101828) (lf 13422362691) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049777679) (lf 9371909854331165917228) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364884) (lf 90169080578056) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14093884496544902529118)) (node (node (lf 79724190736521) (lf 7084360451406527102992) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642742935) (lf 8265105214304626065460) (lf 105015642742935) (lf 105015642742935)) (node (lf 17248821471) (lf 107763145932836) (lf 17248821471) (lf 17248821471)) (lf 3522847)) (node (node (lf 1269899) (lf 7084369466302363254814) (lf 1269899) (lf 1269899)) (node (lf 17181450430) (lf 9150593979034708475980) (lf 17181450430) (lf 17181450430)) (lf 128108608430249) (lf 3309929))) (node (node (node (lf 2483200005) (lf 1008900880973979692) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 6641611587432091074604) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898083468) (lf 1098968477287219236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140204444672231)) (node (node (lf 5167751181) (lf 17046986878) (lf 5167751181) (lf 5167751181)) (node (lf 4362444841) (lf 7822239238048180518958) (lf 4362444841) (lf 4362444841)) (node (lf 778323) (lf 127552476479496) (lf 778323) (lf 778323)) (lf 17249018049)) (node (node (lf 14161207443) (lf 7379562399781945344016) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 109963377180726) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892515) (lf 17181229094) (lf 1892515) (lf 1892515)) (lf 3375413)) (node (node (lf 1843359) (lf 7822338308443889827870) (lf 1843359) (lf 1843359)) (node (lf 125907840311429) (lf 139654620758136) (lf 125907840311429) (lf 125907840311429)) (lf 16040943819) (lf 3449251))) (node (node (node (lf 1543577607) (lf 1008901980485435427) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 9150395803058917769260) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395921) (lf 130852286480440) (lf 53331750395921) (lf 53331750395921)) (lf 9150697582724241866934)) (node (node (lf 17043571204103) (lf 6641584550441164013584) (lf 17043571204103) (lf 17043571204103)) (node (lf 1482805) (lf 112161863598126) (lf 1482805) (lf 1482805)) (node (lf 794717) (lf 129751768203276) (lf 794717) (lf 794717)) (lf 3211529)) (node (node (lf 1237015) (lf 9150593946049359642640) (lf 1237015) (lf 1237015)) (node (lf 104465551409306) (lf 9150485886046581620800) (lf 104465551409306) (lf 104465551409306)) (node (lf 15638241445) (lf 135253084520516) (lf 15638241445) (lf 15638241445)) (lf 3506497)) (node (node (lf 29140078338053) (lf 6420241649148895789096) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874309) (lf 698136016963354636) (lf 57729796874309) (lf 57729796874309)) (lf 1648386740300070958) (lf 810727102260609040))) (node (node (node (lf 9740061023700435124228) (lf 954863182198366262) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 9371810775139363586092) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309215443) (lf 15973179502) (lf 16309215443) (lf 16309215443)) (lf 1153058410315284712)) (node (node (lf 10671480967) (lf 8264916043329066860560) (lf 10671480967) (lf 10671480967)) (node (lf 134152566636692) (lf 8264961099116549947444) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101321431) (lf 114359142055956) (lf 15101321431) (lf 15101321431)) (lf 3293461)) (node (node (lf 14429708439) (lf 7084324430306089467934) (lf 14429708439) (lf 14429708439)) (node (lf 8523341871) (lf 123158187999296) (lf 8523341871) (lf 8523341871)) (lf 1908967) (lf 3424599)) (node (node (lf 8412526040113757855906) (lf 7822203205952626606120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044949476249731208) (lf 85221681070094) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2007157) (lf 756694358199435294)))) (node (node (node (node (lf 1204363) (lf 1116985074618228776) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 109962437656616) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 936833944711200790) (lf 130306155323589) (lf 130306155323589)) (lf 2023543)) (node (node (lf 11476770955) (lf 14227767331) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 136350985551916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 91268592222216) (lf 1761367) (lf 1761367)) (lf 141304358953199)) (node (node (lf 114908697059465) (lf 8264952072126085890064) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974220161190) (lf 9150593965840568942644) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1153045214564942032) (lf 130852890460196) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326245)) (node (node (lf 156136825651212) (lf 8264961087021922041886) (lf 156136825651212) (lf 156136825651212)) (node (lf 1613893) (lf 117661971955796) (lf 1613893) (lf 1613893)) (lf 136904835670185) (lf 3309933))) (node (node (node (lf 10000343173) (lf 1116987276527599660) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 7527055302971760164908) (lf 57728185999369) (lf 57728185999369)) (node (lf 1958097) (lf 882796796832153638) (lf 1958097) (lf 1958097)) (lf 136905775440055)) (node (node (lf 112711552835723) (lf 6346391609265000529936) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215908652483279650832) (lf 7379562416274619760686) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1810635) (lf 6051171644292049518604) (lf 1810635) (lf 1810635)) (lf 3195139)) (node (node (lf 5704425491) (lf 105562780467216) (lf 5704425491) (lf 5704425491)) (node (lf 516157) (lf 9371864823832450269238) (lf 516157) (lf 516157)) (node (lf 1089999768121016482) (lf 13959299128) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3359031)) (node (node (lf 15101075601) (lf 9371864810638310735902) (lf 15101075601) (lf 15101075601)) (node (lf 1026932878649892996) (lf 698140414741495816) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 13429720636300764741676) (lf 3359103))) (node (node (node (lf 2617434119) (lf 1116988376039227438) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 7896026213243641315372) (lf 11611234443) (lf 11611234443)) (node (lf 15101206733) (lf 1044942876092203076) (lf 15101206733) (lf 15101206733)) (lf 66528440393833)) (node (node (lf 81604190059559036492267526) (lf 7527028265980833103888) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 9371900848231422787630) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101305045) (lf 936826793187803150) (lf 15101305045) (lf 15101305045)) (lf 3326217)) (node (node (lf 47830836371463) (lf 6346436652957855711262) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094074925) (lf 8265060184905422045248) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 130855843250256) (lf 16443547845) (lf 16443547845)) (lf 3227973)) (node (node (lf 88255274414891845003001860) (lf 7379472340983537303592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1477237857281671176) (lf 747682759690207244) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 17114718439) (lf 864770297587589136))) (node (node (node (lf 9740205152083120300036) (lf 1116992771199623222) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 130303739076749) (lf 7896125292435443646508) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 2097307) (lf 1744981) (lf 1744981)) (lf 140754200461544)) (node (node (lf 1187857) (lf 6641611572038928285712) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 7896071253637961613364) (lf 65424767508519) (lf 65424767508519)) (node (lf 17114587351) (lf 7231862349700968775702) (lf 17114587351) (lf 17114587351)) (lf 3293463)) (node (node (lf 100615985488019) (lf 94568603549726) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575583) (lf 112163608428616) (lf 12953575583) (lf 12953575583)) (lf 16040911015) (lf 3391835)) (node (node (lf 1368103) (lf 6715425583125804515368) (lf 1368103) (lf 1368103)) (node (lf 1679563) (lf 1044920335231418382) (lf 1679563) (lf 1679563)) (lf 13724904574675183108148) (lf 819744752982736926))))))
set_option maxRecDepth 524288 in
private def p29190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd243c6874c9da708ec2c54ea5845a3a92768c40308653b3e1ff84329d8f15ec7634e2b838a0a4c7154ecd8af616c429f4743845a1d0a2c6c22d0cc601fc3c9858c9d97120c3c2876f8f7a1dba764ce1d099e04dc23e4e5f9d0a1942247c48f1cbd0e9e1cc83a6840f07141034ea5838a15ac7524ec78d3e194210ec06d039a0c6c10e402b805601ea762c0f300493a0e0e28e829d8715f41e94dbb839a0c6c6dd4ec18ad63a1a75fc5430ace162a13bc2770dbd3a5e2f28df8895712ac74b46dd80ee09d436e82c10f021cca390c7210f721b5403b444b8896133a75ec06f095a0f4a75dc10700ed1e9602f87a49d73139424b4eb782fa0c8a005c00b01c137f62768dfc8f371eec3cd4eb587fe133a373c7b90dcd3a8613a8547082e3a82759ce2905811cae2ea872b0ea21ea23a4c7c10e920d22746c5771d193a1e0e282271d0d3ac627c851e9d5f17a4328407d8aa201f2756c2df0902051a755c1cd1b753aa673980e0893b19041914499893212f424e4ea786a20a7a714ce290e411be63dc86f89d4b0bf41034e9980923a62751c3ff089d01fe0e2807e9d4316b42df4e9f825a05a274ec53700493a6e2a8804907ca3a6621583be9d1b15547464e97894e133a74ac4fd099d3a4e02280ca9d2315e42d143198c6214fa189c31306320d5a747c3e50b49086e0e6821a85ff071402c807f8ae20bfa03ec5b10ba1000603e800100fd3a361f285a09d17099c2e84e898e061c3a716c26506ad1d76716875c9c6b071417e8e3500f93a1e14882048e870bf433282df0e8639d2725c57b0d3e392c742c5390bcd3a0e14982049c4b0f9c7124e81809a064273fc471095d39f62f4855f0a7d39ee0228e469cf31e0436e4e778b020c9603283d286470c8c1a58324806f070c01b4e75838a39c2739c7250dd31ecc3744e718ad6017c10347a5838a04b417e820702d21c9e39386fd8f4a1bf20a9c1e902a60bda737c68109da0de434d8e6d9afe069a6ddc0711b7539ae0bb8501095d37161c58dc49cd30fbc2aa85a09ccf12ec732c3870d49398e31d86f69cc3158c0fe4e5f8916133a72ec09d0191396e1c1831c9cb314f40124e579cae356a3ccc52b0a5a179a13bc7510f3107760e1803304ee077272bcd610cca34fa72ac5e91c95394e04e80fc8cb317a430e46558caa14d432c4e51839a08762c1821c9c9f0df46e34e4d89be13841e1474f8f920d243ad874e8f6f0c2c3e287418f6e1d02725c57b0d3e194a724c2830512097c0654e47813a032a722c1970195390e23985f48f5b1eec3d64e41839e097c0124e3f8d3e179a17fc2ff040d35ce00e853e9a8f35cc3328d469c7b0b241ab4e3b8cc2350a71cc355050138de0e6857f0a7d38d61038e338eb21b52718c0611c3538be03c87198e3238b63dd86d68e631ecc3984e2b8b1608143c9c7590f2538a63dc872c9c4f097414f47718f6e1dc2712c04307811ed62b985a28d9b1b343da43a587320e92711c4c1099a10ba710c1c303b9387e1cc854307ae0e9270ec5eb099d00de16d8545006e077a3a1c33b0e421ee43a14e1b84ba028c07e4e198c361a3a70bc1770a0206c2068c507071a1a9a066c0cd0026034270ac4e5075610ba709c4ff0c9a1a92708c6170c0e14fa25ac78b0f1a1d5a20ec5b11c01106e20d84b50839383e269850a9c1b139c30686929c170e043534e09894a381e3bb87109c0b13a43484e03880a140c2ec86a7069a16e2700c68f0d2217a42ac853e8d8301341de46bf801e1b0435f4dff8c621a9426185f49bfb144434e8dfb8f7e1e0a6fcc38b0d5137de2aa83ba9beb155c12185a49be715140ee46f7870e1a8a364c6c90ded37c619084af059211c40aa4def891212342674ded8a12070214cc0a3053203f26f5c2d106ad37a61f48de78aee0f4a675c2c9063d33a669f8d5b0cc6358a3a2cddb0e8933866758ce90cc633823a3c7a50e8d37960e5804f0049378e1e1845d0781378627284ce8de71eec37947a38f261ee43d14ddf9802133a6eec563009e0efa3b1c7810ec5376e3dd87188e3f04c41ab46cb8d961c7a053c197014d37662be85850541375e27083ff08be10ba6e9c1e5004937362208dd28e1b37343864dd58ba60a92369c70d0da61e0c2884dd3887e0a926e8c21d0afe160c3544dcf839a08726e6c7c10f05372e0a5814f0049372607d8dc784ba0a926e2c5030bca1a9a6e1c1cd0b0a08726e0c75f0dcb1ecc37247618d5a2e5237ac7610f4a1bd23cec7b30f3936fe2e78a989b7b1eec3ae4dbb8b0a086a6dcc7830eeb1f043ba4db78e061e123bcc78d0ef11dde36687769b6b1d8c3c0871c9b6706d44df4db189d210d26d7c59f07ed1cee39d87b70e0936b61b68377157d36ae12e82a09b5315d42d04da784ba17340f382828b5714ac32945a98b5214ac2d54da58af6194a6d1c153076a12726d0c3271b3f0d441544d9d839e07441ab4d9b84ba0a126ccc947057629ea6cbc403099d36562e786929b271d54381c7bd0e0536460f182808e731ef439c4d8f88de12926c6c2c91b1709741ab4d898abe0f023acc7b90e411b4636887589b0f11c424b4d8583d2093a6c1c7531b031f043864d7f8f8e1c563c687148f7f1f043df4d7d81520a126bdc7bf0f821d4a367c6cf0e1135e626b835d03391456277836b034d144e28a84b10a2535de2dc8355099d) (ReplayFast.packedGroup 6 0x3e1e26484329f0b1ad47c1c4e30d1d3e060a884969eff07fc1844f7d8e821c427bdc55f077d3de62bd8e009eef1efc34e4f7588ea04e27b9c70b0ee53dc6311869a9edf078c7b58f6d8d060a0a7b5c1e305e13da61e6853e9ecf08041844f6580d200927b1c0c505093d861bc869b1ebf35fc0d44f5d8af619427adc5bb05093d661a882829eaf11c42494f55869a0a0a6abc3a11aad068605b81a09ea718b434d470786e61366312869a83430e840d0870708351066383841883430d7c26c80b7028a0682383c7670e0d1de63bc87c69ea3125c7a7c4931e9b01343de4f4b82ae187c1904f4984120a7a389c55703ed1bbe37787129e8f153c0194f45808207e26f9c3ed1be53a3e2aa8e8e9e17154c79c4ebb80aa3aea38ccf0b0e3200027a1ce3d0c393d0629082049e7f04c416a4cdb80d2336a79ec02d021a38bc7964f3b8ad615142c54f398ae619cc2d14ee589023b923d5c0690f553cde04d820301bf037c79ac1590d7d3cce36a87590ed91b7e36f80009e43158c790454d8466153417080770e32077a798c5ed05a93cbe02483bc9e5b15140194f2b8ac6013c1e14f298e620b02793c18b06413c9629c852d0c393c8e08680009e43013c1e04edd87c63b7278cc58b1df31e5c73c8000892301342484edd80923b72741c26f0581112e1218ef8888f111c225474b8ade3a0a22dc45b0e961b6216ec2dd1e313c7e2a986730b413c762048f1b8a9e0e9278cc54d03bd3c5e0a882f29e2b10042dc4f1385920c82788c3e5077d3c3e2c282189e1b1b8405c4033806609bc7104f0b80720b6c0ef420780be0bf41034f098ac207ea783c2c907060c82782c4bb095d3c0e2bb85a49e0305446c34eff82e204e23a2c4711d290cf616d80370e8a0cf277ec2cf06413bee2b985a09df315e42ab821b043207ec6c681f89def0d341424ef580ca025a775c56303f107d602081f48f2715ac3c944378ad608bc1024431886212fc21b4e438b0a03b410c4cdb853a15fc6e747ab853a1eaa2b2c56519b5348e300853e9a3b1e0c2874d178a1e1cd43c24d0185920bba664c5830431175e1688e428acb34042b283d51a3616147758d171a3a34442a1823b0216175c2c787951b7a343c664812311c93486132853e9a3f130c264844e8f4714140d845d78cba08ec33186651a46348469285e91dd2194468f86950ace0a542eb87a30b1534761f68d1c9de7343c209858c9a03340466d4dc18a8e026c01a8275017237041d24d018aca06341f68d0d07aa01746804ee78ae615442d14d018f66344468e8d011dce345a778c4111c3d3b9e17e8ee68b1b163422d4d1787ce345a777c3ff08593bb61c383569d4b017c7524eeb812a15922f7c5ef1d8d1e4e3c98dd09dd317a43368ec69dcf15ac3c982069a1f00d46874ee58a960e9a771c505070a06c2770c29104091b0e36180e09dbf010c769c555077d1ee614887b89d533aa4101456580ca1e446f38565007a048c12580969d83113c743c3ff1a0b02840654cff8de61bea67ec24500c6025a67dc5750cde3aba3afc93102c2254a361c6e90d85159666d8df30ac916461ff842e8b1b1d2c3af45659a3615942c8818d00ca39dc3c8858d00b6345c68e8d231a1a3a1c688458d9a0633f467f8d0519f6150c02e858c9d0f150c2c6459180ca379c68b83d71a39163e2c885210b1d39ce3a5845a9cbf156c76747b38f663442248c4911b1137ce0328de68acb01946f38564997f141c0d8456580ca010c65f809701fe0f4c3c885651a1a37cc3d982291a2538ee20180a69b430e0c6d04cbf9a3638ec65f81111cbd38ee71d8e5f843e0f4c3c885651be538ee0828cc89c6b15442d247938f26368a715c753072537ce66d8d0d00ba0a4410287250dd2038404d8cc89ba30174148856b0409368e2a1858a9a1f104c70f47c18cfe17a433e47bd8ab60efa3ddc40700491ee60708e7304091ece11d82251a1d1eae2bf82188f2316141e9478d89ae143a246c3e709191e2e1158e348f0315ac71545418a823b4a2c6c56b0b191dfe2bd8e5e8efb07346e8476d80aa3b023b5c0591d0d1da632f8e3a8387070c6f9475b89ca368a0f0c1c303c1076e0e181da83bf070c0ef43a987320ea2101c1c5040508160e282048d331a0434c469b8d021a6a34bc6810d2d1a76340869c8e2f1d6c38b470b8eb61c2a3a8c78d0f151bb63a886ec8dbf1d4436f43fd8f020ff2363c7810d8d1bfe3c086fe8dd71e0437547678f561daa3a6c7ab0ecd1bbe3d586ee8e6b1ef439a46c58f7a1b1225cc7c109711cfe3e0873e8e971ecc3b642c78f760b1a371c7bb0dc51af63dc86bc8a531e4429444b98efa12e239ac77f09710ff63b483fc86931d341a446c58e960d22163c735058d003e362800e8d871b0c00746bd8d7a003a363c6c7001d39860e58e6083bb15240ee4e178326385a01bc237006d37d62bc8df4853301a414c4139832a04e210cc1cd043107f60e581fc83f7072c0fd41f7839607da0fcc1cb03f1085e0e6821685ab074416a41f5839607d20d8c19303613a5e2818e969d7b160475e4e13870e384a6e1c0711b8536562748d949dbb10841df4edb86a20d3418f4ed982da009276bc60d0d753b5625f844e891b010c2af8e25077e12342448eb49ce3017c0e28e9f0e4e39c2715c2291c553a662ad8e989b1b0e0c6c647098e12)) (q (ReplayFast.packedGroup 6 0x16b42df879b00863734801479b86aa0d3c75045c186aa0a1414581dd069e0a9426684c1073e10d42e0879b1d432ee40888dcd17951e6e26084cd073e10d40208beb0f362f72714cbd3008230ca2e0c547004e09c4710871b0f3a17045f68bd30f37105c04689e08b83151c1cf85ad0b7a16fa0eec0270b8207745dc804300822f8c5f58bdd0a8e0b0471087339bb61cba0eec27505821cbc3cd8ddb1d42077436ec6dd009e010c5e046dd9792010461445c1899a13045f68bd304ea010c21a8c61082e278404488f28a830d541a78121054a0a2c61880270b822fac2a085491c421c6c39882c106aa0d3c36e45c186aa0d3c09082a51862170436ec113021a37345f245c1832e06546f2828b004e170471486dd0e6538a671480788b83065c0ca8de50b820004714c6d90e620b0413a8be68b8300142e0873298231104636473397c60f642208be48b8309d4160872f0dc602e42dec441200515060138beb17ba0434160872f0e661b8c73c8077000a02e420a84411a3504866188355050a15045f58c111de22f9c2de8bc1021a406c0908e29184904862a08ef10b7a406c5f38bc106aa0a146188c110b5a2fac0cb81930b0a373c60c86d70db21e6c398901717e603f40908d1b082a170280ec4ef1fa93066791810d004e0f5403b8057183205f43c8501b9782087c800823d043215e461745bd9de215042de821f200208cc11a82190af22f3a2decbe706aa0a146188541182216b45f5854903ba1c6c3ce85bca033048407e50139d762f5a778c355050a30c42a08c1117d63bc45ee9013043e08d41108be90e562f7a809c549008616b40138e210e361e742df9003023e2f5c14a808d13ad047e0cb8193023d3bc626084cd1862010c21a8355050a150460885ad17d6065c0c98ef1202615240ee871b0f3a1cc475085bf2006405c08f8bf8a02f0a5408182c0a027010c0cb81931852105c51f89e1052a022407e8bf29de3010c8098ef11851404e10f8043046a0884809841718be1cac61f5013947e0acc7fbc08711e530465f584cd09822fb46198ff720262f4c021843518c2105c4f0823504423042809cff717da009c086823311a6077438d871d0dca404a80ac41713c1404e73c8bed021a404c0908ebb1801404e80a8bec9fef15245f68027043e077438d871d0dca39e43b1901300862f4c0868ff7202b31b420a90149fef087c26684c70982132c75d8ff6a02b02e40028076a0272fb401384cd0982064c21a8c61082e28fc4bc83a5202602345e95013899a131c26084cb021a0f6405c8c6d01b63fde2208dde8a8330c41aa8285099a065426084cb032e3794020804b086a15046308bed17a6304c20b82751fee07a4526900b828a125453e4ff793c2089c11e8c11988e320c395c5790431150626084cd032e06546f28435186201041aa82850b5a15046088bb90e563c3c5ef472b844e1caa608c27518223bc620b8a82982309d45e48c11187e08642bc8c5f047a27a2608c293044e275a2a0c04b0082009c0f4854118223bc2714c2930ade01641608e2904093bc60cb81951bca317213bc2771e45304613a84170a8e3a8451f8a4d0f3e0a4c3b183a5075205146038bbd04860f6c6084541843e16b40208197032a37940138be31772151c3958bdf04862f845f483db0ace3fdc2a08be50f2a36f4778472b852615bc02c872b040930c68068c309ff301e413b8da298630d541428beb032a065c8054beb98623fe45f54c3184de09d46185011a0220a541488c46a023133426384c109962fd41498ddea01f30fc1488bf8a01b06540cb9006a01720e401250099c6601e2803c1cb004940161b58392a007400c20a841117c5400e5f2841718b54006800822104662f0a800cc25044e2f027ffcfff046a08a46124fff985e0884622411f823e03f27fec1cd00493fee0ca8197104a00927fcc27117b93fde0cb81951bca2f8c013804117720f6c2c587971cf23fd675d844117ad38662738e189fe702dc0cf4ff1841209427f7c15103213fb62ad855909253fae2808641030a12ba7f4c1cf039a0a7a7f3c4ed0d02135c39a4fe584c60a927f1c6090c3214fa7f0c4ed09b237ec2874fdf89ae3f4226cc37309b13f7626b8fd11fb736dc2874fd989ae3f447ebcdb70a21131626484c5095d3f560d48fd38e1a143a7e8c363015e067a7e7c4ed09de26ca7e6c37f071a1aea7e5c3ff08693f2610783229f8f082c1244fc5841e09227e1c5e505453f061c582a78c7213fc35242a3854e0d341514fbf89fa3ef60b884ae967308241914b0f8c9a3eca57acb39161e0cbc57a4b39866a0ca459c4fbb84123ee676d82a08ccf161c3334fb78c46363a7dac4790271085e03482169f6705f41904fb186f213d434e4faf89fe382a742c407014d14d629a8e848e9f1a0431282c50e9e1a6a6eac0d31ba93eb603682169f5718ec35241f783ee15842ae869289b313b426c4fa9841600927d3c6b51f4b183c3474fa3880e03940534fa18426396a7b8c4f11ee13e7e1b6869a8eff0c7418f817d0efd3e760f182cb05dd3de627184fb0d5a0e1c34886a50d4e17147bc4f9381823e4a7ccc25d01da17947cc4f9b84ba3e661c582a49f2f1eac1914f958592078c1774f93817600927c8c1e304913e3e16482f29f1b18347c24f8b8ab60f027c4c61f02ae0c8a383c4f50e0d) (ReplayFast.packedGroup 6 0x6540cb83e9004a07942d2441f805200bc5f14051979a014422086e280a310fc1aa834f00a211041524051800a014422e8551069e107c2bb839714fb1adc2d04713844e08e461e441f80a211840f0c90f127e068615688f880a30014260841f032e06542a885d10a7600940f0843f08a216ec1aa834f0996014453e804b0e2607a4150849b07d211048088ad1148a2aac56b81a115b901461f4841f000a07840cb81950aa2174429d802509821a3c299843f06aa0d3c2d285a1049219c422082a500a11ee61198239184d107e1f4841e80a30d3c1a98a7d1b9e3c9c028441f800a1a0c0cb81950aa2174429d80250a66078421f8355069e0d4c2d285a1043e19bc20f8a7d00a211041528f271b9d107e5e6843f06aa0d3c0cb81930542406437187b9190a311c6008571083d1ee63718c4d0ade300c20fc41f01362f9a20fc0550f7107862a884c10996107c1f78f4d0776174429981e11cd129e60ca819700491c4e1a9871314f2403253ec3530af2090c2d18713201a183c53cc04b05e52936016802917b923ce1198f468f4311345ff479f847231522c3c23918a500ce2c3843f00651e763ce83db07ba316a3cecbcb07ae2f222c3c587006700cc5e683dd18d1161e2c3879d17ce31dc220823d18562ff41378f2d0e66405a3cec58717722f4c5e0826f046a3cb438d8731202e11045dd458780660d541a7858717722f4c2208bbb054a040c14a879d043e08a47878bc28f3b065c0ca81cb004a27ec48781e5148a02dc2308ad68b8302dc4754587832e06546f281cb047a0f6c5f18025088209de0258c0b021a00a46308355069e0a945fc809b00aa0a5442e89fb10b207a4555813d0d7e1b5c03b40338b822f3413b80330b0e065c0ca8de5047a3c8c73c87970f3731dc75f8c5c8ebb01545fe45c1887e09da2c3c197032a37945f1802f0a86161a019c277179a00cc5ee8545005a161e11e843f17da159c2e0858a84ef2f9c26684c1032e06543ae8de5085e00142ae81cb179a1d1c11e802504ee16c42e881e500fe239213bc4cd0982065c0ca875d1bca10bc5e687470b0e09dc62e83f708262dfa13bc197032a379413b8c5a8ebb2f34019c033185509de11e82771d7e3bcc6364747822604345f246e3820e04345eb46cb846a3cb22e0c7971cf23fd42dfc0011e46044c5f245bd8b6238da2a4c55b0675151e0f782808a8306540cb8e588677107c1df42bf832a065c74e41e18c1a125a0eec111082623ca090c8f1016229e2002c00518e9015e02b8076800b30c41aa82850242001426584c1008600fc24a84cd086a01045f3827503ba105c53e8c0f06a607820eec04304ea10fc62d900302223fda002c121000a2f9c21f81dc8173026c08180b883bb09d41aa8285099a13040ee41e1828a0bbc52641dd88662f2c20a8a82800b04840028c31004e06540cb843f17ca044c0ee8de517c6400c2a383d90b1a0e920eec005024230c40138bdd0a9208cc0ee871d1cf2113480941dd97d638845ee4005824210fc00281211862009c0ee8415200631ac027823d1a363cb438e8e79089a3aec5fd41dd899a1304219810d04ea01cc0908355050a23cc03fc44d025500ce1198f2d0e3a39e47914005824230c403f81e104661524019871d1cf21c6c372810d04ea009c03b800500aa02e420a81dc83c310fc09041dd889a2fea03fc10d04ea30c40138355050a13340ca84c10996065c0ee81e1043e0afc6f2804b0aae07a421a833b0a82105c6278c3f00b201dc36a875900fe31942f4866f092a18722a0ca4d0982132c8058c0e8677130434942bf80e6092210cc75d00f107860ee827500e60d5414281e1200227a20f0c12118620d5414284cd032a13040cb8de50096155c389843503c209d461e8c4f044e40520f0c27506a608e415f41dd84ea04846188355050a13340ca84c106a6065c0f0823903ba08646f2804b0aae1c4c21a82bf85e6278479c841718cd08662b982190516086c3d58239021a09d41a98bf3183230ec04d86d91e160cec39882f113d60afc19a89d883bb07840908573021a09d40398c31004e13042658243089a2fcc0ee85bd0136150436b86e30172102420b8c29009a15541f78e691bee38dc30184968b7b07840908573021a09d40398c31004e2fcc0ee809b0a821b5c37180b9082e30a4734833b0bba373a2a0c239004e3aea19dc65d0472043413a802705f2306436b86db0dc61d1c05c841718520134602833b05be30ec3398c3483c307841218c2683c304840868195032e1eac6138de51bea0f545fb8c4f082e37020eec355050a133426084330256346c20a88f2824307740f0823917c213042668c3106aa0d3c09081dd03c208cc11c8541086a0a94142810d0b7a09d407688f28a83013c61341e183ba30c40f08541073e1b742d6c231178915060f08bb904ea0d54142834f02420a9426684c1086a2f2420b80ed0f3623ca0f0c355069e0484152811d1862010c0ee854103c21b741188c4e83c30d541a78121186201045f584c1099a010c21a803f03ba009c14281e117ba105c47981111b9a346a0f0c23103c2105c5f041e18a8e16b42df879f0f421d8c36583a903c2051460445419c5208c462b41dd86aa04841458c31004e0a142a081dd0b821b7413885491c421c6c3ce8ea117a6010c6304ea18dba15241388355069e))) (q (q (ReplayFast.packedGroup 6 0x4741378be6823b0d4c4f1814505de2762045c041185502260198a790082022411d8235184d0226639805d806e00cc002855107ea3c0a01bc033000a017401b808b011231ac1228586811300cc02e81cd032a065c398808b17ca017401b80890f562fec0818033039a306462d80050b621334260842f06aa132c14086eb1a3608d42df89e1007e234c4ef83a10ba2278c2ac849a811700cc02e81cd032a065c045808f811a0092045c08f000a017426684c10066073460c842f006e161c045811106aa06540cb802500820a0408e8ef30082169c47988d313bd04761eb85a711e627a2047c00500ba00dc2c38c728117017401b80050112022c2c38be88117017401b80890f5600cc0e68195032e1cc40e68c1917c60f5c5eb810b032a065c0128bdd046a00fc5ec8bdd06a62f8417782db1406022c46b4089806601740e6808d14f100de019805d039a30640ca811d0b1a087c1208c6901122f745f48bed17c62f8401d854507ae3afc3ca8dbd1bb60e9c0ef803708fe0b5c5ec803f02a90226019805d039a306408e858d048231a41aa8281099a130421781110482073460c84cd032a131c0cb8193004a02240478945089e03f4145873303ba0f5c3b1458d823a1334260803300ba073460c842f06aa06540cb858d0f422f946358f0f004a0a2c02082811a3608d436589e10e3602c479447a1806601740e68195032e1cc4019805d023a163426684c1039a30642178355069e0a04787828b054a2f9c088873301da0772399cc5f185223cc3d087330d9523ce62f82351851163647986eb039a30642d3858d07ae1e4e5f4876384de30ba2c6c1cd1832169c0ca8197004a009c5f3811104de104c617858d1c3d0476019805d000a15441228579023a086a375cbe504de346a2d3cbc917c504761a783531be60fb42d3807f82fa1904190405d80ba1ba402e811d006501761aa8bbd050201fc0198005069e0a7c3c9805d20221bac429826f11d61b2c38e876317a6343c8074bd390723062475cbff05223112429cc2505222fca375c5b10982154403e85731c46179c7128bef1d19017603f879302220d3c1aa829f177a0a0401984cd098e130447585310a6e14ec412826f016e02ac6128bf310a601747118e25089e03843758729180630947ff8dd1185d23ae03f879302220d3c1aa829f177a0a040198005099a06542608197183210bc5e9802518123ffc475826f18520f5c61748eb91d602244eb4c09899a131c6044c19832a065c021802497a701fc3c98111069e0d5414f8bbd050200cc00284cd032a131c2608197085e00945e98fff181301f42274bd391a6251404489f28f270d545de828100fe00cc00284cd032a131c260819717be2f5c5ee8221089e30240128043085e2f8c5e9807d0f262fa2604c03300fe0d3c1aa829f177a2f745ef822117ae042c148880b01221f4a601ce8d0bce2fbe3068beb8d561a3a5e9c4cd098210bc5f1807d07ae2fa24a2c945016e23c2469c08f0116237c05b88d2979309bc6144bbd806623ce0ca81970e8d01fe0198195032e01fc3a3c1cb0e630104012407f80fe31045f2803306aa0d3c1408d1b04de088408e829f17f60a444eb80891ff501fe5f286e917f6040c03f46e986aa0d3c0cb819301fa113415045bf832a065c404802484ef0a042e8407f98822f940198355032a0d3c0cb829f17f60a443e9802500820a0468d826f11d5014612485a4806700cc6398197032a01fc0e6802500a200141aa83530996154413b85b11c6e161c12182810ba2388c1d78e8d0f2218cc22d45878aa216c471b835309963aac773863508b718042fa427788b6014413b8bcd05bb31741ec8c6884ef01445e68747099a130422d842f00fe09dc5f78c590472000463886d71bb608e4633841311e6288c1218c3a84ef2f9c0288c6900a22f343a384cd0982116c2178197032a01fc0e68025004e00142c38c4f047216fc36b8ddb05ba090c13b8e4311c90b7661482dd0d06318a2c3c3550826161c5118243050230ac1378a828db313d47b0445b80a201fc1aa8197032a3794140845b0e8e2f9c26384cd089e0f943c88197032a0734012804d0db21b8e6e186dd82fa064236cc0ed032e06546f288f904de30aa22dc197032a0734012804d1bca0e7c5dc86dd04de2ef41a98bc505de0b6c52a407f979a1c4c5f3845b00fe15dc36c83d5005201443a384cd098210bc37186e90e421cc23d0ce8318511cc662083d9187d1c8602c87210e951ba663683d918c11b8e002855106aa06540cb85b10ba2169414081e5200d116e028874700fe15dc0028551099a0d540ca84c106a6132c0cb86d9085e116c2d885d10502072c012853f03ca3b9c30085f50ce21a3a22dc02908b6016403c86d50eb21d2c63b445b988230fc209845b00011b6603f8195032e37942bb82491d1d01fe028803306aa06540cb8be9179e31ac622810d044e1b6464186e318be37941408c2f049a09bc03f88d28dc71b646418059044e0434014841307b201e436b86d51b7a1d641d285210ed61e8236cc059044e04340148195032e0a4c3a587250e521cc473c82c100f209bc1ec8c2f1bca317a028c03300a22f3c1aa843f069e110415286e317d22ffc04d8c83052a0154086802901c21ba436c8eba8dc7087c1138f0f188901462bb835500a20a0400285510396) (ReplayFast.packedGroup 6 0x9bc03c43a78ab63b72137d01104dd093663a87b9006e0044029807100d639141d380ff0dd601e461f8f3317f101ee0ef8297006e31d40cb839f00f60934008805300d60e9c213843f0dca033c07f826704fe01e4221885304dd0e9e1d38c40849b01ec0ef824d086f10fc6208059006e10fc22683a797f6041c3ce424d80f6150c1cf81df052e00dc08d9011049a0154137810700f109be36a8e790eb21e5c21b8712849b2fd412681c380b21e0208dc07301a61ba412680ff0236159c620805904dd01ee0ef82970ad2163c07f8587008e00dc63a8107074e1e543cb8dbd1bb639e42d3807b019a1d7413384410386346a2c7c44d087e162e0838bfa8ad30a5c2c3804503be00dc77c8569181a3afc21f8c128ad300dc2c38297008e3be40ef8c7500021b5c6de8ddb0b4e3b942b485b1087e346c63781c30ab23a2a2b4c587008e01cc1aa834f0ad20a9412981048ad3034c1d3cebf049b133426384c1099630446ef41df852e00dc46b824d00921db408981df089a3be43cd42e19852151463085671e31077e0248113008e011401b8c75074e30a46058bf90a8a015403c86d71cf2376c3cb81df0b160b842b4856718c6319446a8c60874f01240898047008a005c01b83a70dbe1d921d3c03711a600dc77c8ddb0a860e9c23f803718ea368c2c785690cba1e846028c1703be0b5c2fc8c150ab219623d0c0371b4615a42c28ee5006e31d42608c790f361e8463e48d58b6217a42ac8e368f4316c43418e008edb044c01b8001052e093402380450092005c46b80371cf21e5c3b687a11cf21e5c36b8dbd006e31d461f8713180e16c42be8ee51b4631242b48559189617a429f47a1806e39e43cb8f3a8edb30a461285430ad6162a126c8d7052e00dc63a8195032e161c46a84090856044c12688eb00f21b5c36a8dbd0eb2387c6148c3f03961db4012806b0f4123ae0ca819700a6016401281cb1849093614b88d711aa044c2c38073006e074c12688f300f20154475807891e731d42158409006e1b5c73c8dbd0f2e387c79d8c3e91d706540cb805300b200945fa81190f9923562c388d7052e00dc0cb80cf1c8a099c07f88d503861c7473c807900b2015408c8bf491ab391407f8c75032e033c13f82670b0e00dc61280590ad6017403c8c330daa39e43ac87970eda368c46a48d7852e01cc63a8197004e00bc01685870f2610ac067827f1855235622687a08f271e4c61445a78812169c3dc48d38dae000240bc267019d1ee6213842b18b51e860cb8bf917e610ac3cfc27f019d1e7679980788f27094439947638e8e119c7004747898e0d3c1a984cb0bea1a0c35245a78a860e92233c5b11c7d0a5e01a800500e600dc038806b08ce093414b812b11c90a5e039800500e2119c126834f00d60d5414f8053002200dc63a843f0dd60a5c6228c2517be169c61f46eb87c6152214bc00500a60a5c6418c3317da31842d3c3db1e790a5e5268e39000a014c01a874b0e5239e403c86eb052e275c2d383db0f25119e002807100e609442334713988a311c75f8c3e8dd72ffc1ed8bf888cf00140358071006a01cc01b846711d64044375806b079210fc09588dc8dd740441ee843f18820a445fd4467869e0014035835500e20a7c029803500e6064c46a896102561194230846708a237744fa89f9083e1374277850d0f0a1c0c27784dd11aa01dc36a81b90dce27c41ae836b033e3f5405680e0806f00dc63a45ad847a1e7a01bc6eb043e16b43998005006e01c43894733808e1cca2d6c6eb0f7216b45e0400b801605a2044c089179e2f0c1168bc48e67157413f81f88dd71bac10f871b07da3bd4398c12301020012375c6eb0e37004401e80048dd71c6c62a86eb044a311238dc6eb047608a461e46eb832a065c0e6806300491b962138e44823b06540cb811c8d97089c14882fd1d7638cc10145bf86aa065c06580cd008e0a0a2c6c125007a025a2c3c195032e073403880248a630a0c1fa44438a9e00ec7178e2087eb13342608197019a0324024842c87e3011c806433b8522241a13bc4f5035109be3ce8ff918b50776636874b1881047e6c18392821f0f6c62e410580e23c3a047c08f021e04040828bca821f2ee40848be4811f2eec5eb810f17f5022e0c981c08113089c11e8c44806f001401b806b177501761498eb30e9500de002807100de0d3c0698355053e2f0c1488037177e2f0c1a78353178a0c7411282fd13dd00de10f800500e22f0c0378bb9013600d40298bc505222efc17e8ea8806b00cc01a8103020e2ee201ac005006a01ac5eb4035806604345dd806b000900ce0328005800a00cc01b808900ba0d5401a828103ca0afc0f381cb0a82022c2e3853e806b00cc0ca81970e8e00140198037011201740ca819703ba00d42d381290fa2023a01acbe7006a00cc01b80050112017410f808b185610247a3826f0e361b9405c811e83bb2f9c081811f806e11045fe408b806e0014019808b0112023402e408b832a065c045811d8a620092045c195032e00940028355039614ec13b40898ab6010c1f8833a80bb017401b803306aa0d3c04481cb039a0a047ff8809011609bc08e811f08860a8208ec1cd17be0d3c7f48bd70522202a045c1cb17ba02dc057881708c21f32044c08906aa00cc53c80410502022c01f8c0f0996130401f84950082)) (q (ReplayFast.packedGroup 6 0x82472d454389e23d4a290c4fb1cc9110e1ff845f089d10de26d8fd0884f13d46c087bf034e0c0434d408589ba021220fc38901f606c21f7c4ed0a1d0fae72f842e87cb0b2c0ef43a789d61e321d2c1851dc50cee270845f0a3d0c6670481a6861f141c1c686a902ea3e5c02c430d87fe13a46ca85cf1b6210cc144855f009e378c30d81fa85c3143c16ecdfb0d350a5e1c18f4884df141c1c686a4849b18547c0421982ea0e1418e42038c1e1a320fec35103c60a0a0efc2a1054a02747b241dd9eb20bc20e1c5df0c6e1a82098c3ff08be10ca092c6390cf101ee03d844e823701342478f8a821f173c70240df8bb214fa067c6d303510216058819e80f701ac72940798c6e0c6202ec2b5128d01661c68cbe80a7011c13f81fc80a3046473d403b861e0d14186403782623cc2019c3eb0b1900be6f984fd07da15547128edf09ca11c475a402d89ca0ffc3a2402b8c1a1a3a000c001179a1cc438d8195032e014c7fe80530dd200dc01983d518ea1c6c02980050056014472284090856065c0648267005a06543f48024805b00bc01d802c80a70214019c0330e36014c03282be80a731d438d805100a6019404b8587049500ee2a7803a80a71c6c7228c75032e03242e385cd0056168438d8cfd099a0d54263834f099601941e986e9053e113c2f38639031a12ba028c19704fe032201dc03b038500be62d810b17f100b668d810b17e500ae09286e4804f00ec2a78e208003000403d8c75099a0d54263834f0b0e009c002806b053e077422780010b0e310c01b807b0002161c0138035000a01bc0358c75069e0d5414f81dd021e00ac0298c210d96314a015cbf50e423002013c0010b0e009c035802a804f009c1ea8c751d3200b421f82dc805b1334263844f18ea000408d4027800231d403d803706aa06541a78197004e043c2c383e908820a7c21f9011109e0094029806f02360d3c1aa829f202221344288353006a01e436b86d50eb21b9c016874b17be2fd460d80df063a2aca016c4cd098e13042658bed188e377c79b8c22804f09bc000858703be00ac0008587004e016402a8bf4804f0d3c000858706aa0a7c1268197032a077c01281cb0a8209bc03d8c751d3600dc02e802717f230fc6148291005a213c4058079078a167c36a8c670eb23b1c770857118c9009e0e5807b18ea3a6c0008587006e00bc03c86d70daa36f43ac802700a2102478d83a510a63d02028c0370002161c03d8c751d36072c013802f00f21b543ac834f06aa0a7c2bb855100e6065c067826700a2110c1e2885310160814101859f0ae20be432b8c38804f065c6128219004e110a0efc26f00f631d474d80010b0e00dc1aa834f032e014c037806b049a0a7c0ee901100ba09fc0678409052e00bc03c86d70daa36f43ac83a503be1484341820518990a5e60e8c3f18c2313c2b7878a83bf00bc1d285210a96081462441dd803a15dc2a885b10bce14fc1e481df0b410176126829700ba316c0ee802f20110a5e0cb8c3318c200b4221807904ce1b5c0678dbd1e3901760cb805d04ce033c20482190e9639cc3924219984a30fc01682191e35017602e8c25088630fa137c0370002001401a829704de014c63a807b0aa201cc1aa834f0b0e01bc0358f11053e04ac20f80790dae0b845ef8bdb17ae1b2c5f042e186a60d3c18e819305c230fc60d8bf50732104c04d87e111923cd449542e1874e0b8460e833b17e10e9e6278bf70677104c19d42e1869e0d4c17e86cb063a2fe4209892a852f014c5f2858700de01ac0148c41183e2fec3658c5084df388c002801d006a000463a807b0aa201cc1aa834f04de15dc2c3806b053e04ac48290110b62179c29f81df1d1909be71183e500f5043e016802f032e043c20f8c29084e1e7a126c1130b15037e04d80de83bf131c1a78353099618c43528f1f0be9070e1d28db51c41043e1f78548804f102440b40018022001403d807318ea00040ff81c3004d00ae08c86e8804f01642bb8047008a0124013801718ea154401b82dd021e00ac6028c0d022601e422186d70daa099c6de87591e361d2c204807d182500ae02482dd00b2011c013803718ea00ac36b86d51b7a1d643a58c690226077c1d28c2b18ee1024221826700f9077e023803718ea14842a7820518660a2c00b8551098216c429f87630bcd043e16e8059006e31d46058c2918b6044c01587210a9a1b546308c630eb216c429f85e918ca15c43b5844d17f1000603d8577002231d42a88355098e0d3c2658c4300020fa46f48dcd0b42370c320817d095d0006000811318d100060088005008e043c0248037000231746158c530a9e1c62000c10f002200140238045180a0124605854f004e01ec01b8c75099a131c00086d71b7a376c78d8e210812099c03e80cd0232113a0e1c5770022001402383e9049238d2087cc4300f600441ea8de70aee00140248c750aa20d541a7835305ba37342d0807f1b8501ee63a829700f60f5474c810f18e5046e09386e480f731cc14b807318ea065c0ef807b004e00bc01685870f721e4c06783a704fe346a03dc1df052e01ec08d84370b0e012421f8c5a82370a5c0ef807b006e046c2c38049008e316c170810708822fe208dc29703be01ec126803718ea06540cb811b1bca0e9c68d8c6d188215140e1411b987e046c02c8bf9020e) (ReplayFast.packedGroup 6 0x5e47d040898112205c5bb80898112078c0ee837d04ba0e5c7b78d9105060b342e585cf0d060bdc0288819854a16b62de829e83bb02240f180ff10320e5c0ee82c91ed60bbc7b786090c3209840c58c67042222ba0eec08901fe20641cb81e303ba173c3418bbb05ee16b46c841dd83c607f414181dd05de09843048619031e092412985791ae6373a40cc1e306960d341bd82ef1ede364408785ad98ea063c12442eb9eaa0e5a15fc3c31e560124140408998b60df41cb86af17be09740da8c5701122064518896d18822f8415285d30afe17747d88fe30f8636543818a2109ba32f409d82f305ee0d4c0f889f08113316c12e837d072e315c35b8bdf057e363400085bb0506072c0f8808904263122044cd2101110afe62d825d06fa0e5c62b81b50d5e1adc5ef80ff057e16b40e882cd1a5615fc10d801918d616f46cd828301960bac6ca4d2b97c2393a62bc1ef1eda2f722d6c9cb18822ed215fcbdf04ba03fc1ab8001006a16ec2df8283018e072c0f882bf0112315c2d640899b561ed404442bf9a42018c15f821a9a43065c12e829f00c20092687c57f0bcd33f6357839699e3140c35386a50bb21e7266dc5df1fc532fe30c85cb0d19315e2bc8c56980b187c0ab8c04997b02c40cd4c8585662ba2641c239047a089c6954c798ba63ec263bc6230db131d674980191b9e063c2bc825298e311dc3198605171131be526853e9887310c5bb4c6d86f213d47368fb0979f0bdc2a8818f04a52f161e285a08b5b16b45e7823b1789275e2f28e970b06275a635c011003207c414182810b9a032a620c3791881319e164831c98cb33c40838cbc98c7386c1ab4c618efa1e8a62bcc570b45317e2ba86a898bb386c729828498b72ba41598a2c98b3189436c4c5783e2154c1784c5580c2025c00980fc98a7140c0e180df0d4d314627983790a8605847364c4f86ee3dc2626c2e906ad312e09d81908f7714143be81b1089e05cc3dd4c4981fe36345ef8197000200d401285bb018e16fa620c25d053e36ac06985d3188209da623c063043531160318e5098870e4440b4c419afe3ec2614c38b185130fe1c48d8a830b19040c28320987b364461dc35105dd0876283838d0439303e32686a8902f213c6078bc1102e16ec2e7835d00022e546c6808516921c0438187550f7e0db42a183931752109c5fd89ca9873062c1764c3589b60672258c4b1033d30ce27e865898631854617c15105ed1d663ac82ee98571aac6e24c298bc2176c4f84c278d5618ec733868e984b184c0f582f698470ffc21a878b1e4130863498fe3183f09945264c1d880a17642dc4c1b8092032260bce9713ae160c1504c0f981e213a60ac1e905dd304e0f482f698230e2c2f082a10b061ee2607cbc101fe1e7c40b8bb50b1617142e5838b011627c25dfca99086e2e8210ec21d177e1ee2606c2090431302e0a682ee98130d740424b97810a2e5a258c4b10d35301e5fd81c08f2b1e543e447078e0e29821f2c34b06a20f92602ce6d0a99300e2a68f4b034d300625e84c908692fa60a882cb17d12ffe0c680590381280e0e88a0297fb3ec46ea827697f705dc1764bf997ae070253cc5e514f12fde130835697eb07c430982f08e0f2a6c383897c91e713d44794bf3884e1e525f8c1731db12fbe0308096977b18ec5de4bed83e2184c17b4be982da3dd23bec0f70ef92f9e0f1824a97cb03fc0e04be386ea06a25f0c0f91d892f7e0ca82cb1b152ee607a8bb897bb07bc0a682f697b734cc68482fd1a812f665ed8bd9145d2f6e19c832d16952cee0428b3a97b30cbc5064bd782ea0bb2428c4e510a12f4e6c181a8979316c41414bc386a20ba4140477d81e2009210ec21d0efa01a402c4bc1856a2ba25dfccdb0efa01b40d84bbd8a061a925ddc35105e12ee6077802497130b342fa4b0f85e20bcc02581f8915f22bc29f4ab3859a18146ff4a7987163722526c4050b71280e165802493e3362c6ce82cd0a7d1e76325879c93af0a844eb82a493df098c15443f5898213341fa843293c33674690835693bf0dac1b3899e93b3011c72e49d780d2086a4b0c2cd06ad23ce06c81a8834b05840d248eb810a2e2246bc52f0a56195a46ac75905e9234e0428a2090a701241e14851875610b2427c2bb1531205e15a879f15d2078c39047b98a0e0e3435447a18bc214fa3cfc2bd14591e76322853e8f3711cc249479784c23c523cac6d107251e4e27981a88f23117470a478b88ba3b3a3c0c5db1e291db61c283568ed7058427981a68ecb054424c4763875612623aec2c91ed51d661a882868e9718d431f853e8e63078c129472589fa113a390c25d05051c6e3408dfc87d70ffc1f5471989d6363a0d0c2b503411c4e1c38b0e8dd311e47df46e581063f1236fc0451d0d0b1e0e482c687fb0e6c1fe46d586c615c22a6c4f50a99150e1b98542888713e4221433b89f20cea0e1c503038504c627081308067019401944678af6119a32fc5771d1d107e6a3865f0cc63512176c505083d014e2ae8052806f0bb401b46cb809e3baa1f9c3f31dbd196603887908b4f013c730458f8702382c76686a48b1b0de46c087bf09ea15340d3861f02ae12ba2c5c38b0bc208346d5457189ba3fca2b4c4dd0726364c7f945679bba3a6414045558a3a11aa2a7c2951f6115361bc869a8a93054430d82f28a8b)))) (q (q (q (ReplayFast.packedGroup 6 0x74c2588c41041608340e583f1004a0d5c1698dfd1c3d12c61b0899f139a0dcc162832b0c4a0b9439b873d0f7e1b3c2584b6786fa3aca5afce871395273e390868d0d22079c2f68e8a8d2f174c34b416782ce2ed2475c35918e9059e57481671d7609b44e788eb16be23cc387870301121aec0878b9516ee2c741ac808496bf273c479870f0e0602245af8b95010a0d8458e4b5f939e23cc387870301122d7c6108b1c96bf036427486d917662e8430f86250c460ffc5a48ba90e8a0dec1a98fb291d73aec4e54167977e09b475d8ae9139e059c15a8361135a23cc3878703010a30845af8ec716cd059e4e786b7021e00ac0b3816b86c2308447541678e02360447989ca800f05ac00381669d9b139c23884469d8f18346ca4ec58e0630823d1c1750f453afe320867c9d7706d45e08b768057139c0154eb38d6e0e5a173c14505cd39960f280c70511312601e80ca84db312413681db1cc909b61368e6498eb0db454ec3350725294e3a987bf1ee109b61368a9d0112294c1b089e718920df463a8a61036a1cec4be86b7153615c6312857098eb2a747438c749d430ca41978b1e96970cd45a54e159b021efc13b8fb101a63852136c26d1cc93a762748e9c9c2b174c1544d8382ea01622b8c37306560b1427a854d0db21d3c3e280d304aa1d047bf829e84db36f41b18ea10d5e31241be81b504da272c5ca8bb50ae23a1c70a870084db022458e81b506c61adc357837d13962ed45d9837909ea3a1c5a48e150e9e1c0413684370002272c5a48ba118a2360a754c5e90ca53a8639d8c48860f1cfc3a4830704aa07fc14f4e9d8b92182c3454c0f870e303a691c4e91c0a1a3c2e185c91a453a6e306868a9d1f15d41914e8b89ce1872743c38304123a1c38a87c70a9a3ec430f85d31f713a1e1bc84f504ee069c06981571d0b3a1414b4bbd870e2ef2742c3510a89397616785449cab09a43a447b786e618b43db8542861f18ec1874dc984260a7a6e0c2cf06ad368e2f28f9a99b7063c09c4ccd86f60e5a665cd810f7e300c1a88bfc98d705f4082849c988705f427e8e7e8c231844301870698430d8426d8145033930561b3839293af0df44eb4bfd86f22ff24ebc25d13ad1dae1b8876a93af275c2f28daa98170e246ea4bcf8e060672185c16109e60c2c7be81a68e770df41cb42e78e760b9a5dfc08916392a26308853e95030a1414180471e1120de0108017019520ce11a823319511e86023804505dd1e2e312862d17551c7663587528e0f176c3d045ad878a11aa1f2cdfd07c902260448c42878334ac349404b85e6012c178408999b602240edc6af1b89022666d837d1b8202241648545041206340c5817d063e3fc467d82f2811303fc0448cdb1b820df40da83970d6e076c3418c13078216b42dd80011b3a1c1c1a882cb1c411c1e66d8dc106fa06d41cb86b703b61a0c60983c10b7600046ce82f306ae063c0a48263004a2f8410582a304a215f41e485a08b5b16ec000837d1b92305472e89610b590f060f58bce83b72ed473d8cdb0112076c0548da3006a13a46ce86930c320f0438e827283b7336c0ed84e90e0e074438ec3510d2618643048dfd05420834610470789d21a4c30c8e7b19b6022407f82730e0e0f0627483ff0f160f046d84707982a03240cb835684e707a460541db9cf6087c66d808905ae03fc06680351b3a09cc41b883312fa298454d8a810e0e2a2431284dd0f861b6438180d301ae035465e813f02861b1c38e81db177e0d441658e21054a07a46098e5519952efe07f8089019a00d46ce8cdb1c5a3a12139c0ff0112033473d8cdb1d0e33341398b4913962efc6f287009d0f2d244e58bbf084f0dcc21387009d0b336c044897d14c22a6c54087070c4a13743e186d90e06034c65e813b05e615843048fe31bfa3822741c4f506f2069a73dc61b09ce1a4a73cc379084d09de1bc82769ce707e402082ee93df15ec4f78024994708b46514e6d8a0e03ec17683ff0bca3a5c734c44f08ba3af2733c5570aa60bda732c84f16ed39862e980d30545397e75582a29cb314e429986569c87160c32b4e3f8f2a1a7271cc2631d0938ce0e781cd054138be20287449c533ec41bc84f51ebd07e6177856103f138865f0829f1d0a3ea270fcc1f0a7d38565a48bb51bca272a704c20d054537f62ee85e30a7d37266e48dfc9bff11c427283ab092537963df8c790d020dc46c087bf04ee0c0c0698de50e9137f61be8e5d182a0a926f2c2550549377e0c1817f0049375607d82ed1b6a01b414f4c0d85923032181c37309ea153418181a69ba306d44e54dc9808a011c17b4c1586a2098c0648045182937060448dbd945a0ae454c4db5854a0a7c2bf821a97d7183c5f54da3815e02c45404d8f871a141c35484ad00b1360e0168ba89aff1c0c7e847798ef212826a3c479099d351622784051ed106161c28184913322640124c0389ea0de46c087bf180535061c38faa8ac30bbc2b082f2835b06b4764476d85921db2695c2f10aba2c3a690c24b04a6018c6e74cdb811231266248ae898eb06d44be4c6b8f7e1532609c14d1825317e0248e5c98b719347894c578c4e11bc0b084a48e270b243894c49855e2a624e7c37506ee273a518c57318bd28866c9839293e3189c237831989e60c62457c5d919b5205e72980111c8d1e7e3cf8b7683bb) (ReplayFast.packedGroup 6 0x3dc27fcc35915393fde275850e9feb0d840ce472b80d21caa7adc37705c1315e2798c56997b137465e41a586e206923c0c2650f0138e60798e38983f177460f4e3386aa3d6c00041df9c66077a3a7c3730e9d28861ae8a208e7b065439e4ff386e20de455e4f7789da3ddc2874cb786da0da41b38abc995f32bc1eb8cb69fab0bc424882ee9fa70d8c0cf4fc589da13bc4b94a219442067a664c149199104ce09981909f7f13b427784eb13913b9e06c8ee6921713b427788d09183242c4604be381b22f8a644c1070206042c6444c87822604446434fb380320044064470d8e1a14427d5ca5b18a229ba7d4c4ef0e021c0c6c087850352042c2884c6f83a231ba7d0c049077d214e215885298df0d441668c6e9e073c0c7cd81131921235646a83bc9f373c0c6714f978a560f4a25fc4c9097e125a7c0c36303390b7616e85109eef3ddc3c14f7f855e29da7bec4ed1f3d1e8e1c287a29ed30d2c1784f679b860e9432c4233844208cc64e4f3583963cd27b2c7d105561f4a7b0c36d0e35085e03482169ebf0de44fe4f5387b635323b6c1930ed915a61b185689e930d740cf4f35839e0a0a784c4d509a62b524bbc9771e120af479a4f099e1222f277fc5bb0001332623c8efe842f085c6648f1298cf05f46334d0d9bba0eec360855f05ed329e6538239047632da653cca7047a350a654c5530aae0bc2650c6250c5a2dca64fcb650162250a64dcfdd14ed235602788d499073f8c34942e189da0b82114cc83193e08a411d8c9a993f320c65082251951325e6868c9f0442325a686c233044e34327a3c35d20093d061a582f49e7b3cf445f4f2d83963cb279ec6d51191030e06180249e770b241c3831c9e7315747a24eff85963bfa79bc489088d36ee6dd82a2921724043b5890a95832b0404289029e6b22fc15b89769de301a477840138026004407e4f338ede120a798cb630daa29d2796c1cd04913cae38186d49de3140c6e18cc9070e1aa2772c55b0775214e2ad885292e33b947788971065e258a322c3870c8a2732794c1611e453c9e0328041012d1c3638681a69e4713bc7e981a697a70dac5e94f1d816e2322776c2c91dd93c6e52d8fdd124d3c660d581909e2305340a4877c91ab012402688d49e1f0d4417a4f0b829205345f0406780ce01a46334f098576257a781c107021632c277cc06700c20642779c4ef06d6033a4bbc97712c93bc619c832d134525de4bb82b9118d3bae08f81a89dcf0dd480e4ee592ca26c4198899686df0dbc7b34ee389de0dac7ea4ee189d61282565ca7512820abc5654bfd8f7e360412e838317f93216048859519093b7e25e85f49dbb3084544ce890ed5180e3018a889db3113c26784731bf93a6e2738e9a9dab070c6914ebb89ce38443474ea188c21642173c5f905cd3a2e10480ed053d39760bc8213064538fe2a885590ced321610882508f3f0e041cb431584123b6c14b4135862a04d201bc0370f3e3714642401b803e006c07e4e3786660cdc5bc4e218b96182c3464135826a37420f4c1e9011a09226e8c5f105a90c2e1b8830a99fb05bc72e48f38c2a3c5a3dbc1610f6d1e7e5da8089163a33f4479879e9b7b0d842b848f39b7a043c5ca8361010a1c046c088f304ba0df439b8dd091e72ba41bb88f31ba1387e1bb88f29bab140473f4dbd99fa36f2665c3831995355e1bd8eb29a430b141734cfd843e00da632c4fd0b19310623b84ce8cd3187c3344c0584ae0d7c3624b678a5615746904b3b8b5a1c92136c38304120de427a8545180a0c7a01bcb3b01fe0704136803714f22d9a469c1e511a52efe300868e972f157c30e4b6797822cec5bb42e786c20b9c6104b5f870e140c50685d90d512d2e2e285cb0f392cee01b8b11870233f2585c0a905012836281853f0f3a177c354496d8c9a39fa469c0c7050117ce1c086b3072d00de01b8bb482cf17cc23c82d4806f09b40b3825d011200dc5028361161625b45888a1515ee234c38087030eaa1cdc1c18a0d162b0ca460a4b11961625b41368089140a0d8412e837d15ee234c39b870096170e24136825d17ae375257bc5cf15023652258c6250e3900de258803717c9273e4e78b011d422bda4e7c9cf1d422d2a4e7cb7906562cba4e6c2d1063d26ee10483831881267e25d8ed48f1708241c18daa89370db471f430799ce041c65a416b99aa043465a40378326059c1c4826d04ba0d5c16180370962022435d810f139e172c5eb80fb1b8e0a7c2de85f10bda0bb43478157031a139c70b8c6502d61e2c57b403782ce0e240c984b104da09746ce80371b360a042e285cb03ca03ec6e3829f133e38da01bc08903260e2412e835701fe2f5c1618d9d01f60a7c10680370b9e17142e580530a7e18042f985f105da055c0c68e170316094c33c859f0d0e3a6424d816b15ee2c545888b17161618b46ab416b8d020d840b587010f7e2d241b983070a860ca45b7403784ba0e2414f819306ae1c840f28243048200dc6ca80cb003e0b542f8867a806f3cc401b81350321267e710873d85a60d5a367c01f002a032a258c16704da06d45b3837d01122d7c58e825d06c212c436787370e022e5c2b88b3a8e6f36043df8bfc8d9f0d844cf89cd13760dcc162832b0c4a021438087bf0e7e1a6418485d303fe36aa258c25d1b4e173c6ca8d9b0e4217dc05480c7017e)) (q (ReplayFast.packedGroup 6 0x9d60c78f2c84d31efc3a4828f0d390326138837f01920df43fd87f90ffa095c1af837b0ffe0aac3fb8365058a0e0440386811d621f2c0de88010e123f7a064c27106fa0e04064884310c20aac4108eb1055e1fca064c271037213d41bd838106ca14dc29e81cb019209d432981bd0e9e1f543ed8e1f0fde09a43e847db858a1a043878715180a1f1c41f84d9106909d627a81b9019209c41bd874f04ea1f5641582af0fb51d3e41382af0fa909d60dc868104e20d9416282750e1e387c3e88fff0e9e1f8a13ac27106ca30147ff8274819309c41be80210d020dec1b280170046072c412884710961f4c1af82c510be3ffc42a8155019210dc05781451061217e1bd837d10960e0429b853d0396194c134885e85270a541498cdc90631c0472a8cc48e9f0b141af868104ae1d243808c2084eb09c41be838106fe210c41387f9104a20c461087011b02387c0dc87d084d318941af832b0e9e09a468a427184e2073c00e81d106ae001400b802102460322138cd9d1e5a09c440481b90dee1f42138cf2d002e008440d827504e206e40644271839a072c1388d0b044a331a6cec0011b39425e075829e9dff073c0e88f351dfe0d5a84ac5cf1e693c0615d88389d6302447964d218b3e19ea41bc017004203240878836998311bc2434c9982fa127264ac60d1b0d323e35a84e31d61321e35d86909787193474b46f7857220e21f8c79d0ded0d4e324907885d30ca4690421b8c363c02086c20919d503ce6448c87191e0434660405181e638cc1be825d06a6014410d82ee81e70df412e8d9d1b1603cc174837d072e0144079827f0d060bda174c28303e2011c1f240f39b1a0df46c5825d1b220a040f782e9140603cc6da42e984ba0a041be8d9b0aba25846ce8dfd1c9e01a4376405184ba0df40288bc31c660d5a028c37d04ba014414182e906ae086e1f8806b00e20a7a028c5bb000236341be825d212a14ac2e68051053e325410d81b92125325684a8551031e1cc2419c833192a08ec11c8c98992b20cc689823d192920ce1188832a12b0df42dd80011b16367402283e4a127006400880caa123190418a411f823e069a847c7651bba30c2623c241188d42360a89002a11713740588a209e2b099478a508988c23b3a843c41d0d494216275906ea1071924321853ea103135c1f7507f89de2f8a83ec6390c02037c83c507b84ba41ea6e3c25d1b8e41ee14f8d9b19a20a02734c3ff1cd1038607085d4a06f0d7481b9026a0f313fc3504e9b88c63ac2375c4e309ee147c74d860d20063d5c02686eaa0ef118c69a50758d5a1a3a839c4fb09c61a9420e86a6890f136c0a2848681bf177c06f507184f60d5a5dfc5750be214fa593c68f097613043528d9d00f114865df8e210d22171429f441d8af6107434841018c76148202ac5b1164d00a602a802902010bee09782fb058e1bec0b4506f89a6143a836c4f520d70de46c087bf04ee1a7406985d308851c36277870c8caf17a433686569ddb140c20285d9089d194632b8eed0ca1374e27f86390d413726021806507ce0f4c712802d077d07ee02081fa9aa7010c1de47a58ad61e92122c579048a311a093c1270199335e1b5835d09ae3ea40cf47a1850a0a0c04e8dd280cf0e0c12e82c91b1a2f7c0cb8e330f4200940338dc8972f19bc2d240c3817a030a429c853172e1a4a668c55d0b79105e1f88004882b17a44e644138c8a1c1a208c413082a334c2088cd0882b105420b8d4c8827357466b84131aa541a623283f6a0cf30844bd506586820e4a831c13b1af14186368905f86ba403a82ec6231f3d416e1648c02a0b31d4c80250578c3e1c6282ac6bb1c3112d626b83ef096a409a829cdb707dd414677182951eed413e27d86a0a04f0d74813504d8d6e043a825c37b1e2541262768e269c171abc7054d7f8d6e080a3d9cd7f0f09088611087b2a08f13bc7ee42338466346a685cd0b044e32521b9c3730e3538a60698e28a08b0de47bb5043827602a40cd50419fae308281fc6ab17791d9e3b387889ee712d41c9448798423dcc243503d859231d2529c36d14a531d630782f28cd317dc3344a5386b2294c63a503b8d7600da185c2c50656189c185503989ce125281bcd93033940d6164837b063940ce0f182f6a0630ddc7bb4f7d86da0b82713c4570a211d9630a87649b57187c7be41fb848e07ea69ac4e309f61ab428f4221846a088469a47a986fa389a376c37d1b5503863d486ed01c140be0c68d06a05b19b4068502b89fe133a814c4ef06e21c32362c1c703921b1220cc0b10831409e1b68392875312041d450258a5614cc2e84101820201da78bc61b1e2d408e811896e9ef712547bd8496a04716244e850218b0239f280fc45717312c9e2be853e85ff08ac17f4af595ea2c9c57d832b16ad406e2bb8250a0332a7c57682ad16f5018e03180410482025a80ac55f2005404e47c88e5056e24fa808c4d307dd3e9e2718fa6a01f0cbc60a4de187fe378240ac04d00860642406c811102a0ca44064ce799aa040c67347958f2a3e7a806c4ef0a2237ec2a6500b8986147a804d009128e114c4a4500988b2115c5bf500789da0b72337c66f0aa219c4346500389be361a78bc2c91e2d0f9616683e4a003183c3494ed58d563b527ffc6b700551a8e1c586a29e2b170c78a4ffd8b92185c3494ffb86f2) (ReplayFast.packedGroup 6 0x10661cc839b1812137420c476391721f942318d9d0d6a1ae427a83c5114e223c459876303311f963f2889a9b3b138c74d47e589c63a6c1e286b51b3a13d4340839d0736137439a87c303761fc47fd87e49b3f06ec3f54d9d89c63a6c35c868109ea0e741cd84dd09721c04604888e9ae704ec3bdc09303211c5e1ce816109461dec38b876a8633189c1b881610631352e1c38022984f183c6134d458b02372269cc2c90ac21d2c78941b191aa06c265dc089127908ae6a58cbb045634e269dc38304120a84691c35104d9153e6c087bf0a9d34566638b9f9b6e1fda3bcc4db0ef20d7427b84f509c6117c1ff906b0e02067c054813107d616ec2e18001099e11dc1e680c88ef31d8c27a84db06ba41ac38087531842067c0ce905f163202a409d8b4702621a0c7c7476389ea11bc3afc6230ef23fea0ccc6ad03321d7c5d2419986ba0dac35681bb0ebe256c15a8aef173e40143a987551b021c0c0d480d3088617742f1853f1b2a2a84057819902761d8c24c8eb91d860ecc2398d72973f0cd41978b231e2e2d3a3afc1bb06ba0dac8358b9f0e0206a40d380d302ae1d7c221810b0206066409d81911be6395c7748ce89a17188c250475f929a254c3af8a531e2e24825cfc36d1b021c543a987c720be23ac7b88b4716323c5c5cf4cf18b860322677c4e30d2533761c18fba938713b427789c2998f13548244293870213a41494cc58696367a64ac5750ce21682425c5590b66032200bc017109520c600b88308527005c149453b802e14ea329c0170ca51c2600b87089057005c41547d1802e1f421f8c01707e1037e00b80de9907005c8414055802e015220ec0170839148600b852098c3005c83e4023802e008a033c01700cd1e8600b87a08187005c0614413802e104a629c01720410f9600b83e4987f005c6414c19802e3c42602c0171e152fc600b8eba97cb005c76a4be1802e3b62301c0170c052d2e00b8b4a977f005c6ef4bb9802e2fc23f9c0170fe52d7e00b8b5e96cf005c69147ff802e1ffa506c0171bf91c1e00b87068c23005c30848af802e22ba3ddc0170f751ff600b87fc93e3005c62949ef802e31823e9c0170fa525b600b8be08efb005c3be48d5802e2ee23cec0170f3901e600b80788e97005c3a5458f802e163a45bc0171831226600b8dca911b005c7f1487d802e3e4a430c0171ef1206e00b8e7c8a7f005c7084275802e3802064c0170a7d009601280178192223413a82b7002d09d640d886104e90326064886184ce005a263c34f098e1a9a42dc7bf1b0213d442d81a690bf36043df8e8310b73e242a6448f83ce1c8208ec48f0772047242ac20b01f20a8a425c6b71a450c5e274869286230c5c1888356908f04b402d86bc8d87016c04d86c290870b3c7da483f80e2112a41cc02d0cb120de31a82d1064120d62398de084f309e41894831832a3e4c719421387063fa4109482b9bbe0bb2109c25d053e084c4158f93032a3702415c38304ba38cc6f58dc6904f0cd40d74825828a40da406c4ff101920862e986b28f9b0dc43e6481d89da4172408c193187d0ea601c83a8901b05f44b6480b87063a2a37bc4df0ded07460e88bbe9013139c64a480786f633aa401c4df1ead20062748ffc82031ac408041fb8aae07ea3cbc5c70f2d1ffe2c189ee8ffb13f46a247fb9dca23523f9c38714191fa62a88b668fa70e1c67847d188c200b40cb8195079e030c01283b51c451c2627f8df91e2a420a359c3ff08c21c92329c4ff0a770e04149453785a217d2155c459143d0a4e35790871c150a46355802a84e3144c6fd8ffa839f285c15d89e8839b0e0435982a6839730c43658764835f3dcc2874119859e05bc72d40238d5a41ca010c5cf1ec5005e41c853b0a6e07340e781d10396005c0108f35050216ec000802305560d5c2f3839504e20a4408c81ae85230a4c67782911a7509c60dc87d28047073c0e8838106ad008600b8839039e072c446828105560084091885b05623cb440d40218fa60ad43f44017802e223441c81cd0dda11343d44017802e20e200ec38b06ad005e1388653002e073c0e68383053e072c08c8280802f0e440e881cb0fa2005c197801d1d62207430782f0802f42540e781cb16161c240dd8016803b3ac44064017802e0074011802114421fbc26b88988fa33ac44084271872209c2329c2bd0fd20d7432988031f3222dc0e687f30fa20e0c196887c8fa31f4480247f3839a073c150829f0ba638a22a7c54f04ed1ede16287b68fdf137451042ab85563bfc07f87f3072a20dc3f747f38fe60e243fd47f38fe62f923fdc88d056a216a0d7c01d004206bc07e47f989b6051419a90368fef0d8404247f381fe1fdc41b87f28fef03fc35c8271802e00843f98271212a032a3f9c1cf03961fbc14082708fdf073c0e5828101911f8e1ae84dd03391f6e1c686391c2e1f5622687b88fa31d4c6c087bf0f951c261b383690e12194c42547cd82c227c23a7c35d0e9d1f2e13b8e611f611d3e27784d7072628843a98757015236043a881a90a22034c228812a8e130dac1b387fe8def13dc28f469d8352034c0954653839a073c1c490968a7b13b434e437f878a11f2155c0ff019209c2147c71d204d09d60648eb104e3223478087e8819307440e580c905de09d4138837d03720a3c37b8f64851f202c40482af0f99))) (q (q (ReplayFast.packedGroup 6 0x22c42fb84d707320e7473484830ee61dbc368870b0f0a417c0cf88b109d6229c4588513022206641ef838d036605dc3ee8c5b0fad09be1ef81990fb609bc30f82911162229c2ff88a084df0664355826e84eb06cc3f5419980ae201203bc057036a201202bc07700ae11c4273819907be13fc2428fed0d1e181c02a907906a609d2242c4e70d21066676c88b9090a0dac03b8057033214942938d810ea62a74807880d0bf5149e45884ef09ae1494293851108a201dc27f836b00ae11c427385150352055c0698e7f0d3e190c32686610c5e2a72330c47109ce22c426b85fb20be18be3aa8703033a04ec24b86170ff917ee273821b10c9149e1b5805708fe01dc24f88b109ae003400480030f061e143c78d810e061b4428a819d153a403c67f81468a4b1aac459448580ee015c27383df0ca6223a1efced9117106662738ed906ba0d840cc86af043621ba0ccc4e70436219a02bc8b109ae066402b83431bbd066645884d7068e377a02bc8b109ae13bc28787850e06067409d819f0f1e1b447918157203a149c03b81a3033217ec0e0862f0d5622cc02b8885201e2a7443b886b070e316a02bc8b109de135c02b87e5111d015e45884ef09ae143c3c2876f073a0e6424185f7090a1c0c0ce813b00ae0ce419888671f1e21ca02bc1a30332070407f888f116213bc26b850f0f0a1dbc1ce8399090619942fb84850e06067409d878f0da21e243a68077093e00340048003201e05a437e86db00ae0f7c29288751f1e21a2292c7850e061e0c6c085248c5f22c426b850f0f0a1dbc76c8399073a225445287e5090a120c43785f71f1e220419688230bfb02440c845fb9db21abc0dc81030fe9149e45884d71902377a292c1a3116206641c885151af207040ab8d728a47157c1dd407780ee22c476c84d71bbe19842fe847f1162135c6ef834309de143c3c28703033a04ec0cf83471e46055c3c18775203a01dc76c8527001a000c1ce85250a461c5c770861f0c5e1ec437987ad028e17ec38288bb10fe3b7c44887e50666040c191881f0fe2083c108877b07a51c163068c7a8bfb22c426b8ddf068613bc28787850e0606743b787830eea01dc76c8527073a149438287171dc218bc3d886f30f5a17f461088a5114640fc43b45fd9162135c2938399001a000c1ce8523028e17f424147059db2198645588a90d56320203bc8b109de135c1cc839d00ee377c28783430f0a1e3c381876f0da2067409d8661101e21143828889113a403c241881310f1211645884d71bbe0d0c277850f0f0a1c0c0ce813b068e3c8c0ab878f0da21dbc3c18775073a1c5c770861f108a221443b8a9d070e3c4c43548459162135c1cc839d1b7239a4241887310ce204e2fb8f8e901f22c476c88951b8e22aa330c8b109de01dc26b8ddf19020d1c79181570a1e1e0c3ba8ed9073a1abc45587171dc2187c76c88a5110239a4825886e80ef22c427784d7108a01dc4448dfb0fc901de422847f116213bc26b839d0e2e3fdc6ef87830f0a1e1c3c7834706861dd438186cd0da24074770819d033e203c4398393153a198419c866310ca040c40980770c361f740488bd4901f211445884d71bbe0d1c1a18ff70f1e1b443c28703033a0e743c187751dc23c8c0cf901d08fe3c5c4078a9d111d203e054861f02ae034c1a18347001a000c433814707261bcc19c866302061b5c191880f00ae1f5c048820f17a237a4095484589ce22c42778ed909ae218c38b8ddf1dbe22044228f1710dd218e76c8862908b0d844228efe90c714ec455484586f622c42778ed909ae377c2878fdd068e3b7c3c18785108a4074455870301a6036473e819f10c60b44054907b1c9d3bfe4588ed909ae377c76f81b90fe93b7e3578c809db322c426b839d07361a042768d168e4b3ec413b8e830a9a174c06981570c3e1c9276ac4e70a7e1a2a436cc611dbe037a3b8c2d108b51c1644e886d090b22c461081450e0a1dc42424ebb8c7a18cc0644eb188c23a8a745c13b101131962388c649cfb13cc1ce8d810eea069c7a584a09cd30e742434b8989ce1a3a3c8c35d02c213cc08f44c787fe1e42173c477171109d62638275099e16cc34842c5858a0cac1734e618b961a4a6ffc53f1bfd1ebe1d983b501be1ebc4f78e690f7119ae272866a9cab023467e80830049117622e88509c5318e43eac7d500b1388e22985109c2340242884725898a1c92700c69f083912161cc839d09a612126fec5cf1b3537ee197833510f23c5c4364df9856a21726efc39d073613bc68b4dcb871a385a458c1991161371e4528db989d60e641ce84d320de17fc3f287850cc23cca3f2c39d0736143c3f28783068612e23d7c7af1bc1225e2fb8d948fcb0e741cd81af068e345a3d7c4750ef91de628182928a77140c29d46c980ca3e5c71245ff873a3b846dc90848077080401d4199837a223c0cc87e4883313dc73f41998832226c19d845f09c2225c2ff847f0cd6229c27981988cd70ffc3a28471032e06541e78899004a0ed424a45ff912e228469a8779117101de293800d0012000c29181470de61b2436b87af00ee17fc19c866a9b3f186c6ca4d9d8092362244bc8b30d6a106419d889a8ec70efc40144198ec6225c6cf8455083133fe67f8168869f0d3c01145f98716008a243c5f9090d1d8e3b187e5836e20123b1d0770ec5) (ReplayFast.packedGroup 6 0x5f432681658faa0702003c50900be1aec2359009093e07040d18bfb02ee1f5410e869f0a26341c6af8d310f1215bc3a68165110a34fc00386ff0e52081c752807507c1059657a8d3e80bf4024284846b1aca142423581c117f605dc02f83a50c823fac1c2807f18d6113407886e908ee0f343dd83510f5e079404682871d26064202fd0090a1211ac0e0805f02ee38a45fd81a309ae33dc0c786c1196234fc6a6822d0c3e19c41ed8164845b341c24f8d631b860c0469880070e4e0bfa0b2c2dd16b20ad4569405f97f604ec02f83a50c820e146358f19089a1ba404687ba80bf04ec0bb8bfb1a0e04b402f866d0ce234fc0c88d611ab631143a18d3080bf05dc6838bfb0346127c6b188691cd60f346e184771a621ebc02f83050d26059433986ff1ab634fc394822d1ce90b762768dad05b9164e2c986730f5e1a4a42ec85d017e0092442cd3105fa34fa440c929074224aa43fc2610509007612e801c90f30dac7fc4227994a089c694487788d640246b240cf89de033a1edc3db1ab521d63d7828890e70ad457643278f560c9a437c45716c121ae1b6878317e61e3a434c4bd1e090c9e16483268b9b3df47ad89028b8f17342e380c890bb2174012423f847e08aa081c10b02063352433c60f1b29046e217811b086521963be8479088d16662c98599019106c61c481b090c711dc25748519baa2144706485d9c8238ea428c5cb0b8a3aea423c4770be9211615a8ad6907736043df8eab0f95208e15e896e903f05f4783481383c6020c7e34811856a2bba0bdc359162905c60bd8170901f13542698b8a900b0f1480447f58b9618723f8c2b513110dbe198836e849b11c4272824c8fd7114c707417182e200921cdc571021e0b8c4a987ad0fd61cec26b850907363efc28887831b02271c83f8ae28fd70b8c2b8879e8f5b06d4171457185c61ae45d4857105c6254c35784d7036a2a4c5d889c70f5a3f4234bc61f0d2e0a8a2b8c2e30d6e1abc35c8953072a1fac12e8051036a1fc458b89c5175a2eac1b087370ae21c045a287f713762bdc5c747f180a2097435b86af0d721fc43fa85cf1b2a2bdc3c5829719fa3ba472e87a08feb135c7df839b0a221e0c3c287030fea332c4c88d1513711fd65c987f716351fc64e38bb116322ebc6de8b468fd70b8c35c8953036a2ea44e384d71dce2b8a3eecc3b1eda0bda3d8c1e31b220a243418bba8e2f307c29f470599a6040c671439b87362ea2317c2091399109e62f8eee85c72dc438b89c70c5e0b8c4a987dd17621ec45d7906d0ea623ac58c842720be2d1c03387048fcb1d2c33c47dd88be34d23d8c62f05c61dce35a833a8ecf08544f0462f8ece0b8c4a987730bf22ec45c8836d0c5e2ebc8458705066a0cbc58c8067168d18be2fc8bb109c61ad460487011b0206dc4e3827701a618bc38285210bc638223b3c71713561dcc4a982e30e0a2d7412e85f916ea18bc3b389bb165a328436c854d01a61f0c3818cbd0fee04ec57f81e305ee0a0c17786190c120d2c40c47678c5e17e45ba84e30d6a3e9c2908aff0bc6083415180d304ee1c3c38187f68e2f06dc17146f39c4201e220dc4d5074214343b3841a8d471e5c06446299b6e331a294c0790d45085e16488110f4605d41c2821704310b8e1718ba88607140c1c68193068e378406380bf08ea2ee44f742e392a61f745b887170f62064c171845108b20e6c5c183ff0a0a13a42e78d9510a23b2417686f285c7135c5d884ed084e14443c2870318123d245c880a91bf907664b682a483af0d7c3df8fb10ada36043148e790606056417181d703b214a23eec9530ee62dc438b8a790f611c5e26b87168dfb05a4007c6fd001d1f5e355826e8f630aec54947af8b961714064475d8c1e1d723d6c3791f511c7638e905e8e0b1c14549462f8c5e2dc23b9c6f312a51dbe51582b915251c5e1cc89c68e170c4c2f88e428e0b0aec5b846f395c60ad45b846ef86c2067a36dd07f1b021e0c27784d51c4d1b4e72a8ff0861f05d4187863b16711b1e24c85071bc211d441a838d0f5d17ae0c589ee8a5317ac29446c388b23f6235fc193059205d41c287a317ee306469c46bd97c63a247ef423f847e328a330c0b1015e29fa328c4ef0da641fa317c2bd14550eb61d68eee8007000c42345ff80061b0a007c003001d17ee00186bc8a53000c29445eb80061b1a293c0030d7d14960988f8b1bad045613b86ef0229128e0888cc28907347c23a896c88fb35747728d4c884f0ad457143df8ba6126a1cec9610ca10e6e22b8b908733335c08181111de50b46168907086871aac7108342868f13a46ca83ff0b9e133c2f58c011d9e37bc2af8de3002a11f21a1c6a50c6227c213ac10f1dae3652137c1c30a4106660f882f082c70de43408d810f7e0c0c3a44077859209b202bc4dd06f21fbc2138f48801b187c0ab904a8007000c13788b2800701dc00183df0332003444d8e6d1b2a2174156883a801b066403b88b1001a13ac45381b317f637e43f5400d833222c426b850f0f0a1c0c6048274801302a451040038bee22c426b839d0732149428787850ede120c1cd8d1706861c0c0ce878f0da21e0c3ba834700ae0034004800300ee417c54e81470de21be40b184a30a4d01de03b888e8a4b01dc44788b109d61494293c8a103320f7c1c68193114e3b3470b452586ba)) (q (ReplayFast.packedGroup 6 0x37240c682dc867b03cc063885d09d20bfa13ec27d09fa001c1ca823f079a0cf44cf8d1f089e101c62484ad0f62105434187af099b191c29b441585121a4c0f38063082a1872256cd1f079e0f346e184ad05a713f42278407099a1fa42d087fd0496223c83882d3004912b61e783cd09fa155c1448285095a07941a88cdb1c810cf61e783cd201209f427e8007072a087c11f83910dbe16e4054803d1c8a063c26b80cb04be38f46f586e31a360a0c34180550aa2395c6ad8d3f067a33da371c1fb03ce3d0c72b85130f0a1c0c0cf8361164116e6003823f0b720a2414281e700c60d4413080c90c8a1dfa36fc3951c9616e42ab803d0b7e06340658e49095e097c0f181668aaf00d42ab45b98b621abc2f3455785120a140f181e503ce39043a68fbc84fb0f1407984fd047e09f422783cd0dbe1b8c233c2510b72092213ec4fd047e001c2ab80f3072a370c0be8789032209f423380450e3e37c23c4c17d032201147498e49003e078c0aa455784a209242ab8efa886b39043d04305899611e47208166847f001c432873b047d0bae6cd8435050508fe432878905d60f1411f42eb8f1221940038397069a14240da8e21021e07342cf859508d6402429082eb102e0a142e286891d7619e2175c5211c42267c29a8055060a0bac0fd83068f13001c432810f072e0d3428481b5199a127c33e867f0f8218f430787af15020a1410f83c52126205c23590091b9e1e24256818f1ab634fc6988d070f4a33da3c4c0f304a2424c7284227844e08e43fa423f8f1218f45cb422f89961d32115c22b047e32b41178d2c912b0414114489180d20184128488f83ca092a39ec73d019122260da8006910b36043c1878c819f135c4b786511ebe033a440c2291e4e0882436c3cf10b91c7e0ca871e90cb1adc003485183c62eec6c847fb9972041c67647f5844a32723c4c6790cfa154c33e83c5079a16923acc2850aba0a020b3c16706ad1d3623b816717ee0322338c45715ad177e0c08e4106210f6e22b8a2286a7135c820421b854e0d2c6e98639043509be2ef835284373884436826e800f001c087821a86cb0f34182421b800e1fd20d8c50102ee06c2003c0070a12301a0b2c4e70435001e0b2893f06ca142400386bb0382372c7e68c1907b50d961e28165000e219c4378509000e219c235860f17ba070426b888918e233240bb816513de1d641e6877d06960d940c78bf51ed63d9c2d287fd0452174c38d8a1a87c30bfc4b64187830e060442e43b786ce0da448043058f5e080a0b2c305076e14244328509000e07041828cc918e20f3c0b283e0876f14240e080070e9a0c161db80070a12070442890550a120c121ddc3bb0abe1fea1dbc509038216b45fd83b687b705dc66489ef03de2f7461d8619115e1a0c5268c830f710ede1e283db0a1207040bb8789000e40246b28d070a261aec3c78713043a1b441db8d0d110a22046a643db87b614242d643db8f12142400381c10fea05dc1e68c71078a183c3ac87af20121fec4a3818f200221a46588d4d0ce20f6a444c7db038121de15a82bd13f521460c9847102a21d940bb8e6b17da35140c847898a121e240e0480586da0d9c4d244b7896e41ba3c4cbfb0f122014428850910cb1aec08748518f12001c3a6c74d1b9520163c48867000d1f561e28ad08f1314243c487d50d761fd61e282068fab1e241ae80070e261f543c2878f0e061b446048873201e2cf23eac8050a251e263c487850e06302442247898fb6135c15a8ad720922bba3acc60f199205dc5ee8c75069627ba3a6c0f101ee332460c802503de031c2e787588e8736ac33d472989d230fa393c7070e111bfe27f86ab1a811b862fd86e08733135c1cc46c1935230844c7469f88e2139c30688091c1a36547a74649964a30845d345cd897a11dc34787f50d2116e62ab85a0886b011c723422d88ae1942003c007045a10d41e2866b040d15be02187bc891b25644398b7a886b142435d8305860a0702216c4e7080a101c29f8899092d0c16273847109fa064c6e584cf080a11243dc86430c921ebc29f8692845b001c6f6817710a1001e1e280070609081e2848876800f14240e0822d0a121aec00381770faa1934321842d0a2640240b28206885b1e143c787030da20edc21684319842245a216cc211246417c48a43b79276253c82f892c845b0f1411683058a12043c43b422d8a1207041e281770a1208b45fd800709ae38a4804846b060a187c3208dc30b9a341c4428934860b05dc1e684d709fa131443484af00be11dc06487af04c216e434985d3089a17dc1d28e1706ca1c6c492895112860ba449a4287818e0ffc2e78d9509d236c461183b7050e18741aa8e1c840f0ffc27e8fcd09d20bfc4f74165818e0f342e382070609001e0038165021d0f863be885c860b3bdc70b42078b8e031c220844d08621e5c1db80c882cb001c1ff84fd0a12081c11686bb0b9e36542748f2505fe0ffc1e283cf02ca362442e844108590bfe0ca8d4682cb031c21a8c5302c908b61e684fd05fe12bc23b85c7099621a437483ff079e08b442e896d088221947298432845b08b40e042ff8cda365216ec869095e3f2c23b85c6845b031c1ff84fd0326173c6ca8db1091a3a02003c3c5000d081e28481770381017e3058e60800f1424804846b1aca017c28486bb000e) (ReplayFast.packedGroup 6 0x7ee284846b000e02941bd82dd03ce0c143fe857d03f50c1632389cc83f70294003850905ba079c18281e302d607ec804846b0026179c2d885b704c20a142df817d093a0c8c25586851cae2562182c4fd181e191406f42dd89fa11ac12582dd1d6e193c64a8f1f06090b761bd8a3105b905ae1e2816a85a70a0414483510aae1a0c3d7831b108d05ae284846b014a05ac108800705a63c7c16e8a7d060b15443cc899f0d250b761bd81cd0c9a16842a8817d08290b4e804850908d602940b5820f0422001c1bd88890026094c39881e703ca105c2ef855706ae0c4c3fe8b5f0ba6242c26b851118861e0c3c2894d0f7e1c0c11e8fb11842249211ecc21118505ae052824904a2079c1e280fc806700cc32380c90f5e21fa019c9cd1db600ca07ecc951d6d02960b5823d1112018407e80a508760f3427e8c5d082e1ebc3438c40847b370c0b58095047908fe6ee8567050508f6003839509fa1424235816b079e0f340c6818f011a08f435b84ad047e0c14257423f9c963aa44cf82d30d2508f604684fd039a3bb411e82470b421fa4724423d84962f9c0f3822f190612ba0b5c3c50207001c35b82dc819f15e43d74013800e033c009873a819f033c009810e819f0f1400381b50206034c009816b07023ebc11f861d019d040e00983810a122cec2038509020631242d68306820716b4081416b800e06d40098397069a087c24f823d102e0a046c8816b031a063c04a81fb0482142423590091a6634246b38bdb1ce233e20b5c007036a004c11e8817078a1424235816a847b001c2848013072e0d2c1c0823d031a063c041808d1f6a00942038b3a847b14241c08013060e10e459d40cf8a1211ac80485a9019e32d411e8d6687b719447f9870c819f0f6c0674381889a0e020b5d00902d510ee70d8e5305010e060038013072e0e0421d8573047e1e645e2443b800e004c666843b094610fc0098103007a424c1e280968947004c21f8306892b0f343a6443b800e004c24a84fd047e1e6429a8da508762f9c128818d1cfe1734257443b8afe16f46e790930875125600380130f3d11261308bc888770a141a6839686af0dec6f54307860e044c0858c928207040c2518ce68027001c11f801306ae0dcc028837d08761116376879704ba2bdc12e8da711a6083439e896c8877001c11f801306ae0dcc028825d09d22bdc46983e189fa11241f043738f52014412e84fd07fe19ac14384e915ee0bfc105885c86af001c009837d04ba00d41ab817d1bd610f41b987af05d50dce009800706ae097414b87a902fa10f401a837d1bd601443d78313150221a43494357800e004c1ab82eb006a1a1c0b3c05104ba0df40b3844686af001c009837d04ba00d4727805102ce0dcc6e6835686e713f43438445099d0d5e009800706fa097401a805102ce08fc3c484fd0876424c6da8e4f0bba0d5c3d4857f0ba606d4141848f008e311c22580c9019617b42f884070d260aac26883c520121b8c36f85130f061e1438184950c921cdc1b944958cc619946b443738a261e14381864906e6268a21dce4f0f5215fc12e8d9b05021a1c62384cf087603ca21ec21509290bae12e82ea806b000401a830d8b7616fa155c4e70e8900ce3d78284805b11c481c4013878a001c00980330c3a034c11f850909fa00b4228843d0d5e16a4235830d09d2027406382ff0efa00940348229019d00b6009802d2012173c1868d9509d23bbc063866b1b1100b6009803311120414003802d0c3a034c11380ce805b001c00980330c3a004c01985ab047e16a40168229055500b600980330b5608fc00385a9036a089c26b85b9005a356a2d5c7ab1de114be29785aa8067004c38f87050aaa00cc186470580261c7c11f810500ca3c9c04b803d0b52088415587048e3f13f4009871f0aaa0ffc18684e905fe1dfa3c4c6af000d1dfe063886c8e3f004c11f85a91f36225415546e399be041c65246df9966041c672461d836a31522dcc9f30ca2259a016d0230ca227ea009c007072a00b40098061036a063400d8e3118ba394c01a8d910502090409c8deb0a6d04e60b381388a6f1ebc24ac64f0645004e0168007047e004c0da849518860f3c323864f0f5e317224ac3c505b910d62e38434802700b4003823f002606d41e282dd08cf05f423384238b9e3172009c3c5005a001c11f81b5102e006c009842305b9119e03488911d1e119a211c17d03221ec40aa413989fa12bc1e78dd118c500b624a842302720234041885d032a00b224ac423012a108c09c8471011a063c248c4e71ef510963de84910d2500fe021803f0929108e09c866b027214241e2846b01e6139c2118e4509ce34143a2442388e201240228494827314dc09c8423067b05f4046833c884704e429b827d87fe13f40be819109d2173c17f8e6510ba05540f186e4827316e429b827d000e0e540468083031a063c42e819508f213f41ff84cf079a108c21281388b730f1411f82dc8aaf0d4413083210c8e0322266c477099914de1e2855504f912b60f187dc85bb370c16e441586460c841218f58867b020c20a41818302210a09cc289050a078c0f383511c821d3409c42dda036119a13ec007072a08fc27e83c5079a0f3c13e83ff1d460cf416e817d011a10560c7884310b90b7672582dd007a217423c8fbc85bb392c01a85570fd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6cc0b589ad14e22dbc597828d95121b520b5c6bb036605ac38e8e970bca03b41c589df0fde273c5ec8fc3054a3f9442a820d06a2195c13982f3029200920b5c28d02d602dc54d428d816e29c20b5c0b712fa2a445308103865e040a014c5cd00522ecc35d8b771f3206cc0b5835d0cca1c0c3aa828d067228b20b5cf99036605ac1ae86650e061d54146833516390a36802839306d2261a0b5c5c7059209847b740298d7617340148b7682bf11bc243402983660d745d98ba9139613cc01481570316047c19a8339163a12b4516402983662ea45d98f99016a0d7438f80ad0052056e1588a2c805306cc4e584f3115a0da41ae80a904ce0e1c10f80910f622c7419a9005023e1d4c3aa815f02b6360438185270f26308436b872f174200a480b828d09ce2f1c65587491c0205aa38fc0a901fe2bac42b898715c21c7c19a833915521ec44fc471f89e60dac802811f0ea6056c6c085ff0f251c1619c8a048393071c0e487488b9b1aec38281b30e3a173438f8a71153625f44f3836b06721fba38fc3630daa1c0c3aa8bb316ee272c516833920091c7654c870d95d20ab45bb4705816e2a620f7c1ef00491bce26f84968dd72ff482c43098f7e360439b8ccb0f960a6c72f41ff89ea0dac312832f0db23e7c06987c50f920a8c3a086d103fe419418446df8a9e1c02364c4dd06da1fbc05a80ad204e40dc3a98d810f7e19466278650896312c4475469789ba0da419a8a5311d61fbc81b8753016a02b46c087bf0ca11a1e3d8904309591a1619481028ccb13747a446519d0609dc2a6812d01ba189437e464d88ee07ca324c6250e39191e5068e5e891f172c24746458d061e6c3d7463588820a8a125c25d07063702091c1e304223e4412581230aea3b6c6c8462f8d623f0230ec671120d180e30386170fe5180613180248be3371455545ed92fe0adc4b745e7855a25fa2efc3870bad078600e81e08bbb011c0ef45d785922fdc2e345cd81da08247e141ed83da1c1a13ec6ab0c1e080c71085c504f9171e16483870b8d0c9e0f1876d04be0e1c164819317ee07c40f7879d177e1ee419380588b8f3dac446864b042233aa2e0c5cb0d0617145a585bf8bae1fca222c263088916f61a882f28b73097440545b78daa23ba2d8c2090d2e0c522d5c1e310a2410c17b456789a606ba10dc21b201d155e35b8fa48a9725247e88a828a1b1ecc28944d189ce3fb424244a38bca03ec6c7449d879a180a22dc47708b5119e7fa8449828204f42ff4445870638f221ec0e30877039c0124435856e281a212c0ed042500ee198803a8847115c48744158c1e19e21f0c601019107ce43e87af050a0a241308e4103e603221d4c453170d0e6e36a88f8872b115c4ad4381816217021b9c0b1016e23f21a1c04d08490cf680f895882070dc43c8403980723ab200ec10301fe0072009c53500250c6e35586f286270e0c317430d8a060d0a183c37b1c790c1635a86ea85d70dac40242dd800e0e6a16ac3e70d910b4e31a877085a3097414b42998b0e20fa086c38302190a1e2a583a8806b03fc01a427d8d562c9a08fc36b023d09e626b850c830b1aac0c2424181a6347c2c6423d86d20d9c55a422f86d20db41b5898a843735ec26c41fb8a9e1e0a0e6c4d706ba06ba0d5c7c30e1e1c920d0c88d0d1d061e36a8a76830b182c630416b85860c820b3c6ab043504e643e8d9082072b241578a7281fb3dfc56640a598e2184c064401d8342006e15d8a4480271e6402a4007800e006c1be8397000e006c00e801300a2097427e866b10ca0dcc2748af7050e0f843c54013803a001c00d837d04ba01bc6f5878902fa10f43d78d9b05d60a0c3d4801304f2310a009c01b000e004c0da890b09ae01441e28e110f061e14381895b199601a611e88ca803b0074003801b00a2097427e83ff10ca173c1b984e915ee03e417f87a0803b001c00e801b00a206d443280fd1c9e178c2ee806908e2139c29f8493092e1a4c1e28f4c80d3004c26b80a500d103f617585bb0d0e00040b340a58036004c0038e4f0ba64114030401d800e073400d8051003a0dcc1be85e508890076003801b00a209746d185e51d2e275c17586ed0c8616ec000801d05aa3cfc09a86cf050209040c8406f80020c34719406992ba254449282c5126901864678fe1118900ce20f8d6a8037006c0828013003600cc4728d49044a34da019c01b020a0f14432801b002616a444088e480370f14019801b021d00ce103801b878a01bc0198007003606d40348061084501a60da846706f6029464c806904223174729843b0b8e38cc16840a58c8206ac0c28323106e0d4416780690422234c21a401b80de040c0308007072a06340da801b1c36394c7198d91027101be1e2803300de0cf4335827c80df370c019806f067a092412881e703ca32540c3832280df001c019839500de029402083ff09fa020c42e841709d2351a052c24b079a3c7c6ca406f879a094412481e7192a078c0f284fd045e12bc03786e910b900ce1e2888902d6001c052837b00660844034829918ba10ec20b8deb0f5d00ce0b58007014a0dec44480fd00c238c475b8e530eb2193c01940fd814a092412881e701f905ae0b5809502d6001c052837b0a1207ec10882410f120b741828b3b080e312416943058892343a16ec7991676101c62485cb0511) (ReplayFast.packedGroup 6 0x248435f827d09ae0da416e893112b618b4170449b874a0b7415a8aab10ce1afc13e867109ae32dc55c8aef092b18b480341118e0604447a443f1857623fa1d2c39103c109f61c6827c86df05bc77e4015802a00440c44341995e32c2167c34106dd07f665f81e30d221a340fe8f55097613043048bf70d4e1a942bd80c8858f084c6c680e7106100a601480c50372125212dc0031e19031606285cf09d2422212cc46f094104be097837909ea3fec34d81690c420b1c37d420f810e1ef20ebc0e31fc905fe167814b1ee9057626d8824805300a40dc8b7681d70b2465485a31d2215d4403402982fe03ac5a483a5176a00a45ca84e915320e440ae8b1d0c0631442e185c91752075c197832d176628b43078ebb18e219ec2ca80c883af2a641d280eb16922ed40ae8b1d18a22ea40b28ba109b60db41ad8c1514421d4c135816282bb12c45d983290f6e2ea427a835b115a305408f87530eaa05743df81630e061ce42a6825b04b230840eb8e8b174103ae32b8029172a13a40758657074a2ed454c89cb041e01dc15b8a2c841f272c0148b950cae0e945da8a99163a0fc4199820f14590fc61ad83f1176613d41c1836d1e8e126c08f87530eaa174c0ab885b0e063c5441b8215184203244008ba087e313d452988eb0936047c5d487530eaa174c0ab8d810f7e1c0c13b854d1842034c30f8ba10c7639fa1d2c657005216e45ca41838c2e2e242e185c90c0e1c1c1f8417f8366272a075c0eb074a141417683ff08c2113c0c1817f01863b0c71c8591075e20aa305c3c70a7d10be1da842e8c07400464345f587fe17d21e0c4e90592182c34983c10c060432305c38b0c32182a30bc78117123b5430b85e107e116fe30185be8c9704b40a185fe8c87034c410463b9e2a368410a8dff186517d617f84610d66004c1e785f485cf18ec2e185c90e4e320c30482e68c7713a434987810e5218642f087088b9b04fc37e43eb89fe13a41ff846108660bfc07280e901860094767842f07d601342e1804f0b9a320c83c86a90d063d02219c4ff09d20ffc2308ea305fe3bb41e780c308660fac06f8c8308ee1d1c815460b8c12182c3838ceb1e2a085444643e187220f82305c4e91c023c543ce45b98a0603b42dc45298d563a745b385330bc214a21f0c3e10e0a2c7a301c5c30b921e722fac0c31d9d156634786910ab21f4a2dfc8010c0616fa2ecc5c90e5116e62f28eb080530e44014459b874234f20d2cc571c0e0692268c34b06a20b3440c42fb8d021efc3a4854d0c420bea24ac02917290e3e074802485df04e40f9c1491f3900a60148b7682b731c41e683cf03e5048e6fa8f68805306cc014812302b6272c1ae8a2d056e2a641c78b49065a0bbc60a438f80ce1bac1998b1c85df20ec3a9415b82b62ba20ffc60f0fc9048e0d980290122048c17785b913962d2427a84dd06ba07fc1c78b1d065240dc186811e83ff13d40ff8bb2871f183c4098139071e40ca1efc5ff03510e3e00f831a85df0db40d98a99139602dc27a84dd1fa61c046c08e830352055c0698e8500ae2d220ffc1ff065e0f7a107cd231015048e0d980290d2a048c38e89cb15d20bbc1c78b490122079c36f805718a21f8c0548ba9027638cc202820f16390bbe642875d163a1b7c3f18c2102762e84273860d1c1a125c23987ae841f13f416b817b0ea612542c64123812206cc38e88ad13962ba45d986c90d2e0cbc58e8b491f22048c10781e305923dac1778609029207ca0f3c59b03ce094a0efc25d0506366c1c58bdf03e2077c2f085db1852130461f41c38d56070a0ccc2c90c961e7444681988627139c349860304c3098460e416b8d5605aa0f6c63b1cba024418a820919fa09241898cdd01c607b401243e19c6e0cd4517413984ba04e21b2cbf70c96223218dc149029a0092186c15718950b4e35582030c1e171418d86788273204c09c428d88e213420b5cd410c76398c26184bb0bc2176c16980c90c1638fc34541678122370c7c8402996ee00a4146816b02ce2ed20b8cc7106c902061ae87ef072602a43aa825f0e0605c401287e30102312a0b3c4fd02ce0c3413783e117422ecc5a482c5163a32fc2e686a10c86320c3d78e028b9b176445780df19060b9a202c1e318790f8624285c517e10c360b38f9909ba2ecc5a48ae920be1d5438187e302760c345d08c21163a1a1c0ad425f84be3e8a186c4fd09ce11c401684970abe1a0c30383cd01be0c34064416b80520a340b58bb5169206cc4ef86ab15322ecc1978568861b10146bb41858c72374c0c2867500fa1a32146cb77051a384c5da428d82fa13f41468425061a32643208c6b041e0f3425786e90c990c360d986bb101a1c4c5d989cb17422c7419a8c211b263d1a146c28d0dfe2ed2146c6bb17861c72014c0290b9a06cc14686d7176a070e71081c3061a1f5c1a585f51c060f8434645f5897a17143d78689063617d236bcba903662ecc4e58b490f9a0c2c5d08e1916390a365d48a9913960a345a4465795320ab457445cd805217345de8bb48b9b00a45d4816b17662ed43e9852b0a5a32fc5f88b1d02be2e820b5ca99176a3714386402980521aac5da402983661aec014816b1f3217344d68b7916de2cbc56384dd02c2189c3b5830b0e1e1c4458087030e821a1c01d8a148b9b00a45d98ba90366272c0818b4882d7)) (q (ReplayFast.packedGroup 6 0x24fa067c62103fe0d340678b7109ae0dd4277850f20a20ac41568785176228ac1dd8a92819f0d340ff862104020dd427784d71dc63c8c28780db01ba1e1438182ad039a3d246bc9051056200c409683db065e2a7c51980cf176d0f6e0b486fb0a4e21ec38988b487771c0c0674201869a07fc31084d706ea13bc80e850f01a61e0c3c2870307022d840b283c50daa2da45aa8a7307420eec100854f16f908065aa8b7b0e26033c5988dc30b52285c10085891a5d0e0627e84e9086617d21a6c01b138e006c0ff862102ca0f6c1bd89d11382134c1c089bd07d6274c80884b51fc23df43c283391342187c381896f059205f41908f4903c60d3458543eb93a21c4c4d0905f0eae1d44289845307d30f144da43818a120e021edc01b135d0e061f5857486f7179c4d742f1a0de2da20ffc00d155505c627780b720dd015e7f08e8304ee016c167400d8006006c00682f109ae015c4c4837905c2187c35b841480af135c02b898b0d6e35fc10e8e2102e2171456d81b915ce07fc1ca8913157a05841ed427983720b7210bc4230c39015e0dc8057042e262427782791fb2087433840578372262448784d709de1adc6bf860f043a16ec06686711fb2291c51f900d0702187c02b8cd50cee0fa451e42f1801a17cc00142799ffe242210bcfff148100ee0a68190801b000c00d800d042e00ea05bc4d706d613bc3c187851b021c0c05b40b98dc202e210bc60f10ce0b4c4c4827902a223cc70c84e71e2e085c84782cd0b26024c3bd867b02ae3eb430f82291cde27f213cc2d309ae26242778ac904f22bbc178903d02763f6c6bc42f195723144571427989de0b4c433829906ba2bbc56e8ad7157221ac3f587d4816f14540d480b71af100ee00d80030076262205bc64b1e91015e229841a80772b2413c803b15c60dec14c8a4515ae2ae457780b700ad0a6630782c90c82326402582f1053219ea1bdc60f062e17242e1837a8077135c1b583a700761e1481e870320c50dee638827d9d7619ec2bb80c884f30dac30784d70d56309c0928ae300773c8c0b08ab8801b006c6f640038036000c4c48279162206e401d8ae515e2314426b837905c22aec0068f2280772c4413c84ef09ae143c3c187bf00760b747fd8aee807713bc26b850f0f06360401d827d09de23047ee8a430ed628e213ccb1115da05940dc84d709de143c3c287030f06360424f800700760de47f082e104ee3a0c30f805b02ae412c55b8849059e28e20acc4ef1b0239e428a81a9144240dc0ac8278859f0d8c7e980ab033a00c42e640038036000c4c484ef059e2b245768ae306d6135c1d381cd1e461e1419c81570e0627ec6bc809118950b3e5648399121d000e00d8003131107f632785850645000e0fe816509de0b3c784850f0f061e146c0870310b22b245768ad715de0dac77185150fc6199405a80ad1eee12d436a800306721cb480b42cf8a1207f435d816509de13a4702868f0b8622345648aed15ba2bbc1b5878d09a63f8425a878315720ce442d821113f507f60b282cf1e121c4c277850f0f1e1b445648aed20be2ae2067c0910d0e16ac7c8873103fa182406742cf87d60b3a193c35b0acd0b3e00381e084fb0dec82d4279806217fa127d0450c86407201dc9131fba291a00dc03b003606d4564421d89d2155a01dc03b003606d458141f189d63f7452a403b836606d4331801b0c0624fc01d8151064e19d417184eb03e2186c6ca886f042e09e43c187850e7e1c0c5b08b31142e021431382ce842f38640a884ac83e300ec5bd8be902a20e340c988f30c2a1d945f68bdd059a1b1c06f908f07c61eea01dc675071a064c0f88217007507c61d382e2807709f433a82e30076249c313821d127611bc275838d0f061e1c3ba86cd03e2129460c81570cce195c46d403b871a064c10b867504fa0b8c26b8ff70f061e1c36687750e7e0e3410e803b1832135c7fb87870d9a1e0c3ba8b3116d2189c1598719142e055c333403b8cba0e34284805917fe07c40ab816d1656189c01d81e309361a2c12742178bae085a333c1e31f3a126c4f785f7011a199c6c2427d84fa2dea0f8c38d00b2055c0b6818b0e32187c3dc88af09360bcc0f882cd01bd1a2e2fb86668ceb001c331c1b503c1195e159893e8c0706cc301403b96562dac01d8a128c77150c59846038036180c0da8b7d09ae0ddc5bd84a10c430b740f0461789da135c7ee8fe114e9180e0da801b16fa078400382e30d7e135c598862d1eb503f607e89428bd7115c7ec401b8366006a193c3271a0112566ba8d490cc635ba1f8c2b114650e965a7832d14690d1e712812a80370e9400d88ff07e228dc16e8007092a2abc283819309ae0d741d387850e0602147a48aa701520d1a24ac3a5092a006c55688ff057628dc16e862309ae3df21f8c3a507e2006e1d2890f074a125400d82dd10e6001c0c985050bd60e3426b83a70f0a1e3c38186d118123d2415e905f01520d1c55a85d713e917ae1c885090aea135c7fb87830f0a1efc381881d18122b6a2bdcfd7181115d627485cf0c050e9615a8921056a12541d28391000e0b8c27584d70326143c3c1878f0f7e1b444ac881d056223944ad905f071a175c49844a18c460b8224dcbdd0bd60bda24ac3a505ba126c25088ff10ce1afc13e84d7120e0edc480891308461252250c3a50936) (ReplayFast.packedGroup 6 0x80426b806d036200ec145824501a209e41438941056e239a143c4ef0a1e1e3c36887850e060a2c36a82871fc2417c4a182e712710a1e493892d0fb205c213cc8ef11ea1f3c0b840d189ae13bc28787831b02254c068876b124e0adc46c4245840200ec45e88bf056e231a121cfdf0e0236045d7876b1699080610084ef1fba090c03681b109ae076c20d4243840213bc7ee820109de01b40d8878d0f1e1b4414c82bd14e50806121803b09ae37b410082450a261e143818fdd09da10cc35785e51f5d091622c83e88487090c2778fdd048601b40d8803b01a2091426b8a65152a095e1b88f28848b09142b889e514be0cc46a44245874e1e0c6c087bf0ed63fec0ed8a6681a30b8c06883a70f0609146c0876b14c9091627787830f1e3604368876b05320ce478d424384021dbc2758fdc846f3c8c2ff901c840300ec4bf41b185920744739414d8c2e326a068c4eb01a225dc0d884d70a1e1e0c6c0876b1e35034627580d1029907e61b88161063212cc79141b183620dac27581611e46047c269835b057a23d20d8c2bd056e23b2068c0d1141228643e68a1281a313ac26b836b1e4606bc0b080d0829b25944b5895f12c60d9c19340d186b6276a036c509007601b40e0837d03a205340a480d1180a0bcc65383c90b5101b6284803b01a20704075819100da3aac11483c50b5103ae1be82c903ba3e3c68080eb0ac2182411484170ecd034601d81b103f205440e880d083f306c40c8803b03f208040b280d0840300ec03641f98a120e0c1648f8f0ac218240e081f9111a278460f868318fd07e610a8581100d01b600a81f906960b2c03641d18592077403c831a836300ec28481db038101b600a818903f23be40368ea6835b1c1c1c584170ece0a8a077c8cd1ff6256a068cfc501a241bc3c187850f7e1c0c07782731fba27b426c89da81df06c44f540d191c23f744f14079832e111202cc34b054100ee0d9803b035a03ec068830f071201640b9818b05ee16f46da8c25054a0a7c2ed824300f219ea068c60501a100ee0d6803b036a142407d8bfe807706b411b803b01de01640b68173031609140e887b90bc2176c446827905ee0b341a641d180b2062c46b8e5903a2095c60982011119095e0b9816d0712064c5dc87ff04c60e720e8c507071228c40e88278848b01641c4804b0c321824383825681df03bc07a831b1e3108de164817503ba016478c80ef063506c67ef88e6807705dc01d81b0807304b414386f50071088e6a48d25046e088c6b782451a6d06c666481b0835b06b4164817503ba1db472d8263042a0c6c13c41ad835a183c27f8c1305da30e45dc8c75184a0f9471c452d96ca150c59444ff835a183c1c480fb05da05b40b9804a830f061c5b244b58a86207449944ad89a60e9c2378eca894b16dc49c429993ba276c82f89ea84e723a426c88d8835b06d41c485090d7638645fd84a50532033407d82ed1c722ee460982730c3218241a88a0d05520834637884b0d1206b214cce19053112961c480fb05da30e4605816d02e60d4402585610c12191a24dc15720ad10ce4688fd1130110be2758fbf0b720b8a211c2d314b5100e26b8fdb033502f621f82a2814f098c0718403017a029a20dcaa114c63f8454f441593a626847f089d087d714ac29685d887770ffc22e422d979e1e12072c0e50049034630980d084071aac10140d1845a1c1c068439b897a3e1a1c0c35119522c3a116c6130c0a19b4116434d83d61c1a025cdb505e60d4402542f38c0236d214cc4e90d1e0a6417642d386c6135c0ce429987fe06b2149c5970b3a03220d6c193035909e61c481931c5a22341794251841a165c12842579b761ee2129c2151d5d08b638387b8840308346c240e984ba151a072c2631c75030e27283ff01d20394061842f004906ae2818eb482cf167c12940dd810209e40ff808101ba2a4c15781b912a5056e7ed86d481bb07fc0ad808101ba059c0d581b9000d06ae0dc84d5045a1024284839b12b61c0c2d681aa82cf2c44040415b810207fc00d81b9000e2334092c2af12fd037604081b9024a07fc06e84d7000e25242778be30e1e1c0c2a540df89de22145f140dd810204940ff80df043a059426b800709de056c003837509de3b9c4ac88f912b641bc12b83630d023f8480e8f230f061d2406e87bf025d056e4a686bd1515049604081ff003606e40928007019d0496003812511920abc4bc412593a6037e27f8292819f13b44668fdd12fd02966db906e8103033c0ff801b01022dc44e380a517221354307835d055a2a4c1698bb10dbe0ac40cf8a2b01522142052c867055a2a4a040c0cf03fe006c06f80a5199202040ad82dc810302040b2880f0c1e04941b482ad20a22a82040c9bd055a25fc1008cc906d2183c14c8bdd13420204196816712dd037e00d80cf0a12037c0e0430189da274a100c0070bcd02964d780a516c213541ba860f053205940928b3116d22df41e28b551a1a114c1d0900720520c0469e40a5935e0dd427784d7040222140d480d3078a1acc2e9903116fa33240524201800e0804539411b878a423a06fccc908c2183c274838101d2039418d80c3004a0bdc0278590814b18e41ff846109fa31c4791901d02ae034c1e68869095e1acc1e78eed014a132c06f80c30cf6046c73341258d560492100c4ef0d7a))) (q (q (ReplayFast.packedGroup 6 0x1b428480ea81c70b241048cfd03ba07a401280e304c60a5a075c1b902a2186c70c8e7b0a92054c61785bd0d760d2c16682cb03d61c1c40c81d7087503460b2805680db015c01d850900da3ffc0e0406d80ae186c0a8806d02a6152461785bd06960b3416581eb141a076202cc2571669015e01d805712fe13bc26b850f0f061e146c0870300b2183c0b180d11dc614546bc80d302ae04ec63a82f70b7a0d2c152829f0afe311c0c840d180b2058c10184ef09ae143c3c1805701a2298c6c0876b152e29bc73c81b90d6e087406689530cc2333a068c05902c6080c27784d70a1e1e0c02b803b01a229dc52d8a6d09de143c3c1850906e239e40e083c5049e29a4686859b14d503460dc85570d6e087406684bd097633642c68373150d016627784d70a1e1e14381805700b23b8c6bc80d30276034407582c903ba3e3c68085610c1206b2075c39900ae0a2c075882902e22972075c3990f1e1b4482f8a8d107a02da068c35d09de135c287878f0da240143c287031af23d240188ee301361e0c6c08515025a04ec0ab805b07320dac14582d701d603bc24f812f01a103be0b486fb0a4e071c42082fb107903ae1ae878f0da2417c4358aa281a3299c414828680b313bc26b850f0f061dd402b805901d603bc164838318062a3c53b8a970372034403640ef823203bc7d58a7681df06e41be806d0e7615c407781f914cd03ae02b805909de135c287878308360b241c181d1021a300c73989ed01d629da08cca75154606e41be80ef00d9016602b81db14e5015e02b84d700b20462106c59f0e85016601d8163040606844de80591f7e143c3c187bf138e274c2a189a083431b5438189d30f0a420202ccc710c1e0fac18b85c301923aec33d85730b2a15e41c080591a5504660d083910076015c26b8509041a1aec20a82c9070607447c780791a02158430482370232085463f89e082330b240ee8383063e046430f8cfb004a3df40208d85045625ca11bc1d1059215846808383021a05f47a28190841b068401d805709ae08344d08713078208dc7fb89c6846f1e1438186d51379083601d89d106ce0e4419781cd0ad213ac106842f1371083617389bc834300ec02b84d7041a094c13284ed1fba143c3c187850eea1c0c36a81a1119606e44d441a1807608dc27683830592142413981b90d76269c70284e90b86068410a831d18ce055c7db89aa84e70e0c01d88c700da1cec068810d0ae1099601d89d284a7015c01d84d7041a105211bc9b10372233a106c03b03b626ba100c7850d8a02da097c2c907063e3c78382530639015e02b8201041a04ba0b1c1d12079056626b839906d605640e38162841b183c26b84ef0a1e3b8c3c1878501a61c0c7c086d5027631d417b85bd06960b34152829f0e6e334418b8b9a825f015c10084d706d60d6c27782d70a1e3b8c0d78f230f061e1415b80d302ae016c3df87031fa609ac0d8868110d6332c3a4812f169906c65db8a35065e3a145a740ef8f7e360439b87cb04c60994106820b111a0c6c2de4057840213bc02b80ef16d206e410e894d0bd62e2a077c36309ae2da45d281b906fa25340368fd100ee1c046f28b4080af08040778056827f166433d40ef86c6135c2778fdd0a1e1e143818fd31f021b54059813b027e31d481e82cd09de143c3c18d810f0a0a2c07781b903621a041bc86c5050d06c6277850f0f0a1c0c3c18d810c1e061c59a83eb062e1dac2e1827d16e903be077821d12861f7c14340ef92961f841434057840213bc01d8fdd00ae25640dc8b7a80af135c02b81b916fa0de47f084a10361015e27784d70a1e1e1438187830f7e36047ee895b0fce03bc02b41b189de135c28787850e060d8c80e8f2300b60b3c0d888928403080c100823706d6135c277850f1dc63c8c3c782b701a6055c3688ba3144a417c7428b40846f08dc1004245878a2eba11bc39906d60d8c26b820309de143c7718f230f061e143c782b701a6016c0ab8d810eea1c0c3688fd31f021b5405980ab027604fc11b8245201e1dac5d782e7173109160ab8695048a09cc5c88b3d01a2288a139c3c10bfa283a122c49f07b508de03689591d0a417c498420189de08047ee823684070e2c355860f17d614a410184bb0d4e01f433f4237846e06e45b4423783b624ea100c4ef1fba30ac10081b909de0bc43c287030f06360410081b9046e09147988b7307821dac59942458f0a1c0c36a81b916c22dc41e087cd166108de26b87850e063e0409f8fd301661b543c18d81040206e4277828b0e260b9c594888306e20f7c0d3420189de029410042238f0a41ba100c4d707163e0436a813b04021aac3078beb0a52080c55982f7097624e42ae858e8403076c252894105ce0f044a987cd124d06c634086c482870f1453d410d8412319a068c2c9021a126c2a2406d80da03440a88e7b0c363ce417b40d1840201b40d8803b0516135c068827909de143c3c187851b021efc381822312a609144a787ed11f624cc1698fd306e204fc0a18236848b135c0d884ef0a1e23e43c287030f061efc6c086d505a63f4c05982991fc209cc198824512b509ce13982e711bd0a66145892d0fb224ac09f82e7126a0a1e74185ff04ed088e3b588d911da24cc36a8ffb125624d41f586af1e8a088a13cc8bd119e2314030833111a209163578d4881a3) (ReplayFast.packedGroup 6 0x1e0c3c28703033a04ec0c8809103ea04a408c80b9066a0ca41998c2105b6289c5058a290aca332c6354119886a295207ec14d00fa03f40a38119074e270403e8c2101d61c0c3aa817b13a240fc35581851339051e07e84d713a60fbc3c281530e06051c833414d80fa03f40a6815386f626220a6c07d09ae16e40a3897b1302414c610414789ae270461080eb0e061d543c2817b056e0e9c287908113923f144d2909113a904d66108a4a825f1b541698b5b028a2bf2053c0a714a9046e4c789a901d62f944d840b986d613bc20484d7039a3b8c2878f23066a0ca43c2805b0e0635e47a48c21028204f404d811b105e02e208dc2ad16822e8c0b58adc82331e143818c21138103f601d8992816702a4377407d836a06cc01d807d016604640f084a31d2e30e45eb82ed019a04d40b9816d1c72009407e8e591d7a0ec4305849881fb0e340c980fd0c6218dc24c83b913c103f607e86110f7104660da80b31cda06cc0f040fd8c2240b2059c1b5032601f405981b305c614040bb8e7f0b020f3c238842d055503be47e8457150d039e26b803b11fa2a1c52c80cf973e1442059c0b309d606cc01d80cf036a039c0778d1508ae3f6452a40ef95060aec5b040e797362a841ca8fd8819f06cc01d81b512b6248447c893f00da0ab44988bd7121d02ce0da80b301ce033c53182bb1661033e0d980ce81cf06d405981b31262033e5eb81e0816713ac0d981b501ce02cc067814d06c2135c2758367065206ba067c4d7019e3fda059c1b3036a02cc03e40e7836600ec0f88920819f1e0c3c787bf0da2150c0bd89428167078461c82ed01f60ffc28284e503261834059849917720ecc71c842117c102ce0a783b50931029e36a8b1280fb01f4059807d0366253415d8a8a80fb01f40d980a7036a033c07380eb17f61f6c56540cf8366029c03e80cf00361f6c61087030eaa03ac43980ef122103ae61087030f0a03aa077c369055a3fe447d40eb896e121a067cbfb014f06cc05387ad09d60e9c3c287031842033a053c0a703660e4417184eb074e1e143818c211fba034601d8a54814f06cc4a983a70f0a1c0c01d80a59842248203ec0a5014e06d4077807d01a213b40758a6d1fb211641e28b5081a303445b6407d81de06d405281b3121201f447a40ef97f6029e05380a5016706d45b440a7814a06cc1c882e3014e02cc075c2bb056a2902068ca8f055a2b7a059c0a7014a06cc48482ad11e9029e052803b014e02cc15d8a4f00da2f5c52e40b385762a3a053c0a5036600ec4a8891d00da2f5c49640a58366029c05984ed01a2029461040d181a202ca073cbfb0035034627680cf836a00ec48b8fdd149502ce05981b501f902ce5fd803b01661c0c3c283a70f59029e0d9839103c206cc5eb8391014e00ec1d387830f0a1efc3818c210166150c48a82bb149102ce6108925086e2962053cbfb05c501b62a18d7b02f5015e23080c3032a11d40d5403b89ae0b5c01d805700da006c05340578372015c2f982d700760374275850f0f0a1c0c036801b019e10ca053c37b001901f6156893a80db135c16b803b01ba003402b806d00fa0dd42758f230a1e05843c187850f7e1c0c1568f810daa04ec81e863b16522f9459a407d85ae00ec06e84eb0a1e1e14381800d06ea3c8c0b0806d00ae298c81e813b1af229ca036c2d700ae00ec06e849f0aae130425d821d0d6e35fc30786790cfe19bc03e8e0b204a174429c85b5060e196a02bc0a705ae00ec00d8057001a0ab403689ae814f029c02bc4d705ae039c02b8f17007600341ba847f01ba13ac24f901d0a1e3c8c06d87830f0a05846c0870301a20ab42118fd3016603ba02bc1b900ad039e16b803b0036039c006837b00db06e403640e785ae039c06884d7007603741d387850e063e0409d8f8f0bee0b242b0849f00da00341ba8f2302ae06e47e980a9055a1e0c3df901d01a6043407583871e760c843ce8eed08ca1962075cb6901d60e7c256410d9ff62dea075c18709d23a82073c0d105ae00ec006837500da135c06e901d074e3c8c069878502c21c0c36a8fd3055a02a40dc8b2907d613a423083470b21034616b806d00760374006837509ae3c8c0ab81b9074e1e143818a731af20ac409d85fd13d101b626b82d700760374275801b001a015c06783a70f0a1c0c21980a71fba0ab4068405785ae00ec00d8509038201b402b82d7007600341ba84d701ba127c7fb8f230f0a055c381903520962c447c0858302763abc7c7406d85ae00ec006837509ae037477388fb094223f458881e080af135c16b803b01ba13ac00d800d00da033c1d387850e0610cc05380571fba034646387791e79029e16b803b003625fa036c4d709d6127c1ba806d014e039c25080d1169e13a4156853b1e35039e121893281a3135c2758ff71fba1e14795892a814f135c794406d86ea3b9c791816111d9015e02b82bb119d015e27584d71fee3f743c79061118900ee02b806d014e072c07380d101c600ec0758189059623ca073c1510c2a16f4073820b053e0d2c47940eb849a046a068c0911fdd029e02b8f1701a203ac02b806d0372054428484e70c36386473d86bb0716126424b86cb0ab6130c26584731e1e0bd438386a91cb21c2c2e88cc5014e1d6c0738a0281df06a40d3805b025a051c37885fb10e2058444340eb80ae)) (q (ReplayFast.packedGroup 6 0x3be0778a5081b7135c27785110f0a1c0c3c187bf01ce00ec07e827101b61fdc52b4141807625d44bc89811a2a22fa07eca8704e22a1206dc8fd1ff623ea068c0d1002e02ac07e40d1874e1e0c3df8177002e139403e8057015614ec4bf8a9f1ff62a82055c16b00ae005c0a080d102ee02ac273853b09de3f7426b895b06f20f144a984a1067a036a0a0c01701a2135c05584ef098e02a47ed8fd281b7135c27785110f0a1c0c36a8b9881570344823816b128e05dc00b805709ce14ec01d80d102d6036c0c384ef0d860d8c26b819d02c6143c0a087830f0a36043df87031fa602ac3f3895b09b219444988e87121d067627786c312b1061e27786c31241036e00b84e701a213bc361816b007607dc49085a901a213bc361816b12b2036c4724177802e3ffc02b40db83aa162419b8d1281a303440b5807d119a135c0bb40d182d601f426b88cd01b626d200bc01701a22a2a0bfc4571fad03be4a98d1514fd039e07780e681a3005c0bf80d1030b0d840b6417f80fa25fc00bc01702d601f44a690471381029607589d0802f005c277816b1fba029200bc16b002e0294269807d02ef3f443818785074e05be1e289c6814b01f401d88cd12420d7c0b64017802e029401d807d161a0d7c07589d102db134c0a28162814b029426980db88b21432052c057002e134c0b5807d007614240b680a50d5e194c274846b2012033466a8f1d09de142c3c287031842036a052c4d31216143c3c28703014905b64a9816d0d5e1de4103416d919a0e9c3c187850f7e1c0c61089231ff6249206dc8c301b6246a0b4c16f074d005e0b6805702d61adc103801702d218f42bb867c82d3015c269807d16223efc0b4416f9d8a1e120b6c16b00ae00ec35b839706fa07fc157892082d706e402b416389de08b4287415b8e6e347206dc4ef01b505665b583a116ad016602c8b74829b0ccc1948962828f13ac41340e18d020dac1d3846f0f0612e48288ee31eee3df479183f907f6016c2b680e0821b16bc2ea83fd0f4d030e5828aff03f22bca053cb0706f2407202bc0c3014e034c03e8057021a03b44d784ef15920dd40d4870f0e06051a02bc4d70186029c069807d007629cc4d78b0309de05345b480571fba24fa0a6cc2101d61c045bd8d8117ca09dc5be405789d2015c06980ed203a04be1bc83751599030e03e85090382029c069814d018603b4277836b03521c3c6c08753025e1c0c26b8ef301a230847fc8a8b153e139c3818d790276135c7a4860d0522125c2368a83154210347f3412f8e061b541568ad6818713bc069836b03521c3c6c087530e2a03b40ac836b09de034c0d48d810ea603447fc8a9f09de034c1b581a90e1e1c0c26b8ef301a230846bc813b08a22a2c0618475025d056626b87031e920dac1ae8f471af20ab413581ff18423fe416c83490d02406456e829115dd054e0b7817e829b029c03e80ed02a504d67d885d31a75046622b80ce821b29cc4d784ef127e21bc7ec40a780fa142405381c081733bcc14a8f60814f029c08c84ef017229cc5b080db89ae056a05cc0b909ca102409a811909de029c07f84d70a1e1e0c3c28d810e06036c1698fd3027602a4335846121122dc43b58b310b8616fc277850f0f061efc5be8013025e043206dc4ef09ae143c3c28703007620b45258a3b0dde3fd41ba8031203a3c8c06d825a8027004c68f413589ae046427780a70a1e1e143818135028f29cc36a8b60826b16e407f80a702320a2c26b84ef0a1e1e1438187831b0200ec581888b16fa1bbc7fa8141027a0a1a097c60d1d71046603e80a7135d03f63358a92814f046407e813509ae0dac277850f1e4607343c281570e0635e40a380a681fb046405c84d7025e0dac277850f1e461e143c781570e061b447a380a702f60ccc07e8a631d0a27a2053c03b014d04be03e803b132625fc4de81a10daa1c0c3aa878502f60e9c4d0880d138d046626b812f06d613bc2878f230f0a04640ab870306b206bc6bc8147866604ec0c880fd012227a2097c12f026b01f40a9412f825e135c09a41438792226209ac36b09de143c79187830f1e055c3df86d102320d640bd8ff9035e0ccc0a380fd1542298c2d889e8825f02e403e803b1326135c2dc87d113a6271c1b682e100da187c2f683151341046e57d83c515fd02e605c8b69023602e426b807d025d046e05c807d09ae00ec08d8b6909de143c3c2870300763084581412f935e13bc28787850e0600ec0978134823726a4360811b0e063f3c111400b86ba135c1b584ef1842051438087030dbe40dc6c081590f0a0ccc28a81a9074e0b0402d800b0e5903f61ae84d706d613bc01d81cd1e46143c0ab87830f0a1c0c0ce819f02760b6416d826b03221d2404881f5185902e607e84ef0172135c0b1814d15062a2c61087030f0a0e9c3f581431525053607e80b909ae058c1b580ff02d62e2c15b82ad0ad2289456e8335065205345d18b4103da2e920b5c4d702c613bc0b4cfdb1841058e27781190a1d02e605c80fc829b227c1ae84d706d613bc145814d0ea61d546c087030a2a06a40ce8449033d053615b817b144a2d041368351052d051e2948a331d0a2d32005c6e70df2002a094c3c5163104661ae84d700761e0c3c28d810e0614540ce8157027617f408c40b986ba135c1b584ef00760734791850f02ae) (ReplayFast.packedGroup 6 0x3741e280c281bb0dac3a7832f067209444ff40c1964602d6581864915f1003e0408003012603ac0078b690006005c28484e70d7602d2059c25d07063762040c1b90366274400b805b03660204059898f0a1203041638fcf1366265c26c87c70ea2415483789a88167005c02d8f9906ba020400b805b0366000c04984d7084a02cc05d800912e2204c0ce81388167265410d898c810306cc4d7801700b63e6400b805b066a06cc001809309ae002623280ed084a04ac175800880b706e402d8b7b01ba043c04080b30006119402d84d7002e2c8406d8375203a3c8c069816107e23bb42e38b4c821f0d74040800300b6005c0878b4d0d0a0912087c17702da2e8a06ec0b30102016c0d48bb6816b1a4434785c50c1502ce02d8aec8103059402dc1b909ae016c05a80db016607fc1ba8f2302ae407406981f90006119404080930256135c06d8ff70f0a1c0c0548f4902d6005a05ac05b016607fc05a8129000502d61ba800308ca024c26b8ff7203a1e140698703025602a47a48b0280b706e405981b3135e07fc0d9805b0366135c7fb87850e0604f44c940b3837202d4001808101ba0dd405940e989ae058c1868f228167000c2328093001e06bc26b8ff7203a1e140698703016604aa06ec0e903720372074c093001d0376075801715860f1456281f902ee2ac2007c36b001d02d60dc8003036605bc075808103660d8426b80171fee1e3c36880dd016a26ba06ec983130a05dc08740b586d2051a040c1b90006020405a80dd01b604a206ec0e90346135c2508ff70f0a1e3c38186d101b902d604080e9016a068400181af878a2dc20d0c0030126003a05ac08101d2135c0b884a116f9020605a81b303fe06b404081a1045e0ddc4d941ad8366264a0d0c1b309ae12844e9417186c2135c0a340b582e206b405a8377034106b60d9822e82e3000c0b881b302dd06ae1e289c8834306cc4c1417186c2135c2508147016b06cc4d9400f866a1d3a001c017001e3e640018b85037202d4001800f03422d540ff817101b62c320b8c4d702063fdc3c2870302e22c320d0c0b5000603fc0d08b55016a0dd41b084ef09ae209a0d0c36109de135c4268abf06d621e419a8755023e2884775870308cd02d600180b4815b0dc41b58b328007003c00b8f990372003c26b8017015a06840d582d70102000c1d383751e461e140b0870316f6135c7a48b4d07e202a471985de835702b45bd80ad164206841b5835d09de02b4007801702da07341948b4d02ee2e8a0d0c0ad02cb06cc4e840ad815a0b5c0408003074e1e14381800f09ae005c0b281f906ea3c8c0ab817102d705ac598417189ae0dd47918157002e3d246bc82b1015204ec7198405141e0e1c1648f8f06ca3c4a0b2c3a70f0a1c0c0d989af027b005c0d984d71e9235e415880a9027610144b740ad815a04f40b28b03015a04f40b2800f01d6135c277850f0f0e1b3400b8ac916622da41ba81f906563c8c5b88503018a055c2388e7f0cd2067a0b2c4d709de143c3c786d106ba401482f833515f104f605681b3027a1e3c368810f135d04f600b851308a604f2087d05f134102b600780ad021e2c0c00b80eb02ee2da2087c4d709de143c3c786d10f0a1c0c3c18d8106ba401428a8d79066a0ce40ab813b0bfa281a056c1b31326003c00b80eb02ee2702007c1b9015a2e1c0568b850a121aec056810f002e06cc5aa89b506ba086c1b68b37058e003a087c1b9015a2e1c0568b85015a36b428486bb09ae005c0b284a101b6003e5aa8b0d001e043c5bf4165815a02d60d989b4815b06e405a8bb7016a02b40d984d716fa274c77184ef06d63c8c06981cd02ae0ce40d840b5837202d20adc4ed09ae056a05ac0ad016a005c0d984ed09ae2dec4e8835d0a1e1e0c4358bfd169902d605684d709da005c0d9850f0f1e1b443c287030f061efc6c08fe1051603fc0d0837917fa3a0c7fd827710f62cc405a8b4702e22be40b28b40834326bc20a88eb058e264a056c1b90159067e27384970686124a09ec0c5137902b60568bb7002e142435d810f015a04bc28987850f1e1c0c36881b301bb2df426b801706ba08bc0cf83931e9235e419c80a9027628d42028b22815b005c28486bb021e02b40d980dd09ae27445bd80b915d903762298b98815b13b426b80ff0366143c3c187850f7e1c0c05680e91e4640747fd80db016a06ac58140b58f7e360434084d706c21bbc7fa81c9013600c409e81a0815b13b4287878f0da21e0c3df89af033e207402dc0dd1325003e32484d709420d742768681066a23ac5109037023e3bac3a980ad016a04f402d8e9f0392003a0d5c1ff0353135c02b41a18ca217fa0cfc22f1ff1067618d8f9c83330ddc3408268830f02ec1c7416b870e05ac789417789ce15642e0831282d72d2c130819881830e2c0608bdf03be10f42dd85cb09a200046c5414187063ee2097c3a9173503a61b5812e81830304074400385ae000a07ec195049503be319845a81cf07fc55440ab84ce02aa06dc2d701b9003616b800c817702ec12f40d180860f9c6c4848900ca22dc2af8de1077d015e1b49050802f02ac02b801701a201f47ff84e70a7605ac0a084ef01ce036c1bc84d70076402419e83c5094203ba06dc0ab02d6015c00b84e70a76034403e814109de039c7ff84d7007614443c18c6501b6)))) (q (q (q (ReplayFast.packedGroup 6 0x135c1ba80b312a6001c250895a817724c40828b30816f17941c58c16800f001c05b803b14f2031203cc07903a20b2468081dd03dd001e0018017016e001c49080bb073229e44c940bb800e2c4458140b78006001c00d80b6800f005c0e18006801f0aec4bf40078006005c05b80eb000e03ac05b80171622003c07680b305c6135c27382d71fee1e3c368817b017621cc0748b4c81772c4405982e31fee1e3c368817b001e02ea076c0b305c613ac26b894102322d8a075c0eb002e003c16e8d950bee33045d140eb801e2c4405982e309d62e8c19e8352817705dc499400f8006003c06280eb002e2c4405982e30176003c27380c501da043c22b817714f208f40b8410f85ae144c15a87850f1e1c0c368817b01ea03a4082cc09167903d66048ad681db003c58880b305c602ec1ac80c509ae03b40a340e984ba30441c681931b0603f46f580f501d103b60bb8a79076d02ee00780c5017603ae00b8007800e0c0a05dcb11017621bc28987850e061fdc5b040e98f5e1a4c3d08a8081bb0d8456040cf8fee2ca2007c003002a13ac3c687850f1e1c0c39c86d1019e005c7fc8345066a0d6400785cf1b2a17dc17281d3051202a426b8f48801f3fe41b480c514f2003a067cb1101d62da2062c003016d029e24780a6818705e47e440bb962224fa05bcb111bd902ce0038016815b10c449d40a78f160824209401585ba005a007c4eb09ae085c00780cf0029024e2bc8322810f33045b640818e9619f202dc95d061624d202cc4571379015e4a682c51261005656c815f15a9003e488815f121100264e08cc11325000e0dc8017018a005c00180ed1f320974007800909de135c212805707aa024c232812b01520f1402c83790a1e3ddc3c180150ba60bbc184401589ae1e1438186ef15e6095c08d4003802e031400b8003001e070c5be8057001e002427784d7002a143c3c187bf078a016a00ac01500ae11940018093001e002400b80b318d602043c183a716e10206082885e802b000c02b80170386119405d801480af015c0078003002e070c5be405780120de400784ef09ae005c0408511200e015c3c1861f09fa163437483cd079e1932040cb6108a62d5202bc00f001213bc26b85110f061efc02b805b8c762dc202bc00909de135c28887830cb2217a007c009002e003c02b80c5002e000c0768f9906d6135c02d809308ca1d3c09580a901663d2438087bf010e019c5fe8080810f397c63c83a480b7005c21280171f320a2c1ae84ef09ae03fc02d8087025e22d405b8510810f0a2c27784d701fe1a04287836b06ba080202dc4ef16822e2c5c08ba510d6388a02bc017001e0024062801701da02ec26b80570126119409580a91e921c046c0851502ae050c3bd4057802e000c05d805a801f005c06280090006005c0e180a7001e0dac07f80ab00ae0d7404980e881032c8c1998a3480af04bc26b805703fe002c56e400f802e000c0538451015a070c05d800f002b050c040400f802e000c70685c50b96183422881c3034604bc0cf847508e6004c0c380c901a6021c0a786d90322003c30f80150cf63b6c642872a814f000c00b81c309de135c07f8ef30a221e0c3c280a71b021c0c28a8f491af204b405480310276030c06e80b90562101451a40dd89de135c28887850e0635e47a480310f06360428a812d1de60d7406180b9164605b45d240c390b217fa059c1e702ce36bc0f283c2815b0dac2778003002e202434f813b0296024c6bc83cb0e0221f46c0869c814f005c0018e0d0b9e18343c187851b021c0c28a8d7902ae04ec24c81910ef6083a040ce0d0c1a139c24c8497076211d40c38012801306cc00489ae80b70974007802b09ce383411f889907a21912004c017018a020400b8f990366002402d83c51f7d016e26b809301da119409580a91fb63d22004c01701023e640d983010102002426b8017000606cc02d85110f0a1c0c6bc813b1e9202a4076825d084a1d6414280a709a231d2053c9930f1e1b443c28703184205ec4cd4009802e031400b80811f3206cc001800909d613b47df81ab0d3d002604081b3014e135c04980ed08ca04ac0548f490e021efc00b8f990366000c21280091c1a0bac13f8c3102ce397c0a685d30a7a2652053c01704ba000c26b805b0a221e143818d790276003a040c017018a06cc4d780170366000c0e18301002e06cc040800303861e343c28703014e1e143818d7902760d743c18003131227044e9819918420b0c63a81ac814f13ac4e180db184206b2040c003002e06cc0e1860d09ce020405387010f7e262415889d3041a25ba053c4650126135c7a48d79015204ec0958499092e0ec423a81868103005c0d98003038608bc26b908f0d3e06b47df80210a22016e4de84531369008600b8e0d0c1a0d743c187850f1e1c0c3688d79072604ec16d82d905be003c12a827b186e1d22007c60d047e1262001c1b9001e2dec040800f0372008405684ef09ae000c2874021802e109402d400381021e0c6c084ef034e055c3c287030006024c6258d78801f06e400b805b1f32005c02d825d0042000c0498509001e02cc35d80a7018632fc15f82ef01da397c3da90688187030404040a7801e020400b805b09ae0b1c10980d31dc6029a059c00f002e020402d80030126142427390550d761a442e28bf10166) (ReplayFast.packedGroup 6 0x6c1b680d509ae008400185430c5a1f0c08890068007005c010800d0076002412e8003002a1db402880070a1215d459e86290175008600d84d7002e003401d800904ba00543b680d50042150c3e187031e9202a46c88c0a8043005c00d836d001a035426b84a10076002412e8003002a0e243b689330c1e2f7c5ee88d505da30e40b990330095006e00d84d7002e003401d800904ba00541c4876d032603542758051000e14242ba886f0a221e0c3c287bf0e06150c2968cbd010a04ec19f84a10e36401c07d82ed1666174c30f81730c1e0aa433d8bdd08960bda00dc00d007600240018051127d005e00b84d7001a035427580030076002402880070a1215d406d8b9b072a15ea00bc00d007600240288086802b0034001803b001201446f6400d801a005426b84ed0a1e1e0c3df80d50a862be400b800917ae264c004838304ba056a00ac00d000e2c8a006c003001a006c00a800906fa005c06a825d09ae0e9c0ad87830f0a1efc38185430dde02a46cd85cf004234540da8998804306d44624015802a003400d801701aa00841d38d150f061efc2a180df1679008600b80d509da139c26b850f0f061e143df87030a86249c7fa836d1efa12d409d861f0c1a3b1c70684970cf6171401084730b31006e004800d002a005c06a825d09ae0e9c3c287030dde02a40348009002e135c06a83a70f0a1c0c7fa813b0f0609741c184e7000e142406f805b1a2a006c76b86bb0d26126402f85c5092e1d2c239867b0f5e04fc2bc859507e637740598e15192e25a200dc01701be002412e838309ce1a3c34886070f5e085470a8bd70036269a02dc0170012135c06a83a70f0a1c0c06f8ff502761e0c12e838309ce142402d860d1c1a017c24c85c5092e1d2c239867b0f5e04fc2bc859507e640242358ddd0166385411988bc80b7005c00480d5074e1e0c12e838309ce001c28486bb0d1e1a4430387af042a385402d8a5317ae233a02dc00917ae231a006c01500c2135c0048007002e035427583a70f0a1e3c38186d10dde02a40068fff1b36173c02d87f7173a2cfc0fc8db280b7016c0da88d0801b001c06f800d02f62cfc604893480c3002426b8015002e035412e83a70f0a1c0c37780a900c201a66cd8e330eb217141ab80c9042a178c3764061802e03541d387850e06001c06f80e90fee2e6a00ac01509ae13ac28787850e060184004801704ba173c6be86ee80c3135c03684ed0a1e1e0c3c287bf0e0601841b68f7d1eee187c2e9839101aa150c05d8009028208541c1801706de09740378deb0f5e0a142ee828280c3035426b806d09da143c3c287030f061efc2a1806900fa00241be8eb30012005c12e84d709da143c3c1837d0e6e1efc2a181b500c234544cc407d819e02b2034c07d09ae01b4276850f0f0a1c0c3c18009036a355c6658069014a34544db407d801214245fc406d89ae035427580c50a1e1e3c368806d015605ec03e800702d22d0a03ec00701aa031426b84eb0a1e1e1438180ab073201f45eb800880db135c06a84eb0a1e1e14381800700da06d403ec7f7137d01b626b80d509d6143c3c28703000e06143fb8b8c80b30ffc74a401b80b20db4004871b0ba60af43c5896e80170af45124009817201b4070800b0036002406f807c8037135c06e400b81fe00540058009003605a456e40dd81fe13b400580090036085c28887850e0603d406e40e18016000c48740d580060052036c0e1001702e403682b5001502ce0ba83228017002c004801b01fe005c16e80df02d22da2005c2b50016002400d8d1516c101b600583770006005c16e84d70942002400d893f12b201b449887a301ee03c40b4894d0c1a054c44c8f190efa010c24c4087800e2df2006c007000602cc4a1400b801a002400d82d7002e000c16e808707220da406a82b51d8e002a06ac0d505b9021e0048087036a005c06fc0070a1209d2043c009003602e4001801705ba001c44b8086801b003415a80db800603a206ac2b5018b001c0b48950817306d4004400d800e000c00b82dd09d6002400d800d036a02ce0038003193e2d9426b817f0ddd02ae275800700062db464f8145080500360da89428013000c004400b800e250c492817112b90026004800b000e274c006898901560ddc26b8125000e274c16e8ec709422742004c00b0156001c4e9898906ee005c4e084d3000e274c16e8d95094217dc4e88867001102ae055800b0166271c00389d3001a01644c48377137a1354803862d13423c5c68a89928157002c05989c1000e274c4c48377138e26f426a84a113a2003402c90070c5a268466387850e0613b41a98cbd132604ec81e400d919a002e005800d01b602ac83f8d810f060e9a055c00b01b6001c4ad800d03f60e9a005c0b9001602ac06280150812035456e84d706f212845768ec7002d03561bc868109de134c23782e1203a3ddc68b862b01aa0432062c0e10157037c005c90f1242005407480b906ea135c25089590156005c8268ec7127e002c4a640b9817203140708ad71a2a07fa070c00715dd0316059907f1b021e0c36d83a7172102e648780c512b202e449f8fff124206144a640b99292005c059895309de13540748c5101c202e44a690091c1a18342e282b11262172c3a58d2111c903a6003895a818b02cc4a98007018a244c10b8270818b)) (q (ReplayFast.packedGroup 6 0x2bda070c0370722197406d40df97ae06cc0158007036a0ad400d40dd802a0306014802a809713841ff804a815f099c0578944809b1d8c401804d200502ce26f8744813708443d787a0811317246784009836e06d45fd800900b6006a040c3cf012d00260db81b30011017e2d183c70b5100c67c583bd1b120c5a011c0fb01be06ec01580891722017c07d8b61173200c45cd8081167a026c5c587cd137a0e3401140819a9603ea018c0b3015a0d74278862300620cbc15d82b501022cf2044c02b01f62d8402f8b9901822e6c04480b3015a0d7432484f5167a0ad40be82c915ae3c1c2a2861f14460ce401840c181f62d842fc884481670b5c05980c101f502ce05680fb0376017c07d802b056a0af456b8a23016617e45cd40b397320e4407d88eb0ea61d543df870318422e2c04d81b7026a26f2045c20907063a0c045827681032b5c0338a8280bf03ec06e80ad09c61ad406f8b6101660c140dd8b8b0056020459e817d0576017a059c0b301c22cf2059c0fb1722037c0db89bd01ba02b40598edd1715038606f8b6101ba02b407d81b7137a06ec01586b509c604045cd80e1171630843808d811d060aec0ab805f80be2a0a070cf8d01f5037e0de80fa8103020407d40dd9f4e03ea059cb61016603ec07081bb005502ce06f80ad016626f406e86851721037e07d836706ba18548468b9101be38aa070c329065a02b451181510c2a40cc15d8a8281bf360407d876b0111037618280fa816706dc07d409b96c22cf45cc809b015a03ec059812b173612c404440b381f606dc4de864906162e6c0598b9081372cf470c8b9901f602245b0864902562e6a044c1b71379015e1b68f710f8a1ddc278846f1a1500c61b68794805700ac46681b7001100ae00481bd0062002449f835900ae256c27a802b12b20cd4529811f051e05744a981570c3e10644a6402b80121ad402b895b127e00c4004802b12620ca43db8953060a2534040c2e90bee3e12015c02b0012138c02b895b006230843808d811d0609dc0ab80d300be0224809405f8a42017c299863f0126020202bc0090136254c02b89590c5e078400486b1054e0d2c27180ef01ce1a4202bc09b12a600c400486ad1c2602cc02b409b801224fc1b580310136256419a830b02be24c44a686ad10c223e40f081830ad2252204dc0090062040435889311dba00ae015894c80630374070895b06f213d406f8959015a00243f3864906ba24c407488e506723d1c147811f0ea6187c31181571b021efc4a982770832253426d8a21206e207c018809b0ca2243a074c0e911f202b4070895b01be2564324893105920d7403b8f6b1f2a243c30d813b0dbe30d44a640e981c2256c06f89590c9224c405682b711ca01dc156890e81c3002405681bd01c2037c4ac84e30d5a17e4348861b0c12352c4a689310f9a254c0f080e780121ab413787ae81c30024271907481bf02b47d3800881bb24fc0de800881b7036c00d86b701d9036e35c86b516f503060de8b60816b251c053cad1056a2d52045c0d302ae2ce418e841d198901861dd837e8043117c2708427026100367d98ec2800b13847774001800a105c1aa80010b7614c2001c003002a0022001c01b001a022c0308003056a03040538020801b04e4006813901b6037409c408b811604e405a80dd802a043205ac0b5011604e406dc32f002a04a2045c08b027a0182060c105066a039a045c015016a043419c810f0592022c0e08385043230341088125055a04647b58bf7111902d609e811c815b02b40708992815b02d405640b388e2138c27b834f090a0a3426785b319062fc42be904e815b02b449080e91606037c07480b3015a03046e28b2281831a5406040b38166036c58c80dd14aa04fe1e6801681bb02b449080e905762c0a06dc0ad124203a4581836b027e2c8c0a08e1f0f261dac0698af901ba2aac16880da828303a458180ad12421c3c3818c0916260cec059413f89e602b449080e9160602cc27d813f0e1e1c0c6048b130282138428f41418e1e1c0c6048b1308be02ca09fc0ad12422f8c2f8400380060f82014c003005104f6001903a8273000c4e7412f800636fa095c0030ec104a6001892e824b000c486411d800624f208dc0031751046600188f6822f000c54c4111800628b2087c00311c504360018956820b000c57540fb80062e5207bc003174103d60018b4881db000c5d940eb80062ed2074c003037a2c72052c0a51b0d02d60018b1d016a1ae458140b580062c740708993072202d435a8b2081c3000c0db8b1c816b02b40018b1d016a1ab459140df856a2aaa06ec2bb14a902d605a8b0301ba2482060cb0316462c8449080c101bb0ad415d8aab14aa26ec06dc2bd140d03560a8861b092d033e04e81171891006600c8407023903266a68f2f19a5031627186b50a3d005e27180168177377441c8f208173000c4e540b380062c72056c00303762c72055c003037600a2052ce2f093900ce01985f70ed2107c6b640899d0a0782043c05116f501f61a0807d1ab60f646a8407d87ba3d4a036c4c51c3901a6371810b02263232030c003123e24f419a8956806f000c01b405b80062f02028c2bb153d012e27c84ce80770db47b840218006213a00dc00316ed005e35a8520802b000c044400d800632ea004c00312a9001e5748003802e) (ReplayFast.packedGroup 6 0x26ba01ac06900b601d4755810f04ba0a7c1c5804700e601e4112803500d5016e03a8eab021e097414f838b0546174c023807300f2042c034822700b600d44b8805f18da286a039cc8b0216327202dc22505fa283a01ac0751d560a8c01a8002808f3aac0398069047201dc03a810f04ba000c03c810705460a7c1c5806b006b043c2be801680173aac005803500ee043c02380f3089a01d412e82a11dee016c03e85cf047d016e01a8003191e16a2025cdd70005011e03b8075021e097400580ff1e4e0a0201ac07700ea110405e400b800601dc03c80ff01520284069804b006a03347239093102e011470d80b7008e114402d806b0a32002c05280ef05c5002e07f80790142000c03b804b008e002c0698817019a424c70d80b70152114402d806b1c8e0114024851d1f0617dc05d80ad01960ba450740cb942203740458cf480d7017c4b28a091436316450c405f946a283c4b786491465011e07f80790142012c06580cd1c8e011c02490931c3601f400184f905061544062805e809701dc02580c7021d012e07f80a1000601ac025405b857a016c4d7811516f903be51a8a0f18a225ba025c0cb013a0094077804a819700f45f740a181fe028401e8ef4814301dc03a80bd00ee000c089810f09f2042c08380ff1796028427080a6814313e405080c501b5028684980491e5e032c08880a10165044e03b8c91022601d467180bd9d5602f2088c4f91d863b0203ac0ff10ee01d2087c1cf057a0ae4539400b80162da2086ca3300ee0af45bd4105808600a206fc043077a137c7bd4075942e037c015405b80ea016a080c45500b503ee1ec805a81ef0f5c02d40f58746016a078c3dd00b5035627380d481cf02d434940bb9f4e000a025c1950095005600a805c80e311ec075404f9da200762708002802b013c2c380bb07c6158c2c28dc901ce03cc00e83c301e20054038804f003a158c1e185870b0a372405d83e301ce03cc07a8dc302a639042458311032103d62c3829d090603c622380ed89be000a00ac01d0ac6013c1e185870b0a372405d83e301ce03cc2d380151c9a03b414e8f3702a2120c24b40ed9e2e370a00ec04f0b0e03b42d380150096013c2c385630b0a372400e80ef826e04ca00ec563009e161c2c28dc901760f8c07380f300e200940788563009e161c2c28dc901760f8c07380f300e2009405180ed0b4e005472684f9075606f40778c4d05360072077c4c9032212a40c48ec91f1d03b6027858701760f8c07380eb0b9e0e6a075c04b0005039e07f804f0b0e1614038856301ce027401280eb08522764223847b089a1a8a075c0ff1c8d03a6221800281cf013c2c385630b0a372405d83e31e05038e76480e189f2000a06fc2bd05662b2206eca13028a280202fc05f00fb01f41fb805a81b7016c2d4807c816b138c001408b8742016e02d8b5500ef06f4001405b80b602ac1c880b480b7000c2fc805b170d0176055802a80b7000c055839100f201dc0458b7f136a01745c080030156016a03bc07901b62e140558003128e26d432482b5166e2b448368753057a23ac50f80770159036e3b98002801b117c0108ecf001a110a053c3ff1b2a173c7678eef018e37bc0184079836e000a02ec00308121a545c2805d166e1894628854d05c61f1c38a8e8302ae106429785811d52013202ecb850006029c060875300ba01e44758b5480f30304380807911e2246449b82b111ba3e5409d87e280f3036436c861f0c460b8c0be841880bb2b445c28003014e0304380838301b601e46048afb00ba29a203cc2f911e201e448c40db970a000c060875301b623ac49b40db80062e1406087010fed030627a83791b021efc741869b1ff6055c30f841905c5029e0018f2b0eaa1c3c3e18b85014e3a0c0ab84f506f23fec34d861f0c4a106459b81bf16a621e415682b716122b3c0718a1c814f3cac3878e8302ae1f0c27a8379170a3fec34d8fb10c3e18942e98419166e254c5f18acf0572337450e407980ce2cda02ecbdf00f1016e0458b850ff2136c3248b3700b61c047a480a700de017405c89191b1a241205cc0b10045016e5c28649166e153c665805b1209022e34a81b7037626d4045802a815f12f480540a7815e0482045c023170e03fc60487011b02387c15e8ad1143e1ad4271839101162cdc3b582e3027e366202dc391014d00de7908fd480530efc80a83bc803736242af881b1bde10041df400784ba02da001c00701ba03d4014801b06ce030407f80370006422c011805b057604ba02dc029018203fc0038037002a006c00180ad01ba03d41b3908b004603b416280f700b60af415d87810222045c2c5853f1b2900de355803680532c44003c0dd01ea03ac003811b005200ac2a187c90da202e406e80f5003600540bd80ac817303ac003811b036a037407a8c510171001e014802b006e037c00380eb01ba03d400480b9002a02b40e0839106fa36f406d40df81be00a401580d9001202e206fc0df003600a415a802a81bf03ac00483910172037407a8029005600dc62c80da81bb037406f8029038103760dc802b006e037c05c80dd015a038407680e701b203a40758e1f0db21c3c30f86230e0615c46108c4301ed03a601586af006d039e01b80e70d5e03aa073c00701be02e406e80ad19963a1c38081110fee008c15c811704ba))) (q (q (ReplayFast.packedGroup 6 0x10e02c8043031e02bc07f80de808702cc02c800300860efc295832480b30164035805f00e632e202fc05f01f60434051801d1bed017e07f806c80b3110405580bc80ab2a8415d8b7c807302ac0f040158ab60152002c039043e197c0028015045100e600a821f00b2088410f8059003600542bb8e3507da325a00ac21f002a197c10f80150166038400d8551018a3a4200ac21f002a02cc070801d081220cc002801b031e063405186830072344411a8d42807308c411d8d191a0633cc01c8d26800b02ac0024015802a016600d8733009501360018df2807f010432c403d8b023aba01bc077005f02ac171402d8156424c1e98de70a563e8403e80cf007a0442014c00300f9009e6ce80fc803700740598eee802f35bc6ac80f71ac9002607080a2800f1a0c00380b7001214ac2ad807d00ca000c1e94009800e024c05b800900fa37747728f4d0f7a3a6402684bf00220f4c76180ab204a113c03c8e1b0501002605580370012000c73b40098ade001c33d80b71cae045c0c78499174633dc2408d4c800f15dc054806e800b010c03283e7012d000e00183c5002602ac03b80068007000c00480b30009002600180b30006007407d8083116e00bc000808d00ee02ac00b80fd01a211e425380250cf600cc05f8087005500160008005000702ac004809b016e0234041818d00ee03ec01383cd004a000c00d4027813603ec21c82fe8037033402f4009815600ac0c78095011a00a401680090045005e07d811901e20162004c4090122000400482470036005c144401b812a000404884091aa603342084017802e3122004c0950812354c0008411012a006c2048d53007e0024000844d004e02540808d4c804f024420480cd04ce312404c86cf012a0404046821f01ea022c4e08ce301ae03640318d31038a15ac10287231bb6149c0138d1b03c6055467b812d205d018e6248063002d00fe04a81011ab5006e04a80fb007e025408080910812312400d403f82021024203844f019e006e0588cd2803303ec335803f031e062c0a78e7f0b020f1404f801b00fa01341e78019113100fe1e28471207219ac05580ed013e041424880a1007d0006065800108ee0f340444119803a065c6cb40cb8196046403b80ab0b7604741e2811f013e00dc72b8b6302b211f2065c0ab0056046c1e280ca8237046408d83c5013d046e083811d023604641e28e570026008c090c36b1812422c3808bb71cf22d32000c3ff003a02ac07d83cf0002133a08dc0790236041c4e9411f81da11c41e28f50823b03ec34180b50145046e03c8077135e02ac015836d023201e408d89d12116003c3f8832f066a268403380ac823701e401185cf001d002e3df8fb10ba6002a08cc0fb0189045e6b08d6b01ee3552003c0070055027e2bb806e802f033404f82828007005c0014105820a000a06fc0df0005044608880028017002c00140c18182000a006c00d000504563798002815f02bc00140298052000a026c04d000500860108002818b031400141138bf2000a087c5250005043637b8002821741b400141079a6a000a07fc33b000503f6098800281f713dc00140ef8d5a000a06dc6b9000502ee23480028167117c00140a98d6a000a051c51f0005026e28c80028127145c00140818006117c27085c9075901fe21f863480eb3a6c001406f81761682036cde700223b4a024ce1d07921502020c4630005005e7c186910f5e17a4431401382fa000c0098017012606f422f80ab00820e0c024825d1b99012609380691c721b4a020c0030026146422f80ab0aaa05f40fe81bd09fa07840378f830d221ebc2f4806c802f000c009845f015615540be81fd037a190475f86790aa6169459c801703c1004e0018c8f002500de065802a8027004c0be800303fa06f40558037011a010401e80ef00d20a2443a8683099900fe2238049015100de0be8093002605f440a807c80270f3c00180b3015e00fc00982c90136326403f8081006e063c03a86730245026e001817d0126026c0c7808081370b2400180af007e00dc03a4013800602cc057803f01561ad400980970062036a009c17d000602cc23c802508ee06f40558013013a028c07d8285013614da009c003015e1ab435a84c9007e13f40be844f094e2ce419180131a1e3c9467740fb83c225b474240b3879e03bc05980f3832e03c60ca802481df000c27e84e30a3d02ce00184fd02fa12bc32083cf007e146c02c84ab077a101c0128181031e03bc03a403f8006054c1e7803f004a065c20380b2807f000c26f817d08e2053c01f8190812702ec07780930b4103be05d8da8803701f400d80a181422f3206ec08901cd0206164817d0dba34040dd81bd00c6396c02080811f2a0782065c101004502f63fd802a817715442a980e6816f147400140a981e600aa052c02302020172002c0050005028663480f118e501d628e807c80e735bc0788d6480d735646b280fb197101a6087802a80bf38e40f0405b97a63d1a01ac2d104ba173c07e87a0801713dc6c0824104ed001e03a800b000e043a005c05b006a002c1e28654806b000c27c800b08c60314001800b078a118c02f80351be601a40858ce9021901a6670810c80bf03fc00583c505c6016c069807900ea011c0868c771d2e01e403582bd16f9016e00184f90016118c06240479046) (ReplayFast.packedGroup 5 0x10403e83c9089a0ebc21580e48017013402481a301fe020402081070042021c00d80e9078a007c07583af1d1a17bc021803280130094005803f000f012405a8023001201bc00380e7002e027c00c85230051005e052802d19a5002e05a800b0082041c03a80db00460f145be804d016a01d406d8041020e00dc00b8b6909e601bc26e86810152188c63b8ffb0e02034c03887c30dde066c09d83c7009200c423684731a3e1cd47ae87af1ae2039c205840f0912353a018c0db01aa045455286830e2d005e02684f308de1d7c5be400b801602d40778075001603bc00b401980920062005c04d00620cbc19a802301221c0405687bf007a3fec005403d80c2019c5a7400b801600da018c36b0126008a012c0ff00ee012400e80b3000a00c401e80ef0b9e3654053801b00be36740ca80c7004a01ac04c8c6916fa28d402d808300a22f3201ec01d0b9e017c05f83ff00aa36540778031000a017406983c50092026451a805b007a018a02dc04d09e6013c02d833502062d3c056806715dd018e0268b6d034a057c59a8b0701860c6c7ca405d809200742e7805f00360ebc1ff80550102365407483c500860f2416a853501e6217403180e302920642018c04d00920ffc002801d0d2a13d42e78d950036017c2af80c7006211741e280990c463fec63b87c501a601c43bb80e900860f2429a825910ba018c0f989f680630124026801d0b9e017c063801b1b2a02cc01880a700d602643118c7718fa034c77480e8809b01e40264047808e0172034c0ab00d1029e07080a6815f02e402e40a981560302006c0ab001900860558020801f003c02e40a39e06017204ec2bd00b9026e3f8805c813302ac2b8409781c220d2049d08b00b90246604805c811f02ac7d9408d99120172043c0ab07e90216042805c80ff02ac2aa407b811e0172039c2bb00b901c606c805c80df02c402e406d81560332028c10900b9013e15a805c809b012402e806d13a2013c5db82b515da01440268023057a04844dd8a32809b2edc002810b14661d4c4dd85cf169a1c840bd804c80a3014402e404f815601b41c8804e80db01dc0248b7a80170f140054049815202d4024406b81660062030c81100b9013e089848c809301d400b4025804a217404e804e8087038405983ff003a3a8c0248a0c803f038405580bb07fe03f4075801b00f6010c29a801f00c1018e05a885280bf02cc7674059832a01c202ac5cf08b901360f180ac808f011c007878b0fe1002e01f800a808702ac60d403f816e005a015c0ab00aa00aa00bc0590156005c0268077000600fc73b807f0cfa125424640178086005c026c04d00b1)) (q (ReplayFast.packedGroup 4 0x188c01780131341000e03b8005000600ba002c04d00020014004c00100ee26bc003804d000200242e9835d00161d4c3aa87bf0e0600ec04289c7004602cc001c3c50005002e02680770002417c02389a0801301340008009013a002c039800711d61a643e1870312de25fc05681e320be0d74042809b1342008c372803480130024005c36d000d002600087530f7e1a644e940078002274a002c62313a5000e024809f0006001400c802300de005a002c0010006029403c89c1004601bc04580c8800701dc026800100f2000c4e089af020e274c039897f0b9e365402b8037004e00a2001c04900f201ac01b810700ee013400089af13a6294c0078d9f015900060048005009a001c03b8001005e000c0698c770166041c0154003803a003405980e91d86004404780650096043c03d80970029000602480b30032027c00180a1000200a407580fd079a11dc6ce80dc800f001c03680af19b1001e03f8006800b0f14004800500ee01b40208107001600ac026802f011a31da002c077000a002e04a8068800b00e407f800b0d06170c02081070036028c0268041000200dc00280d301f231dc51a829300b225b41d78c130096014c022801f0412092200fc1a30312064200dc00b0102010400d80e9078e022402c896d075e01f200dca0d00b2) (ReplayFast.packedGroup 1 0x79000201dc4d780010006013c08989888007000403b804d0012000c02080070c4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29190 : (runProg 6 (evenMask 217) (s29190,get4 s29190 0) p29190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h64 h76 h80 h92 h94 h99 h103 h108 h120 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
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
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4234,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,Z5341,Z941,Z941⟩,⟨(R u109 Z1905 109),Z6154,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u126 Z2973 126)⟩,⟨⟨(R u76 Z172 76),Z4511,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5476,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2156,(R (R (R Z6651 u44 44) u64 64) u108 108),Z2156,Z2156⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z354,Z4814,Z354,Z354⟩,⟨Z1370,Z5603,Z1370,Z1370⟩,⟨(R u109 Z2421 109),(R (R Z7313 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3451⟩,⟨⟨Z554,Z5221,Z554,Z554⟩,⟨(R u93 Z1583 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 (R u99 Z2615 99) 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4310,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z990 24),Z5385,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1963,(R (R Z6266 u44 44) u108 108),Z1963,Z1963⟩,Z3000⟩,⟨⟨(R u65 Z227 65),(R (R Z4659 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),(R (R Z5505 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2210 u35 35) u44 44),Z6812,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u80 Z388 80),(R (R Z4834 u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1409 u92 92),(R (R Z5647 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2490 49),(R (R Z7549 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3498⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5254 u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1723,(R (R Z5843 u56 56) u120 120),Z1723,Z1723⟩,(R Z2675 u120 120),Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4365,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z5424,Z1018,Z1018⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6418,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,Z3035⟩,⟨⟨Z285,Z4770,Z285,Z285⟩,⟨(R (R u24 Z1224 24) u56 56),Z5533,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u109 Z2317 109),Z6893,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩,⟨⟨(R u14 Z476 14),Z4856,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1469 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2523 49),(R (R Z7711 u64 64) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3575⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5294 u56 56) u120 120),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1762 u97 97),Z5974,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2758 u56 56) u62 62),Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4418,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z5449,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2060 103),Z6554,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3056⟩,⟨⟨(R Z323 u39 39),Z4792,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1327,Z5572,Z1327,Z1327⟩,⟨(R u109 Z2357 109),(R (R (R Z7121 u44 44) u92 92) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3372⟩,⟨⟨Z531,Z5194,Z531,Z531⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5721 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2557 113),(R (R Z7800 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩,⟨⟨Z908,Z5318,Z908,Z908⟩,⟨(R (R Z1843 u35 35) u44 44),(R Z6058 u92 92),(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,Z2831,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4254,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z967,Z5352,Z967,Z967⟩,⟨Z1924,(R Z6190 u92 92),Z1924,Z1924⟩,(R u126 Z2979 126)⟩,⟨⟨Z179,Z4531,Z179,Z179⟩,⟨(R (R Z1147 u88 88) u94 94),Z5489,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2170,Z6723,Z2170,Z2170⟩,(R u126 Z3201 126)⟩,⟨⟨Z360,Z4819,Z360,Z360⟩,⟨Z1382,Z5611,Z1382,Z1382⟩,⟨Z2435,(R Z7376 u64 64),Z2435,Z2435⟩,Z3456⟩,⟨⟨Z564,(R (R Z5231 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1593 93),Z5797,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2648,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4321,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z996 24),Z5402,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1968,Z6362,Z1968,Z1968⟩,Z3012⟩,⟨⟨Z247,Z4683,Z247,Z247⟩,⟨Z1200,Z5516,Z1200,Z1200⟩,⟨(R u99 Z2230 99),(R Z6833 u92 92),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u80 Z397 80),Z4839,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1414,Z5654,Z1414,Z1414⟩,⟨(R u49 Z2505 49),(R Z7580 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5261,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1737,(R (R Z5853 u56 56) u120 120),Z1737,Z1737⟩,(R Z2679 u120 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4373,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5431,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 Z2019 103),Z6438,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3042⟩,⟨⟨(R Z294 u78 78),Z4775,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2322 109),(R (R Z6952 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3326⟩,⟨⟨(R u76 Z488 76),(R (R Z4872 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5698 u56 56) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2529 49),(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5302,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5990,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,(R u126 Z2777 126),Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4431,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1096 24),Z5454,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2067,(R (R Z6602 u44 44) u108 108),Z2067,Z2067⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u103 Z333 103),Z4798,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1341,(R (R Z5577 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7152 u44 44) u108 108),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3385⟩,⟨⟨(R Z536 u12 12),Z5199,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),Z7815,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3668⟩,⟨⟨Z923,(R (R Z5323 u56 56) u120 120),Z923,Z923⟩,⟨(R u99 Z1850 99),Z6078,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u113 Z2921 113),(R (R Z4034 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4266,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z5364,Z971,Z971⟩,⟨Z1936,Z6210,Z1936,Z1936⟩,Z2986⟩,⟨⟨(R u76 Z184 76),Z4543,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1154 24),Z5494,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2182,(R (R Z6741 u44 44) u108 108),Z2182,Z2182⟩,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨(R u24 Z369 24),Z4823,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1400,Z5620,Z1400,Z1400⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7515 u44 44) u92 92) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3463⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5241,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1606,(R (R Z5803 u56 56) u120 120),Z1606,Z1606⟩,(R Z2654 u56 56),Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4342,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1000 24),Z5411,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1973,Z6382,Z1973,Z1973⟩,Z3026⟩,⟨⟨(R u14 Z262 14),(R (R Z4695 u56 56) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u24 Z1206 24),Z5521,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 Z2297 45),(R (R Z6856 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3296⟩,⟨⟨(R u65 Z440 65),(R (R Z4845 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1422,(R (R Z5659 u56 56) u120 120),Z1422,Z1422⟩,⟨(R u113 Z2510 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3547⟩,⟨⟨Z776,Z5265,Z776,Z776⟩,⟨Z1753,(R (R Z5859 u56 56) u120 120),Z1753,Z1753⟩,(R u113 Z2708 113),Z3852⟩⟩,⟨⟨⟨Z87,Z4383,Z87,Z87⟩,⟨(R (R Z1040 u88 88) u92 92),Z5437,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2030,(R Z6502 u92 92),Z2030,Z2030⟩,Z3046⟩,⟨⟨(R Z299 u78 78),Z4783,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1293 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2329,(R (R Z6994 u44 44) u108 108),Z2329,Z2329⟩,Z3339⟩,⟨⟨(R u76 Z501 76),Z4888,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1493 93),Z5710,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2549 113),(R (R Z7748 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5307 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6007,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,(R Z2783 u120 120),Z3990⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4469,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 Z1108 24),Z5459,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2110 109),(R Z6626 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3083⟩,⟨⟨(R u103 Z341 103),Z4803,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5585,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2394 45),(R Z7172 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3412⟩,⟨⟨(R u76 Z542 76),Z5205,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1565 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),(R (R Z7825 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3710⟩,⟨⟨Z927,Z5329,Z927,Z927⟩,⟨Z1857,Z6106,Z1857,Z1857⟩,(R u113 Z2934 113),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4294,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z5370,Z985,Z985⟩,⟨Z1946,Z6238,Z1946,Z1946⟩,(R u126 Z2990 126)⟩,⟨⟨Z194,Z4602,Z194,Z194⟩,⟨Z1186,(R (R Z5499 u56 56) u120 120),Z1186,Z1186⟩,⟨(R Z2186 u108 108),Z6800,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 Z381 80),Z4828,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1404,(R (R Z5639 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u80 Z2476 80),Z7525,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3489⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5249,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5811 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2668,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4354 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1006 24),Z5419,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6394,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,Z3031⟩,⟨⟨Z270,(R (R Z4719 u56 56) u120 120),Z270,Z270⟩,⟨(R u24 Z1213 24),(R (R Z5528 u56 56) u120 120),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u126 Z3306 126)⟩,⟨⟨Z455,Z4850,Z455,Z455⟩,⟨Z1431,Z5669,Z1431,Z1431⟩,⟨(R u113 Z2515 113),(R Z7622 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5279,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1758,Z5954,Z1758,Z1758⟩,(R Z2731 u125 125),Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4405 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),Z5442,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2048,(R (R Z6530 u64 64) u92 92),Z2048,Z2048⟩,Z3050⟩,⟨⟨Z308,Z4787,Z308,Z308⟩,⟨Z1310,Z5556,Z1310,Z1310⟩,⟨(R u45 Z2334 45),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩,⟨⟨Z524,(R (R Z4898 u56 56) u120 120),Z524,Z524⟩,⟨(R u29 Z1501 29),Z5716,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2553 113),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3619⟩,⟨⟨Z901,Z5314,Z901,Z901⟩,⟨Z1831,Z6034,Z1831,Z1831⟩,(R u103 Z2827 103),Z4001⟩⟩,⟨⟨⟨Z164,Z4491,Z164,Z164⟩,⟨Z1127,Z5464,Z1127,Z1127⟩,⟨(R u109 Z2122 109),(R (R Z6642 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u103 Z345 103),(R (R Z4809 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,(R (R Z5594 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7271 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3422⟩,⟨⟨(R u76 Z546 76),Z5213,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1569 29),Z5744,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2605 113),Z3722⟩,⟨⟨Z932,Z5335,Z932,Z932⟩,⟨(R u45 Z1879 45),Z6130,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2962,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4238 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z957,Z5342,Z957,Z957⟩,⟨(R u109 Z1906 109),(R Z6166 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2975⟩,⟨⟨(R u76 Z175 76),Z4517,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5477 u56 56) u120 120),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z2157 u44 44),Z6658,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u24 Z356 24),Z4815,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1376,(R (R Z5604 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7314,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3452⟩,⟨⟨Z555,Z5224,Z555,Z555⟩,⟨(R u93 Z1590 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2616 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4311,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z991,(R (R Z5386 u56 56) u120 120),Z991,Z991⟩,⟨Z1964,Z6278,Z1964,Z1964⟩,Z3005⟩,⟨⟨(R u65 Z232 65),Z4663,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),Z5507,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2211 u35 35) u44 44),(R Z6817 u64 64),(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u80 Z390 80),Z4835,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1410 u92 92),(R (R Z5649 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2493 49),(R (R Z7550 u44 44) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3500⟩,⟨⟨Z724,Z5255,Z724,Z724⟩,⟨Z1725,(R (R Z5847 u56 56) u120 120),Z1725,Z1725⟩,(R Z2676 u120 120),Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4366,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,Z5425,Z1019,Z1019⟩,⟨(R u103 Z2013 103),(R (R Z6422 u44 44) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3037⟩,⟨⟨Z286,Z4771,Z286,Z286⟩,⟨Z1254,Z5535,Z1254,Z1254⟩,⟨(R u109 Z2318 109),(R Z6900 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3321⟩,⟨⟨(R u14 Z477 14),Z4858,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1472 29),Z5692,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7712 u44 44) u92 92) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3581⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5297,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1763 u97 97),Z5978,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u126 Z2768 126),Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4419,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2061 103),Z6558,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3061⟩,⟨⟨Z329,Z4794,Z329,Z329⟩,⟨Z1328,(R (R Z5573 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7145 u44 44) u108 108),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3373⟩,⟨⟨(R Z533 u12 12),Z5196,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5722,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2558 113),(R (R Z7801 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩,⟨⟨Z920,Z5320,Z920,Z920⟩,⟨(R u99 Z1845 99),Z6062,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u103 Z2832 103),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4258,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z968,Z5356,Z968,Z968⟩,⟨Z1927,Z6194,Z1927,Z1927⟩,(R u126 Z2983 126)⟩,⟨⟨Z180,(R (R Z4537 u56 56) u120 120),Z180,Z180⟩,⟨Z1148,(R (R Z5490 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2171,Z6735,Z2171,Z2171⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u24 Z363 24),Z4820,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1383,Z5612,Z1383,Z1383⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7490 u92 92),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5234,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2651 u56 56),Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,(R (R Z5404 u56 56) u120 120),Z997,Z997⟩,⟨Z1969,(R (R Z6374 u44 44) u108 108),Z1969,Z1969⟩,Z3016⟩,⟨⟨(R u14 Z255 14),Z4691,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u24 Z1202 24),(R (R Z5517 u56 56) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u99 Z2232 99),(R Z6835 u92 92),(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u126 Z3291 126)⟩,⟨⟨(R Z402 u88 88),Z4840,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1417,Z5656,Z1417,Z1417⟩,⟨(R u113 Z2506 113),(R Z7582 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩,⟨⟨(R u80 Z755 80),Z5262,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1749,Z5854,Z1749,Z1749⟩,(R Z2680 u120 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4374,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5432,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6442,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z3043⟩,⟨⟨(R Z295 u78 78),Z4777,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),Z5539,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2324 109),Z6957,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨(R u76 Z489 76),Z4875,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),Z5699,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),(R (R Z7722 u64 64) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5303 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u99 Z1800 99),Z5998,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u126 Z2778 126),Z3982⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4443,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1098 24),Z5455,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z2082 u120 120),Z6606,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨Z334,Z4799,Z334,Z334⟩,⟨Z1342,Z5578,Z1342,Z1342⟩,⟨(R u45 Z2383 45),(R (R Z7156 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3388⟩,⟨⟨(R Z537 u12 12),Z5201,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1556 29),Z5735,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2579 49),(R (R Z7820 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3675⟩,⟨⟨Z924,Z5324,Z924,Z924⟩,⟨(R u99 Z1851 99),Z6082,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u113 Z2927 113),(R (R Z4035 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4267,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,Z5366,Z979,Z979⟩,⟨Z1937,Z6218,Z1937,Z1937⟩,Z2987⟩,⟨⟨(R u76 Z185 76),Z4549,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u24 Z1155 24),(R (R Z5495 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2183 u108 108),(R Z6747 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R u24 Z372 24),Z4825,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1401,(R (R Z5621 u56 56) u120 120),Z1401,Z1401⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7516 u92 92),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5243 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5806,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2662,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4349,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1001 24),(R (R Z5412 u56 56) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1974,Z6386,Z1974,Z1974⟩,Z3028⟩,⟨⟨(R u14 Z264 14),(R (R Z4711 u56 56) u120 120),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u24 Z1207 24),Z5522,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u45 Z2298 45),Z6857,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3297⟩,⟨⟨(R u65 Z441 65),Z4846,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1424,Z5660,Z1424,Z1424⟩,⟨(R u113 Z2511 113),(R Z7611 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3550⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5267,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1755,(R (R Z5863 u56 56) u120 120),Z1755,Z1755⟩,(R u113 Z2713 113),Z3854⟩⟩,⟨⟨⟨Z88,Z4386,Z88,Z88⟩,⟨(R (R Z1041 u88 88) u92 92),Z5438,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2041,(R (R (R Z6506 u44 44) u92 92) u108 108),Z2041,Z2041⟩,Z3047⟩,⟨⟨Z300,Z4784,Z300,Z300⟩,⟨(R u93 Z1299 93),Z5550,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2330 45),(R (R Z7009 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3341⟩,⟨⟨Z505,(R (R Z4890 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1494 93),Z5711,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2550 113),(R (R Z7749 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3614⟩,⟨⟨Z883,(R (R Z5309 u56 56) u120 120),Z883,Z883⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6014,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2787,Z3994⟩⟩,⟨⟨⟨Z141,Z4471,Z141,Z141⟩,⟨(R u24 Z1110 24),(R (R Z5460 u56 56) u120 120),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u109 Z2115 109),(R (R Z6630 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3089⟩,⟨⟨(R u103 Z342 103),Z4804,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5587,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2395 45),Z7209,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3413⟩,⟨⟨(R u76 Z543 76),Z5207,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1566 29),Z5740,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2602 113),(R (R Z7830 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3715⟩,⟨⟨Z928,Z5330,Z928,Z928⟩,⟨Z1860,Z6114,Z1860,Z1860⟩,(R u113 Z2939 113),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4298 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z5372,Z986,Z986⟩,⟨Z1947,Z6242,Z1947,Z1947⟩,(R u126 Z2991 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z4607 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1191,Z5500,Z1191,Z1191⟩,⟨Z2187,(R Z6807 u92 92),Z2187,Z2187⟩,(R Z3234 u64 64)⟩,⟨⟨Z383,Z4829,Z383,Z383⟩,⟨Z1406,Z5642,Z1406,Z1406⟩,⟨(R u80 Z2477 80),(R (R Z7539 u44 44) u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3491⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5251,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5813 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2669,Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4355 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1007 24),Z5420,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z2006 103),(R Z6398 u64 64),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z3032⟩,⟨⟨Z276,Z4727,Z276,Z276⟩,⟨(R u24 Z1215 24),Z5529,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2313 109),(R Z6873 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3315 u120 120)⟩,⟨⟨Z459,Z4852,Z459,Z459⟩,⟨(R Z1437 u12 12),Z5675,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2517 113),(R Z7629 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3566⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5280,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1759 u97 97),Z5958,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2734,Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4406 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1051 29),Z5443,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6538,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3051⟩,⟨⟨Z314,Z4788,Z314,Z314⟩,⟨Z1321,Z5558,Z1321,Z1321⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7088 u44 44) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3355⟩,⟨⟨Z525,(R (R Z4900 u56 56) u120 120),Z525,Z525⟩,⟨(R u29 Z1502 29),Z5718,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2554 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩,⟨⟨Z904,Z5315,Z904,Z904⟩,⟨Z1834,Z6038,Z1834,Z1834⟩,Z2828,Z4002⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4497 u56 56) u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1128,(R (R Z5469 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u109 Z2128 109),(R (R Z6643 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u103 Z346 103),Z4810,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1363,Z5598,Z1363,Z1363⟩,⟨(R u109 Z2411 109),Z7307,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3424⟩,⟨⟨(R u76 Z547 76),Z5215,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1580 93),(R (R Z5747 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2612 113),Z3724⟩,⟨⟨Z933,(R (R Z5336 u56 56) u120 120),Z933,Z933⟩,⟨(R u45 Z1880 45),Z6138,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R Z2967 u62 62),Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4239 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z959,Z5347,Z959,Z959⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6178,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2976⟩,⟨⟨(R u76 Z176 76),Z4527,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5478,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2158 u44 44),Z6694,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u126 Z3196 126)⟩,⟨⟨Z357,Z4816,Z357,Z357⟩,⟨Z1380,Z5605,Z1380,Z1380⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7318,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3454⟩,⟨⟨Z557,Z5228,Z557,Z557⟩,⟨(R u93 Z1591 93),(R (R Z5783 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 (R u99 Z2617 99) 113),Z3759⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4314,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z994 24),(R (R Z5399 u56 56) u120 120),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1965,Z6350,Z1965,Z1965⟩,Z3006⟩,⟨⟨(R u65 Z233 65),Z4671,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z5510,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6831 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3260 u125 125)⟩,⟨⟨Z392,Z4837,Z392,Z392⟩,⟨(R Z1411 u92 92),Z5651,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2497 49),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3501⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5257,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1735,(R (R Z5849 u56 56) u120 120),Z1735,Z1735⟩,(R Z2677 u120 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4367,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R (R Z5427 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6426,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z3038⟩,⟨⟨Z289,Z4772,Z289,Z289⟩,⟨(R u29 Z1255 29),Z5536,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2319 109),Z6903,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3323⟩,⟨⟨(R u14 Z478 14),Z4859,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1473 29),Z5693,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z7715 u44 44) u92 92) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3582⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5298,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5986 u92 92),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R u126 Z2769 126),Z3883⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4423,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u93 Z1083 93),Z5451,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2063 103),Z6562,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3067⟩,⟨⟨(R u103 Z330 103),(R (R Z4795 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1329,Z5574,Z1329,Z1329⟩,⟨(R u109 Z2360 109),Z7146,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3375⟩,⟨⟨(R Z534 u12 12),Z5197,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1553,Z5724,Z1553,Z1553⟩,⟨Z2575,(R (R (R Z7802 u44 44) u64 64) u108 108),Z2575,Z2575⟩,Z3641⟩,⟨⟨Z921,Z5321,Z921,Z921⟩,⟨(R u99 Z1847 99),Z6070,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u103 Z2833 103),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4262,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z5358,Z969,Z969⟩,⟨Z1928,Z6202,Z1928,Z1928⟩,(R u126 Z2984 126)⟩,⟨⟨(R u76 Z181 76),(R (R Z4538 u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1151 24),Z5491,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2179,(R Z6737 u92 92),Z2179,Z2179⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R u24 Z365 24),Z4821,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1384,(R (R Z5613 u56 56) u120 120),Z1384,Z1384⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7494 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5235,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1595 93),Z5801,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2652,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4325,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,(R (R Z5408 u56 56) u120 120),Z998,Z998⟩,⟨Z1971,(R (R Z6375 u44 44) u108 108),Z1971,Z1971⟩,Z3018⟩,⟨⟨(R u14 Z256 14),(R (R Z4693 u56 56) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u24 Z1203 24),Z5518,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u99 Z2235 99),(R (R Z6838 u64 64) u92 92),(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u1 Z408 1),Z4842,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1418,Z5657,Z1418,Z1418⟩,⟨(R u113 Z2507 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3545⟩,⟨⟨(R u80 Z757 80),Z5263,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1750,Z5856,Z1750,Z1750⟩,(R u49 Z2682 49),Z3843⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4381,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1038 u88 88),Z5434,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6446 u64 64),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z3044⟩,⟨⟨(R Z297 u78 78),(R (R Z4780 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),Z5541,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2326 109),(R Z6987 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3333⟩,⟨⟨(R u76 Z499 76),(R (R Z4885 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1490 93),(R (R Z5702 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),(R (R Z7741 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5304,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z6002 u44 44) u108 108),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,Z2779,Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4447,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1099 24),Z5457,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,Z3079⟩,⟨⟨(R u103 Z336 103),Z4801,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1343,(R (R Z5581 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u45 Z2385 45),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3390⟩,⟨⟨(R u76 Z539 76),Z5203,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1557 29),Z5737,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2586 49),(R (R Z7821 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3691⟩,⟨⟨Z925,Z5326,Z925,Z925⟩,⟨(R u99 Z1854 99),Z6086,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u113 Z2928 113),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4270,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z5368,Z980,Z980⟩,⟨Z1940,Z6222,Z1940,Z1940⟩,Z2988⟩,⟨⟨(R u76 Z187 76),Z4551,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u24 Z1158 24),Z5496,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2184 u108 108),(R Z6795 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3211⟩,⟨⟨(R Z375 u16 16),Z4826,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1402,Z5633,Z1402,Z1402⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7520 u92 92),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5246,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1642 80),(R (R Z5807 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2663,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4350,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1002 24),(R (R Z5414 u56 56) u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1975,Z6390,Z1975,Z1975⟩,Z3029⟩,⟨⟨(R u14 Z265 14),(R (R Z4717 u56 56) u120 120),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u24 Z1209 24),Z5523,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u45 Z2299 45),(R Z6862 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z446 65),Z4848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1426,Z5662,Z1426,Z1426⟩,⟨(R u113 Z2512 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3555⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5273 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1756,(R (R Z5865 u56 56) u120 120),Z1756,Z1756⟩,(R u113 Z2714 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4394,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R (R Z5439 u56 56) u120 120),Z1042,Z1042⟩,⟨Z2043,(R Z6510 u92 92),Z2043,Z2043⟩,Z3048⟩,⟨⟨Z302,Z4785,Z302,Z302⟩,⟨Z1304,Z5552,Z1304,Z1304⟩,⟨(R u45 Z2331 45),(R Z7015 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩,⟨⟨(R Z510 u78 78),(R (R Z4894 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2551 113),(R (R Z7751 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3615⟩,⟨⟨Z894,Z5311,Z894,Z894⟩,⟨Z1818,Z6019,Z1818,Z1818⟩,(R (R Z2810 u39 39) u56 56),Z3998⟩⟩,⟨⟨⟨Z160,Z4475,Z160,Z160⟩,⟨(R u24 Z1111 24),Z5461,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2116 109),(R (R Z6634 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3099 u108 108)⟩,⟨⟨Z343,Z4806,Z343,Z343⟩,⟨(R Z1358 u94 94),Z5588,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2398 45),(R Z7256 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3417⟩,⟨⟨(R u76 Z544 76),Z5209,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1567 29),Z5742,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2603 113),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩,⟨⟨Z930,Z5331,Z930,Z930⟩,⟨Z1863,Z6118,Z1863,Z1863⟩,(R Z2942 u125 125),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4302,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,Z5376,Z988,Z988⟩,⟨Z1950,Z6254,Z1950,Z1950⟩,Z2996⟩,⟨⟨(R u65 Z221 65),Z4651,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z5502,Z1193,Z1193⟩,⟨(R Z2188 u108 108),Z6810,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z384 80),Z4831,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1407 u92 92),(R (R Z5643 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u80 Z2481 80),(R (R Z7546 u44 44) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3495⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5252,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5815,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2670,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4357,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1008 24),Z5421,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z2007 103),(R Z6406 u92 92),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z3033⟩,⟨⟨Z277,Z4768,Z277,Z277⟩,⟨(R u24 Z1218 24),Z5531,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2314 109),(R Z6883 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩,⟨⟨(R u14 Z465 14),Z4854,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1439 u12 12),(R (R Z5676 u56 56) u120 120),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u113 Z2519 113),(R (R (R Z7690 u44 44) u92 92) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3569⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5281 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1760 u97 97),Z5962,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R Z2756 u56 56) u62 62),Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4407 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z5447,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2057 103),(R (R Z6542 u44 44) u108 108),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3052⟩,⟨⟨Z317,Z4789,Z317,Z317⟩,⟨Z1322,(R (R Z5568 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7106 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3357⟩,⟨⟨Z529,Z4902,Z529,Z529⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5719,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2555 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3633⟩,⟨⟨Z906,Z5316,Z906,Z906⟩,⟨Z1837,Z6046,Z1837,Z1837⟩,(R u103 Z2829 103),Z4003⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4498 u56 56) u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1131,Z5474,Z1131,Z1131⟩,⟨(R Z2133 u97 97),(R (R Z6646 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z347,Z4812,Z347,Z347⟩,⟨Z1368,Z5599,Z1368,Z1368⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7309 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3427⟩,⟨⟨(R u76 Z548 76),Z5217,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1581 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 (R u99 Z2613 99) 113),Z3733⟩,⟨⟨Z934,Z5339,Z934,Z934⟩,⟨(R Z1894 u39 39),(R (R Z6142 u44 44) u108 108),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R Z2968 u62 62),Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4250,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,(R (R Z5348 u56 56) u120 120),Z960,Z960⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6182,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u126 Z2978 126)⟩,⟨⟨(R u76 Z178 76),Z4529,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1146 u94 94),Z5480,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2159 u44 44),Z6713,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u24 Z359 24),Z4817,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1381,Z5607,Z1381,Z1381⟩,⟨(R u109 Z2424 109),(R (R Z7370 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3455⟩,⟨⟨Z558,Z5230,Z558,Z558⟩,⟨(R u93 Z1592 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2628,Z3760⟩⟩,⟨⟨⟨Z35,Z4318,Z35,Z35⟩,⟨(R u24 Z995 24),Z5400,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1966,(R Z6358 u92 92),Z1966,Z1966⟩,Z3009⟩,⟨⟨Z244,(R (R Z4679 u56 56) u120 120),Z244,Z244⟩,⟨(R Z1199 u88 88),Z5512,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u99 Z2229 99),(R (R (R Z6832 u44 44) u92 92) u108 108),(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u80 Z394 80),Z4838,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1412,Z5653,Z1412,Z1412⟩,⟨(R u49 Z2502 49),Z7554,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3503⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5259,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1736,Z5851,Z1736,Z1736⟩,Z2678,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4370,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,Z5430,Z1031,Z1031⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6434,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z3041⟩,⟨⟨Z292,Z4773,Z292,Z292⟩,⟨Z1278,Z5537,Z1278,Z1278⟩,⟨(R u109 Z2321 109),Z6946,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3325⟩,⟨⟨(R Z483 u12 12),(R (R Z4864 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1476 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z7716 u44 44) u92 92) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5299 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5987 u92 92),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,Z2770,Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4427,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z5453,Z1095,Z1095⟩,⟨(R u103 Z2065 103),(R Z6566 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z332,Z4796,Z332,Z332⟩,⟨Z1330,Z5576,Z1330,Z1330⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7151 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3382⟩,⟨⟨(R Z535 u12 12),Z5198,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1554 29),Z5733,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),(R Z7807 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3656⟩,⟨⟨Z922,Z5322,Z922,Z922⟩,⟨(R u99 Z1848 99),(R (R Z6074 u44 44) u108 108),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R Z2835 u120 120),(R (R Z4033 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4263,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R (R Z5359 u56 56) u120 120),Z970,Z970⟩,⟨Z1930,(R (R Z6206 u44 44) u108 108),Z1930,Z1930⟩,(R u126 Z2985 126)⟩,⟨⟨Z183,(R (R Z4539 u56 56) u120 120),Z183,Z183⟩,⟨(R u24 Z1152 24),Z5493,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2180,Z6740,Z2180,Z2180⟩,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨Z366,(R (R Z4822 u56 56) u120 120),Z366,Z366⟩,⟨Z1385,Z5614,Z1385,Z1385⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7495,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5236,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1604,Z5802,Z1604,Z1604⟩,(R Z2653 u56 56),Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4341,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z5409,Z999,Z999⟩,⟨Z1972,Z6378,Z1972,Z1972⟩,Z3021⟩,⟨⟨(R u14 Z261 14),(R (R Z4694 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u24 Z1204 24),Z5520,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2238 u108 108),(R (R Z6841 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u1 Z420 1),Z4844,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1420,Z5658,Z1420,Z1420⟩,⟨(R u113 Z2508 113),Z7591,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩,⟨⟨(R u80 Z758 80),(R (R Z5264 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1751,(R (R Z5857 u56 56) u120 120),Z1751,Z1751⟩,(R u49 Z2693 49),Z3848⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4382,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1039 u92 92),Z5436,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2027 103),(R Z6494 u92 92),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3045⟩,⟨⟨(R Z298 u78 78),Z4781,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),Z5545,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6991 u64 64) u92 92),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3337⟩,⟨⟨(R u76 Z500 76),Z4886,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1491 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),Z7746,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5306,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6006,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,(R u126 Z2780 126),Z3989⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4467,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1107 24),Z5458,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z2084 45),Z6618,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3080⟩,⟨⟨Z340,Z4802,Z340,Z340⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5583 u56 56) u120 120),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2386 45),(R Z7169 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3395⟩,⟨⟨(R u76 Z541 76),(R (R Z5204 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1564 29),Z5738,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3708⟩,⟨⟨Z926,Z5328,Z926,Z926⟩,⟨Z1856,(R Z6098 u64 64),Z1856,Z1856⟩,(R u113 Z2933 113),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4278,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,(R (R Z5369 u56 56) u120 120),Z983,Z983⟩,⟨Z1943,Z6226,Z1943,Z1943⟩,(R u126 Z2989 126)⟩,⟨⟨Z190,(R (R Z4575 u56 56) u120 120),Z190,Z190⟩,⟨Z1167,Z5498,Z1167,Z1167⟩,⟨(R Z2185 u108 108),(R (R Z6799 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3232 u64 64)⟩,⟨⟨Z380,Z4827,Z380,Z380⟩,⟨Z1403,Z5638,Z1403,Z1403⟩,⟨(R u80 Z2471 80),(R (R Z7524 u44 44) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5247,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5808,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,Z2664,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4351,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,Z5418,Z1004,Z1004⟩,⟨Z1976,Z6391,Z1976,Z1976⟩,Z3030⟩,⟨⟨(R u14 Z267 14),(R (R Z4718 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u24 Z1212 24),Z5525,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u45 Z2302 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z447 65),Z4849,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1428,(R (R Z5668 u56 56) u120 120),Z1428,Z1428⟩,⟨(R u113 Z2514 113),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3563⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5278,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1757,(R (R Z5870 u56 56) u120 120),Z1757,Z1757⟩,(R u113 Z2719 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4401,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z5440,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2045,(R Z6518 u92 92),Z2045,Z2045⟩,Z3049⟩,⟨⟨Z305,Z4786,Z305,Z305⟩,⟨Z1307,(R (R Z5555 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7017 u44 44) u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3352⟩,⟨⟨Z512,Z4895,Z512,Z512⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5714,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u113 Z2552 113),(R (R Z7752 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3618⟩,⟨⟨Z900,Z5313,Z900,Z900⟩,⟨Z1830,Z6030,Z1830,Z1830⟩,(R (R Z2812 u39 39) u56 56),Z3999⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4487,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1114,Z5463,Z1114,Z1114⟩,⟨(R u109 Z2121 109),(R (R Z6638 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u103 Z344 103),Z4808,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5593,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2409 109),(R (R Z7265 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3418⟩,⟨⟨(R u76 Z545 76),Z5211,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1568 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 (R u99 Z2604 99) 113),Z3719⟩,⟨⟨Z931,Z5333,Z931,Z931⟩,⟨(R Z1870 u108 108),(R Z6126 u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2946,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4303,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R (R Z5378 u56 56) u120 120),Z989,Z989⟩,⟨Z1962,Z6262,Z1962,Z1962⟩,Z2999⟩,⟨⟨(R u65 Z226 65),(R (R Z4657 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),(R (R Z5503 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,(R (R Z6811 u44 44) u108 108),Z2189,Z2189⟩,Z3242⟩,⟨⟨Z386,Z4833,Z386,Z386⟩,⟨(R Z1408 u92 92),Z5644,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2482 u108 108),(R (R Z7548 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3496⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5253,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1712,(R (R Z5839 u56 56) u120 120),Z1712,Z1712⟩,Z2674,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4358,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z5422,Z1009,Z1009⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6410,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,Z3034⟩,⟨⟨Z283,Z4769,Z283,Z283⟩,⟨(R u24 Z1222 24),Z5532,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u109 Z2315 109),Z6887,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3319⟩,⟨⟨(R u14 Z466 14),(R (R Z4855 u56 56) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1468 29),Z5679,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R (R Z7705 u44 44) u92 92) u108 108),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3572⟩,⟨⟨(R u80 Z823 80),Z5284,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1761 u97 97),Z5966,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R Z2757 u56 56),Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4410,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z5448,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2058 103),Z6546,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3054⟩,⟨⟨Z321,Z4790,Z321,Z321⟩,⟨Z1323,Z5571,Z1323,Z1323⟩,⟨(R u109 Z2356 109),(R Z7120 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3359⟩,⟨⟨Z530,Z5193,Z530,Z530⟩,⟨(R u29 Z1505 29),Z5720,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2556 113),(R (R Z7799 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3635⟩,⟨⟨Z907,Z5317,Z907,Z907⟩,⟨(R (R Z1842 u35 35) u44 44),Z6050,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,(R u103 Z2830 103),Z4005⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4503,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1140,Z5475,Z1140,Z1140⟩,⟨Z2136,(R (R (R Z6650 u44 44) u64 64) u108 108),Z2136,Z2136⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z353,Z4813,Z353,Z353⟩,⟨Z1369,Z5602,Z1369,Z1369⟩,⟨(R u109 Z2420 109),Z7310,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3428⟩,⟨⟨Z550,(R (R Z5218 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1582 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2614 113),Z3735⟩,⟨⟨Z936,Z5340,Z936,Z936⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6146,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z2971 u62 62),Z4206⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29190 ok29190)
