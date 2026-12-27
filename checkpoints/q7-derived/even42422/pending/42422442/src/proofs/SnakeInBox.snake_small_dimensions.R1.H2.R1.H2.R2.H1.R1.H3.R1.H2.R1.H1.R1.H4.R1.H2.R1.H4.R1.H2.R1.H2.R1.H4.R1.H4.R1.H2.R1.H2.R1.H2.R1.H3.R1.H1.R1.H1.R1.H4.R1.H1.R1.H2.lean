import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s23315 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265105198911463276568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 13154607172) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890756684) (lf 129757942218856) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 17248985321)) (node (node (lf 11610988683) (lf 10603642910) (lf 11610988683) (lf 11610988683)) (node (lf 132504104607917) (lf 134149546344456) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810643) (lf 882802289357127728) (lf 1810643) (lf 1810643)) (lf 3490079)) (node (node (lf 117110136316053) (lf 954858784151896110) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 1044953870201847820) (lf 1564861) (lf 1564861)) (lf 15638241477) (lf 3457393)) (node (node (lf 8117414155484147122316) (lf 8855446067257749012544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 972885281718435862) (lf 1613893) (lf 1613893)) (lf 1958063) (lf 116561319460918))) (node (node (node (lf 872488965) (lf 7527055294175667142684) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 882795697320525860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134704470319253) (lf 9445480653445977653284) (lf 134704470319253) (lf 134704470319253)) (lf 17181884654)) (node (node (lf 25840603750411) (lf 8855392005370522796062) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740197) (lf 6789194527430081380360) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832804045) (lf 8560172056890246201400) (lf 14832804045) (lf 14832804045)) (lf 3359035)) (node (node (lf 87421443301523) (lf 864790089333997620) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094009373) (lf 9932767252) (lf 4094009373) (lf 4094009373)) (lf 15638257831) (lf 864780748853870616)) (node (node (lf 88255274414894044026257412) (lf 131955086458956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430036103) (lf 96768163708966) (lf 14430036103) (lf 14430036103)) (lf 62129454063665) (lf 1335368))) (node (node (node (lf 7231862348606289805445) (lf 10469572636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318524510375) (lf 1062946279485440048) (lf 97318524510375) (lf 97318524510375)) (node (lf 12618104422856248672278) (lf 9445795905419894161444) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17248821441)) (node (node (lf 11879440521) (lf 98967589650476) (lf 11879440521) (lf 11879440521)) (node (lf 93694038668630720082395158) (lf 8707745983091911983112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101296856) (lf 118760409792580) (lf 15101296856) (lf 15101296856)) (lf 3162439)) (node (node (lf 1261038683667218452) (lf 131953475846196) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953575583) (lf 9076680871163843870740) (lf 12953575583) (lf 12953575583)) (lf 1071986469458493610) (lf 10940022812)) (node (node (lf 3288653861) (lf 1044920334828765192) (lf 3288653861) (lf 3288653861)) (node (lf 1663115) (lf 135251742343216) (lf 1663115) (lf 1663115)) (lf 1153054011597586608) (lf 15033172035))) (node (node (node (lf 13356032135) (lf 94568603549726) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 9445399573259522048008) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272279) (lf 118758396526630) (lf 15101272279) (lf 15101272279)) (lf 3211535)) (node (node (lf 29139004497941) (lf 8855446056262632734764) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288703129) (lf 96766418878476) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892547) (lf 130856380121168) (lf 1892547) (lf 1892547)) (lf 3391835)) (node (node (lf 972878684850651272) (lf 1080987063388209206) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 141300197728433) (lf 6493992586751244533782) (lf 141300197728433) (lf 141300197728433)) (lf 1080994218401956012) (lf 107214061092910)) (node (node (lf 3825606665) (lf 738675560972320788) (lf 3825606665) (lf 3825606665)) (node (lf 8707854107422429315212) (lf 140750642741316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023543) (lf 7084360455804573614104)))) (node (node (node (node (lf 1597573) (lf 131951596797976) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 1007696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916691) (lf 130857722298476) (lf 14295916691) (lf 14295916691)) (lf 16443580601)) (node (node (lf 10537246853) (lf 8265006123018195828766) (lf 10537246853) (lf 10537246853)) (node (lf 3691421747) (lf 6493992579054663139336) (lf 3691421747) (lf 3691421747)) (node (lf 1728667) (lf 118759067615280) (lf 1728667) (lf 1728667)) (lf 3457321)) (node (node (lf 117110136283269) (lf 112161863598126) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 127552879132686) (lf 1564851) (lf 1564851)) (lf 15906676901) (lf 3277173)) (node (node (lf 10551960982613777399822) (lf 13690830920) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 8707908120375079010326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856946225) (lf 548918))) (node (node (node (lf 4630618117) (lf 7527082315773431414812) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 792724804284579878) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134705007206549) (lf 8707655926492527198244) (lf 134705007206549) (lf 134705007206549)) (lf 16510730430)) (node (node (lf 10671480967) (lf 8855446048566051340318) (lf 10671480967) (lf 10671480967)) (node (lf 134702322458773) (lf 972874285662470152) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338135) (lf 891813886658396216) (lf 6510338135) (lf 6510338135)) (lf 3350935)) (node (node (lf 118207768879239) (lf 8265006135112823734324) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058221) (lf 135249863294996) (lf 12685058221) (lf 12685058221)) (lf 16577781959) (lf 1080971123154092056)) (node (node (lf 125906229436549) (lf 8855446079352376918102) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 127554489745446) (lf 40136939708425) (lf 40136939708425)) (lf 132507192107185) (lf 1080976073842098252))) (node (node (node (lf 4764803079) (lf 112160655638556) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 1044942876092203076) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804250415303) (lf 8707655927592038826022) (lf 135804250415303) (lf 135804250415303)) (lf 3219847)) (node (node (lf 11812323468) (lf 7822284272944942678060) (lf 11812323468) (lf 11812323468)) (node (lf 93696104730989123407757334) (lf 9445624753240890982408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 1044953873959944260) (lf 843877) (lf 843877)) (lf 3178833)) (node (node (lf 101715094462613) (lf 963875879145439286) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564831) (lf 91269531746326) (lf 1564831) (lf 1564831)) (lf 13429734148749316948012) (lf 10940039198)) (node (node (lf 3825606695) (lf 747682759690207244) (lf 3825606695) (lf 3825606695)) (node (lf 59928820162629) (lf 12348686392) (lf 59928820162629) (lf 59928820162629)) (lf 16309182643) (lf 16107724912))) (node (node (node (lf 10268778631) (lf 8264925058224903012382) (lf 10268778631) (lf 10268778631)) (node (lf 62126769446959) (lf 8707538817509052563464) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709622493337) (lf 9445777892120896274470) (lf 123709622493337) (lf 123709622493337)) (lf 3408153)) (node (node (lf 46732801187861) (lf 8264952088618760306734) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532881048) (lf 127552744914956) (lf 105565532881048) (lf 105565532881048)) (node (lf 1925283) (lf 1062977062656868432) (lf 1925283) (lf 1925283)) (lf 3408225)) (node (node (lf 1302683) (lf 954868679756546112) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151800) (lf 747680006884605974) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16175194347) (lf 11677319203)) (node (node (lf 10920940896786848202760) (lf 118757658886164) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 16040681615) (lf 129755660517446) (lf 16040681615) (lf 16040681615)) (lf 2023655) (lf 83567715991576)))) (node (node (node (node (lf 1597575) (lf 8855148809891132719132) (lf 1597575) (lf 1597575)) (node (lf 103915728511141) (lf 15838961772) (lf 103915728511141) (lf 103915728511141)) (node (lf 8929188018558074372242) (lf 140753461313646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17248755897)) (node (node (lf 13758603405) (lf 954849988058873886) (lf 13758603405) (lf 13758603405)) (node (lf 1089970077883973778) (lf 8707601867903835865096) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6510321749) (lf 1153040263674855472) (lf 6510321749) (lf 6510321749)) (lf 3408175)) (node (node (lf 7822230218758660702340) (lf 117659421818926) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466523) (lf 82473304375316) (lf 1466523) (lf 1466523)) (lf 1892455) (lf 3187075)) (node (node (lf 104464276209806) (lf 1080981565829988424) (lf 104464276209806) (lf 104464276209806)) (node (lf 1026937276964839618) (lf 101166076067876) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 70926084202545) (lf 954868685058244672))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060967) (lf 91269867634726) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002018649834406036) (lf 8707691955289546227748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105585)) (node (node (lf 1433743) (lf 7527055302971760164908) (lf 1433743) (lf 1433743)) (node (lf 9002839869819446395028) (lf 7231952413996934955016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 70925010329681) (lf 1044936275599687736) (lf 70925010329681) (lf 70925010329681)) (lf 3473729)) (node (node (lf 963853893275631750) (lf 12080185396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564735) (lf 6789194534027151147028) (lf 1564735) (lf 1564735)) (lf 7584161865) (lf 783715955829489692)) (node (node (lf 1026919682161262724) (lf 698134917183275016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874309) (lf 140748629475366) (lf 57729796874309) (lf 57729796874309)) (lf 141303419347177) (lf 1080980471888609364))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 127557845606504) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1108004270019068102) (lf 7231952430489609371686) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3449251)) (node (node (lf 10134659219) (lf 1080958476085690412) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 1044953869933412360) (lf 31339772813337) (lf 31339772813337)) (node (lf 843811) (lf 118760544010310) (lf 843811) (lf 843811)) (lf 3391829)) (node (node (lf 119307280490633) (lf 589878) (lf 119307280490633) (lf 119307280490633)) (node (lf 96718788228421268288241712) (lf 108861718052886) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 130307900154029) (lf 810742494416699427)) (node (node (lf 7046897703) (lf 118757658820620) (lf 7046897703) (lf 7046897703)) (node (lf 100344827939109294114947140) (lf 135252279214136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1675403389523623988) (lf 8264852997332330070040))) (node (node (node (lf 9597722763) (lf 7527082316872943042590) (lf 9597722763) (lf 9597722763)) (node (lf 7583834161) (lf 96766150443016) (lf 7583834161) (lf 7583834161)) (node (lf 778333) (lf 972878686393401392) (lf 778333) (lf 778333)) (lf 3375389)) (node (node (lf 117108257235091) (lf 1008901980485500974) (lf 117108257235091) (lf 117108257235091)) (node (lf 499739) (lf 6493992581253686394892) (lf 499739) (lf 499739)) (node (lf 7047258181) (lf 1071986468182671468) (lf 7047258181) (lf 7047258181)) (lf 3514795)) (node (node (lf 10478020865789331144716) (lf 7822338327135587500096) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 8781442895090918227990) (lf 565315) (lf 565315)) (lf 1974511) (lf 864790095440904244)) (node (node (lf 11611234443) (lf 792718756635082774) (lf 11611234443) (lf 11611234443)) (node (lf 15973564558) (lf 15570108496) (lf 15973564558) (lf 15973564558)) (lf 16577896681) (lf 7822284261949826400280)))) (node (node (node (node (lf 1335443) (lf 7527046286976412385308) (lf 1335443) (lf 1335443)) (node (lf 130304812916909) (lf 17180917883) (lf 130304812916909) (lf 130304812916909)) (node (lf 12544200348022960848916) (lf 6789149506826970382372) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1108019664322756792)) (node (node (lf 112711552835717) (lf 7822338308443889827870) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 972868788104249352) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241755165) (lf 9445840948013237714992) (lf 6241755165) (lf 6241755165)) (lf 3359031)) (node (node (lf 30238650343447) (lf 864790088797044788) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575917) (lf 9445408587055846572052) (lf 4362575917) (lf 4362575917)) (lf 7449927751) (lf 3309953)) (node (node (lf 1400995) (lf 116561923440716) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 129753378816036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 70926084186193) (lf 12885450816))) (node (node (node (lf 13221601413) (lf 10469425180) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 882802294390292528) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 1044953871812460580) (lf 1761367) (lf 1761367)) (lf 17248952513)) (node (node (lf 11745222791) (lf 7084360466799689891884) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 8560117987306438590472) (lf 65424767508519) (lf 65424767508519)) (node (lf 1585337444088922192) (lf 1153040264211726392) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3178821)) (node (node (lf 13745439023113) (lf 7896161325630509187124) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 828743700665794580) (lf 4228309039) (lf 4228309039)) (lf 7449976939) (lf 918823944650850332)) (node (node (lf 126455515504802) (lf 792718755695558664) (lf 126455515504802) (lf 126455515504802)) (node (lf 1679563) (lf 11811815472) (lf 1679563) (lf 1679563)) (lf 1153054011731837160) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 7084324430306089467934) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 6051198663690790535176) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108003719927611542) (lf 9445561719338782097446) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211529)) (node (node (lf 14161207443) (lf 112161729380396) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 9445777875628221857800) (lf 4362543157) (lf 4362543157)) (node (lf 1876163) (lf 1062968272603676742) (lf 1876163) (lf 1876163)) (lf 3424599)) (node (node (lf 972861642219094152) (lf 963886874261880886) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11806492703664571351088) (lf 129752439291926) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 130307497500845) (lf 918841537910636588)) (node (node (lf 7046832165) (lf 118757658837006) (lf 7046832165) (lf 7046832165)) (node (lf 1062970472097464516) (lf 14497120324) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16443547829) (lf 8855211858086892765208))) (node (node (node (lf 42334217805837) (lf 86866250874910) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460911) (lf 9127460872) (lf 12953460911) (lf 12953460911)) (node (lf 1007711) (lf 9002839867066505691184) (lf 1007711) (lf 1007711)) (lf 3359007)) (node (node (lf 99516339658901) (lf 7822284274044454305838) (lf 99516339658901) (lf 99516339658901)) (node (lf 516123) (lf 828739302619283468) (lf 516123) (lf 516123)) (lf 7852564549) (lf 3260781)) (node (node (lf 846763051944411276) (lf 7896161332227578953792) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1614019) (lf 972878684648570902) (lf 1614019) (lf 1614019)) (lf 16040943791) (lf 12080930868)) (node (node (lf 1417261) (lf 11007123492) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 15571026024) (lf 62127843418185) (lf 62127843418185)) (lf 17249001657) (lf 1080947480969412632))))) (node (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 13154345028) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839167571) (lf 130857453863016) (lf 5839167571) (lf 5839167571)) (lf 17248985305)) (node (node (lf 13758472331) (lf 7527136360068471586846) (lf 13758472331) (lf 13758472331)) (node (lf 16174686381) (lf 135249057988616) (lf 16174686381) (lf 16174686381)) (node (lf 1810635) (lf 972885283463266352) (lf 1810635) (lf 1810635)) (lf 3522847)) (node (node (lf 99516339626117) (lf 11677532206) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 90169483231246) (lf 1548467) (lf 1548467)) (lf 15638241445) (lf 3482023)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 8707745990788493377558) (lf 46734412161093) (lf 46734412161093)) (lf 1974385) (lf 117660831105078))) (node (node (node (lf 1409359877) (lf 8855220867485170778140) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 118758262923300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134704738771141) (lf 6789194542823244169252) (lf 134704738771141) (lf 134704738771141)) (lf 140753999085758)) (node (node (lf 1215997189164187654) (lf 116558836432926) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 103916265447589) (lf 7231916385199915925512) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832803997) (lf 8707746009480191049784) (lf 14832803997) (lf 14832803997)) (lf 3391803)) (node (node (lf 118207768879251) (lf 7527136372163099492404) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559221) (lf 14496727060) (lf 12953559221) (lf 12953559221)) (lf 16577847527) (lf 878307490654584856)) (node (node (lf 99517413499013) (lf 117661971955796) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 101166210285606) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 111225898279995991999184944) (lf 589891))) (node (node (node (lf 1006706695) (lf 7822338307344378200092) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221931) (lf 1044936279022436408) (lf 131403519221931) (lf 131403519221931)) (node (lf 12618104422856248573974) (lf 6789194543922755797030) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 141303419248833)) (node (node (lf 11879424137) (lf 954857684640120876) (lf 11879424137) (lf 11879424137)) (node (lf 93696104730989123407855654) (lf 9445615746041636225032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140752589652184) (lf 1044942872669454404) (lf 140752589652184) (lf 140752589652184)) (lf 3227975)) (node (node (lf 1261038683667218440) (lf 105557948629046) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1581247) (lf 9445615752638705991700) (lf 1581247) (lf 1581247)) (lf 1941613) (lf 10469531676)) (node (node (lf 3825524773) (lf 698139315498287116) (lf 3825524773) (lf 3825524773)) (node (lf 1679437) (lf 140749300564016) (lf 1679437) (lf 1679437)) (lf 7986913395) (lf 15033983072))) (node (node (node (lf 1122313) (lf 7084333437505344225310) (lf 1122313) (lf 1122313)) (node (lf 62125695688749) (lf 82472499068936) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709622509721) (lf 1044953871946678310) (lf 123709622509721) (lf 123709622509721)) (lf 3244303)) (node (node (lf 46731190542357) (lf 123156845821996) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 101164465455116) (lf 12953526453) (lf 12953526453)) (node (lf 1892515) (lf 134154915053648) (lf 1892515) (lf 1892515)) (lf 3440987)) (node (node (lf 237595) (lf 15033172022) (lf 237595) (lf 237595)) (node (lf 141300197695665) (lf 8707601875600417259542) (lf 141300197695665) (lf 141300197695665)) (lf 1067481769849749676) (lf 918829992434565166)) (node (node (lf 7046897713) (lf 747682760227078164) (lf 7046897713) (lf 7046897713)) (node (lf 1062970472097415308) (lf 13288210502) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1684411689229664310) (lf 8264952076524132401176)))) (node (node (node (node (lf 1138823) (lf 6641539521041959993372) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 1769627) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16309215443) (lf 135255768875116) (lf 16309215443) (lf 16309215443)) (lf 16443449529)) (node (node (lf 11610988677) (lf 8855301933377975222302) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 6789140484234552836104) (lf 12148170899) (lf 12148170899)) (node (lf 1663131) (lf 1044953872617766960) (lf 1663131) (lf 1663131)) (lf 3391789)) (node (node (lf 6641530511650192507012) (lf 8855392014166615818286) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564843) (lf 129751902421006) (lf 1564843) (lf 1564843)) (lf 16443547845) (lf 3162487)) (node (node (lf 86441664369572064459407374) (lf 963886874261880904) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377247941) (lf 8781695096670051434518) (lf 125908377247941) (lf 125908377247941)) (lf 70926084202601) (lf 1597494))) (node (node (node (lf 4630683653) (lf 7822230220953321111580) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 792724802137096230) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134704470204565) (lf 9445525689442251440164) (lf 134704470204565) (lf 134704470204565)) (lf 2105473)) (node (node (lf 1171591) (lf 123155906297886) (lf 1171591) (lf 1171591)) (node (lf 6936804533563976614036) (lf 8560081958509419560968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510338079) (lf 972886383511781432) (lf 6510338079) (lf 6510338079)) (lf 3375425)) (node (node (lf 711652314142883974) (lf 8855301945472603127860) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685058205) (lf 6125057704176870785044) (lf 12685058205) (lf 12685058205)) (lf 16577781927) (lf 10939990040)) (node (node (lf 810742502000967812) (lf 123159664394326) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 129753513033766) (lf 57729796874311) (lf 57729796874311)) (lf 141303419363561) (lf 13691543628))) (node (node (node (lf 1543626759) (lf 7896161312436369653788) (lf 1543626759) (lf 1543626759)) (node (lf 131404458762415) (lf 1062957274601717828) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441649815) (lf 9002803832771928522790) (lf 119311441649815) (lf 119311441649815)) (lf 3227907)) (node (node (lf 11812323464) (lf 8265006130714777223212) (lf 11812323464) (lf 11812323464)) (node (lf 1515577) (lf 118756383260680) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 1062968272469459012) (lf 876645) (lf 876645)) (lf 3211601)) (node (node (lf 101715094462601) (lf 1008911876090232886) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 96767089967126) (lf 1581121) (lf 1581121)) (lf 13429734148748914294828) (lf 10603749406)) (node (node (lf 3288653833) (lf 792718755963994124) (lf 3288653833) (lf 3288653833)) (node (lf 44535388872717) (lf 14497022008) (lf 44535388872717) (lf 44535388872717)) (lf 1108019665060905138) (lf 7084252369413516525592))) (node (node (node (lf 10268778629) (lf 8855220868584682405918) (lf 10268778629) (lf 10268778629)) (node (lf 4362477613) (lf 9445408580458776805384) (lf 4362477613) (lf 4362477613)) (node (lf 14564368537) (lf 9445795906519405789222) (lf 14564368537) (lf 14564368537)) (lf 3424537)) (node (node (lf 83418980840614172431630340) (lf 8855247898978539700270) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516157) (lf 129751768203276) (lf 516157) (lf 516157)) (node (lf 1990851) (lf 1153055653616320592) (lf 1990851) (lf 1990851)) (lf 3440993)) (node (node (lf 1269907) (lf 963875879145504832) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151792) (lf 6789194535126662774806) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16175194347) (lf 11678277678)) (node (node (lf 1400875) (lf 118757188919316) (lf 1400875) (lf 1400875)) (node (lf 16040648847) (lf 135253218738246) (lf 16040648847) (lf 16040648847)) (lf 2023639) (lf 1008889885857595416)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 15973179502) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 135256305746036) (lf 1744981) (lf 1744981)) (lf 15638143161)) (node (node (lf 13758734477) (lf 963857187447832606) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 9445471630853560107016) (lf 1482805) (lf 1482805)) (node (lf 6510321741) (lf 8707908134668730171440) (lf 6510321741) (lf 6510321741)) (lf 3457327)) (node (node (lf 7822230220957683957892) (lf 8855446057362144362542) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 675621313334919188) (lf 1400987) (lf 1400987)) (lf 7449944167) (lf 3219847)) (node (node (lf 303139) (lf 14362001480) (lf 303139) (lf 303139)) (node (lf 954875284410613892) (lf 11006509092) (lf 954875284410613892) (lf 954875284410613892)) (lf 70926084186217) (lf 1008911880586788928))) (node (node (node (lf 13221568645) (lf 864776894657511452) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 1044926383417786406) (lf 25841409253391) (lf 25841409253391)) (node (lf 9002984002601856041108) (lf 9445561718239270469668) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105569)) (node (node (lf 10671480971) (lf 8264925065921484406828) (lf 10671480971) (lf 10671480971)) (node (lf 9002857884217955877012) (lf 7305739390291907379208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1585320401457348688) (lf 1062950674377605176) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506497)) (node (node (lf 963857191877664902) (lf 7822338320538517733428) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4362592311) (lf 7231916391796985692180) (lf 4362592311) (lf 4362592311)) (lf 13282160193960349040712) (lf 107212853133340)) (node (node (lf 8412526040113556504708) (lf 10402988040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 101166881374256) (lf 44535120437257) (lf 44535120437257)) (lf 132507057856689) (lf 14228414548))) (node (node (node (lf 11208302727) (lf 131951865233436) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 134154915373172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 972895731106496662) (lf 972878685722312742) (lf 972895731106496662) (lf 972895731106496662)) (lf 3482023)) (node (node (lf 12013707411) (lf 11543314476) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 1062968268442927112) (lf 4362543159) (lf 4362543159)) (node (lf 1892581) (lf 1062958370958999622) (lf 1892581) (lf 1892581)) (lf 3424597)) (node (node (lf 119309428007061) (lf 963882476215304246) (lf 119309428007061) (lf 119309428007061)) (node (lf 11806492703664705601592) (lf 10066984982) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 132507057823949) (lf 864785690750451747)) (node (node (lf 7046750217) (lf 1044920335097200652) (lf 7046750217) (lf 7046750217)) (node (lf 130305886871749) (lf 140749837434936) (lf 130305886871749) (lf 130305886871749)) (lf 16443662549) (lf 86871619387416))) (node (node (node (lf 11476787339) (lf 8855247890182446678046) (lf 11476787339) (lf 11476787339)) (node (lf 106114751783085) (lf 101164197019656) (lf 106114751783085) (lf 106114751783085)) (node (lf 761939) (lf 8560118009296671146032) (lf 761939) (lf 761939)) (lf 3391773)) (node (node (lf 99516339626131) (lf 1080959575597170734) (lf 99516339626131) (lf 99516339626131)) (node (lf 1007677) (lf 6789140486433576091660) (lf 1007677) (lf 1007677)) (node (lf 7852630117) (lf 1153051261475487852) (lf 7852630117) (lf 7852630117)) (lf 3539297)) (node (node (lf 10478164980977407000588) (lf 7896125303430559924288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 9076590800270807924758) (lf 581699) (lf 581699)) (lf 16175194287) (lf 954862087988478004)) (node (node (lf 15772000427) (lf 118757658902550) (lf 15772000427) (lf 15772000427)) (node (lf 15973531790) (lf 15838576720) (lf 15973531790) (lf 15973531790)) (lf 16577896665) (lf 8265006119719660945432)))) (node (node (node (node (lf 1597587) (lf 8855211860285916020764) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 747687708499165220) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262509879316) (lf 972868789983297572) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1153056760108089528)) (node (node (lf 112711552966797) (lf 7896125284738862252062) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 8560036922513145774088) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101305045) (lf 7305793459875714990136) (lf 15101305045) (lf 15101305045)) (lf 3424567)) (node (node (lf 47830836387863) (lf 918833285130797108) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575901) (lf 101165002326036) (lf 4362575901) (lf 4362575901)) (lf 16040927463) (lf 878288798956634136)) (node (node (lf 1466531) (lf 117661435084876) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 130852890460196) (lf 1630279) (lf 1630279)) (lf 70926084186161) (lf 13087801408))) (node (node (node (lf 11074183301) (lf 7822284264148849655836) (lf 11074183301) (lf 11074183301)) (node (lf 91277957880799342247591950) (lf 891809493645049904) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 65426780905495) (lf 1153040262869549092) (lf 65426780905495) (lf 65426780905495)) (lf 17248821441)) (node (node (lf 11745353871) (lf 7527082324569524437036) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508503) (lf 8707691939896383438856) (lf 65424767508503) (lf 65424767508503)) (node (lf 1585337444088905808) (lf 8707908139066776682552) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3195205)) (node (node (lf 31337759301653) (lf 117659824472116) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 972878684514353172) (lf 4228309023) (lf 4228309023)) (lf 16040960235) (lf 918841536836894748)) (node (node (lf 1035923583015338118) (lf 828747552714588168) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772262603) (lf 14496956464) (lf 15772262603) (lf 15772262603)) (lf 1085498367919587504) (lf 14362001475))) (node (node (node (lf 13355835527) (lf 7822194193255813709854) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 666607517010395144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709622509781) (lf 882796791798988838) (lf 123709622509781) (lf 123709622509781)) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 7896161321232462676012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 9445795890026731372552) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876131) (lf 8707908146763358076998) (lf 1876131) (lf 1876131)) (lf 3490135)) (node (node (lf 972878684850667668) (lf 14227767350) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 141300197744817) (lf 134150485868566) (lf 141300197744817) (lf 141300197744817)) (lf 1080994218402152652) (lf 1080958479508570156)) (node (node (lf 3825508361) (lf 1044920335231418382) (lf 3825508361) (lf 3825508361)) (node (lf 990904631520952460) (lf 127556503011396) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443416757) (lf 94568200896536))) (node (node (node (lf 9887797112474035109892) (lf 918821190502891550) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 132504104607919) (lf 14496628744) (lf 132504104607919) (lf 132504104607919)) (node (lf 680011) (lf 9076626843361478115376) (lf 680011) (lf 680011)) (lf 3408159)) (node (node (lf 117108525703317) (lf 8265006131814288850990) (lf 117108525703317) (lf 117108525703317)) (node (lf 1007679) (lf 8707691942095406694412) (lf 1007679) (lf 1007679)) (lf 6778560549) (lf 3309933)) (node (node (lf 990878240020267148) (lf 116561118134336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630403) (lf 8560117995003019984918) (lf 1630403) (lf 1630403)) (lf 16040943791) (lf 12080144436)) (node (node (lf 26941055082509) (lf 11141341222) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 15839461484) (lf 62128917192781) (lf 62128917192781)) (lf 16577798361) (lf 10201137176))))) (node (node (node (node (node (lf 1204357) (lf 8855446045267516456984) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 13288824902) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 135255500439656) (lf 14430150867) (lf 14430150867)) (lf 17248985273)) (node (node (lf 112710479093899) (lf 7822284265248361283614) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174817457) (lf 140746616209416) (lf 16174817457) (lf 16174817457)) (node (lf 1810587) (lf 891809488611885104) (lf 1810587) (lf 1810587)) (lf 3309861)) (node (node (lf 117108525670533) (lf 7822338317239982850094) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 91268994875406) (lf 1548459) (lf 1548459)) (lf 16443613413) (lf 3178869)) (node (node (lf 10551816850382935736334) (lf 131954281152576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926090784102505085681668) (lf 1044917583902015510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129856946281) (lf 131952334995510))) (node (node (node (lf 4630585349) (lf 95667980976156) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 1044925283906158628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307415701) (lf 972874287541518372) (lf 119311307415701) (lf 119311307415701)) (lf 17181884606)) (node (node (lf 10671480971) (lf 8265105202209998159902) (lf 10671480971) (lf 10671480971)) (node (lf 101716973625493) (lf 7305703361494888349704) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832738461) (lf 9076680890955053170744) (lf 14832738461) (lf 14832738461)) (lf 3473723)) (node (node (lf 87421443301511) (lf 7822284277342989189172) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559213) (lf 127553281785876) (lf 12953559213) (lf 12953559213)) (lf 16040911047) (lf 918841536568459288)) (node (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 11140726822) (lf 44535120453701) (lf 44535120453701)) (lf 111225898279995991730552880) (lf 1597512))) (node (node (node (lf 1543577607) (lf 7896125283639350624284) (lf 1543577607) (lf 1543577607)) (node (lf 105015240155303) (lf 107762542051396) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311441748167) (lf 972874287675736102) (lf 119311441748167) (lf 119311441748167)) (lf 3162371)) (node (node (lf 96766553849992) (lf 1008900880973873196) (lf 96766553849992) (lf 96766553849992)) (node (lf 93696104730989123407855638) (lf 972886380290555912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17181712604) (lf 1062957271447371844) (lf 17181712604) (lf 17181712604)) (lf 3342663)) (node (node (lf 1261038683667202056) (lf 918839882200645686) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12819226783) (lf 8707908119275567382548) (lf 12819226783) (lf 12819226783)) (lf 62129722466349) (lf 783715955963707422)) (node (node (lf 2617548809) (lf 10403020812) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921925) (lf 107764488110136) (lf 44535388921925) (lf 44535388921925)) (lf 16577896691) (lf 16107462768))) (node (node (node (lf 4899151881) (lf 7527055295275178770462) (lf 4899151881) (lf 4899151881)) (node (lf 4362477615) (lf 675614716265152520) (lf 4362477615) (lf 4362477615)) (node (lf 14564384921) (lf 1153040263003766822) (lf 14564384921) (lf 14564384921)) (lf 3227925)) (node (node (lf 46732801155093) (lf 131952938975276) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 107761535320076) (lf 12416622745) (lf 12416622745)) (node (lf 1990891) (lf 135254426697808) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 253979) (lf 16107044918) (lf 253979) (lf 253979)) (node (lf 869299194305118384) (lf 6494001593950499291158) (lf 869299194305118384) (lf 869299194305118384)) (lf 1080994217999302828) (lf 963877534318641198)) (node (node (lf 7046832137) (lf 792718756500865044) (lf 7046832137) (lf 7046832137)) (node (lf 16040681671) (lf 14497136710) (lf 16040681671) (lf 16040681671)) (lf 2023667) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 7084261378811794538524) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 1769595) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 140753327095916) (lf 14430134419) (lf 14430134419)) (lf 17248887001)) (node (node (lf 13758472325) (lf 105563719991326) (lf 13758472325) (lf 13758472325)) (node (lf 16308936883) (lf 972867688592605192) (lf 16308936883) (lf 16308936883)) (node (lf 120960373571738) (lf 1062968271127281712) (lf 120960373571738) (lf 120960373571738)) (lf 3457325)) (node (node (lf 7822122132367603810436) (lf 116559910174766) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564827) (lf 135249460641806) (lf 1564827) (lf 1564827)) (lf 16443547813) (lf 3252619)) (node (node (lf 87421510402190) (lf 1080980466318344264) (lf 87421510402190) (lf 87421510402190)) (node (lf 117111747289221) (lf 91270471270436) (lf 117111747289221) (lf 117111747289221)) (lf 62129856913489) (lf 105564055601216))) (node (node (node (lf 9463472261) (lf 7896017197248293535772) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 828753601303609382) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 972878685588095012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 70926084087873)) (node (node (lf 11745353871) (lf 131951999451166) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 8707655911099364409352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376054815) (lf 8560181064089500958776) (lf 6376054815) (lf 6376054815)) (lf 3408193)) (node (node (lf 7895918115861830975622) (lf 105565196386356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12684992669) (lf 6493992585651732906004) (lf 12684992669) (lf 12684992669)) (lf 15503777959) (lf 10201096216)) (node (node (lf 1026919682631049378) (lf 131955757547606) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453641) (lf 130853024677926) (lf 44535120453641) (lf 44535120453641)) (lf 132507192074417) (lf 13690830915))) (node (node (node (lf 4764852231) (lf 116558702215196) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 1044943975603830854) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164807) (lf 9076590809066900946982) (lf 135804116164807) (lf 135804116164807)) (lf 3260675)) (node (node (lf 11812307080) (lf 8855301941074556616748) (lf 11812307080) (lf 11812307080)) (node (lf 35737953558581) (lf 1062924286098538504) (lf 35737953558581) (lf 35737953558581)) (node (lf 942181) (lf 1108004268743245892) (lf 942181) (lf 942181)) (lf 3293521)) (node (node (lf 119307280507017) (lf 12885426230) (lf 119307280507017) (lf 119307280507017)) (node (lf 70922862534705) (lf 101165136543766) (lf 70922862534705) (lf 70922862534705)) (lf 132507057873101) (lf 13087522846)) (node (node (lf 7046832167) (lf 882790748511567884) (lf 7046832167) (lf 7046832167)) (node (lf 59928820162573) (lf 127555697705016) (lf 59928820162573) (lf 59928820162573)) (lf 2007157) (lf 7895909108658213191704))) (node (node (node (lf 83572078723204) (lf 95668115193886) (lf 83572078723204) (lf 83572078723204)) (node (lf 7583703085) (lf 90169080578056) (lf 7583703085) (lf 7583703085)) (node (lf 15101272217) (lf 7305739412282139934768) (lf 15101272217) (lf 15101272217)) (lf 3490073)) (node (node (lf 86321931657363) (lf 98967723868206) (lf 86321931657363) (lf 86321931657363)) (node (lf 499763) (lf 135249326424076) (lf 499763) (lf 499763)) (node (lf 1990819) (lf 1062977069904658536) (lf 1990819) (lf 1990819)) (lf 3473761)) (node (node (lf 1269899) (lf 1080969471201968192) (lf 1269899) (lf 1269899)) (node (lf 1153027620231119024) (lf 8560081966206000955414) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16175194343) (lf 11677491246)) (node (node (lf 3154485291) (lf 1044920335634071572) (lf 3154485291) (lf 3154485291)) (node (lf 15973564614) (lf 140750776959046) (lf 15973564614) (lf 15973564614)) (lf 16577781975) (lf 10200989720)))) (node (node (node (node (lf 1335435) (lf 6420241642551826022428) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 16375832692) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327135043605) (lf 140753998184566) (lf 64327135043605) (lf 64327135043605)) (lf 1153056760913526968)) (node (node (lf 95118293049477) (lf 1080950779504295966) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 6494001586253917896712) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321693) (lf 9445777897618454413360) (lf 6510321693) (lf 6510321693)) (lf 3391797)) (node (node (lf 7822230220957885309060) (lf 123156980039726) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855787295240175770) (lf 972859992816402452) (lf 855787295240175770) (lf 855787295240175770)) (lf 7047274567) (lf 3416479)) (node (node (lf 1351843) (lf 15033172040) (lf 1351843) (lf 1351843)) (node (lf 1026932878448541828) (lf 14496858148) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129722695761) (lf 1080969474624847936))) (node (node (node (lf 10000375941) (lf 918820090991263772) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 1062940781927301158) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002017000365523092) (lf 972885282657959972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105537)) (node (node (lf 11745222795) (lf 8855220876281263800364) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 828737103596027912) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1585337444088922204) (lf 1153022668267192376) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3522881)) (node (node (lf 963857191810515078) (lf 8855355988668131672116) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592303) (lf 7231952420594004721684) (lf 4362592303) (lf 4362592303)) (lf 16175145189) (lf 864780749122306076)) (node (node (lf 3691372583) (lf 738675560167014408) (lf 3691372583) (lf 3691372583)) (node (lf 57729259970569) (lf 107763951239216) (lf 57729259970569) (lf 57729259970569)) (lf 141303419347121) (lf 14227767363))) (node (node (node (lf 13355786375) (lf 6420241643651337650206) (lf 13355786375) (lf 13355786375)) (node (lf 8781442908838841073806) (lf 972854494452875272) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108004270019068054) (lf 8560118003799113007142) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3547567)) (node (node (lf 14161191059) (lf 7822338316140471222316) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 1153040260990500872) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 1153030364848586822) (lf 1925349) (lf 1925349)) (lf 3359063)) (node (node (lf 119309428007049) (lf 1080976068271767606) (lf 119309428007049) (lf 119309428007049)) (node (lf 11806492703664705601584) (lf 14496743446) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 132507057823917) (lf 864785697394393132)) (node (node (lf 3825606693) (lf 1062934733606715404) (lf 3825606693) (lf 3825606693)) (node (lf 130306960629957) (lf 108864805060676) (lf 130306960629957) (lf 130306960629957)) (lf 16443662517) (lf 7084324427007554584600))) (node (node (node (lf 7453250302387237781643) (lf 98966650126366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702701) (lf 107761266884616) (lf 11879702701) (lf 11879702701)) (node (lf 761931) (lf 8707691961886615994416) (lf 761931) (lf 761931)) (lf 3440925)) (node (node (lf 117108525670547) (lf 11677384750) (lf 117108525670547) (lf 117108525670547)) (node (lf 516147) (lf 6494001588452941152268) (lf 516147) (lf 516147)) (lf 7315693637) (lf 3211625)) (node (node (lf 10478164998020038606868) (lf 8855355995265201438784) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 614467) (lf 9445525681745670045718) (lf 614467) (lf 614467)) (lf 16175194287) (lf 963877534721294388)) (node (node (lf 11745452171) (lf 1044920335768289302) (lf 11745452171) (lf 11745452171)) (node (lf 130855441318030) (lf 16509747280) (lf 130855441318030) (lf 130855441318030)) (lf 17249001705) (lf 8855301930079440338968)))) (node (node (node (node (lf 7158066364012550996100) (lf 94568469331996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 792723704772952100) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530437) (lf 8560036937906308562980) (lf 119311307530437) (lf 119311307530437)) (lf 1153055660596461752)) (node (node (lf 7527046286980775231620) (lf 8855355976573503766558) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 8707610875103090622472) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305037) (lf 882806687403638840) (lf 15101305037) (lf 15101305037)) (lf 3473719)) (node (node (lf 47832447000599) (lf 1008905279020384308) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 107762072190996) (lf 4094074925) (lf 4094074925)) (lf 16577798375) (lf 89620398653464)) (node (node (lf 1351717) (lf 8855446073854818779212) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 135250937036836) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129722499121) (lf 112163272884296))) (node (node (node (lf 13221666949) (lf 7896071240443822080028) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 118759068229680) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248672326) (lf 8707908128071660404772) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17248952545)) (node (node (lf 9597722761) (lf 7822230229749414133804) (lf 9597722761) (lf 9597722761)) (node (lf 30239992635415) (lf 9445561702846107680776) (lf 30239992635415) (lf 30239992635415)) (node (lf 141302345474265) (lf 972886384317087812) (lf 141302345474265) (lf 141302345474265)) (lf 3260741)) (node (node (lf 31337759301641) (lf 8855446060660679245876) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228243487) (lf 8707691946493453205524) (lf 4228243487) (lf 4228243487)) (lf 15906726091) (lf 954870333855924252)) (node (node (lf 126455045701766) (lf 882790748243132424) (lf 126455045701766) (lf 126455045701766)) (node (lf 13758980235) (lf 127555160834096) (lf 13758980235) (lf 13758980235)) (lf 1153054011731837104) (lf 14362894422))) (node (node (node (lf 11208417415) (lf 7895981169550786134046) (lf 11208417415) (lf 11208417415)) (node (lf 1450033) (lf 972858892499451912) (lf 1450033) (lf 1450033)) (node (lf 14564384981) (lf 972885282792177702) (lf 14564384981) (lf 14564384981)) (lf 3178765)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 90169349013516) (lf 3825639449) (lf 3825639449)) (node (lf 1925351) (lf 127557845188688) (lf 1925351) (lf 1925351)) (lf 3539287)) (node (node (lf 7969822186296669536392) (lf 1008923970718318646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115557171377) (lf 135249997512726) (lf 106115557171377) (lf 106115557171377)) (lf 1080994218402152620) (lf 11544059948)) (node (node (lf 7046897701) (lf 10403086356) (lf 7046897701) (lf 7046897701)) (node (lf 1062962225558880396) (lf 129755526299716) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 134705544077493) (lf 95667712540696))) (node (node (node (lf 9887797121270128132100) (lf 1008893184392478750) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174686383) (lf 127552476479496) (lf 16174686383) (lf 16174686383)) (node (lf 1007691) (lf 9445561724836340236336) (lf 1007691) (lf 1007691)) (lf 3440927)) (node (node (lf 99516071190661) (lf 8855301942174068244526) (lf 99516071190661) (lf 99516071190661)) (node (lf 417835) (lf 9445561705045130936332) (lf 417835) (lf 417835)) (lf 15906709733) (lf 3342701)) (node (node (lf 990895282651873428) (lf 8855401031261475225664) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1663171) (lf 8707691947592964833302) (lf 1663171) (lf 1663171)) (lf 1958119) (lf 13087703092)) (node (node (lf 59926672416805) (lf 11812429872) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192777) (lf 16510550134) (lf 62128917192777) (lf 62128917192777)) (lf 16577798329) (lf 112160387203096))))) (node (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 1335429) (lf 1335429)) (node (lf 90673421184014633310388236) (lf 1269840) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16309199059) (lf 140753058660456) (lf 16309199059) (lf 16309199059)) (lf 16443580633)) (node (node (lf 112711552835723) (lf 7896071241543333707806) (lf 112711552835723) (lf 112711552835723)) (node (lf 1080969475564880044) (lf 6125057697579801018376) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728715) (lf 972886382974910512) (lf 1728715) (lf 1728715)) (lf 3326245)) (node (node (lf 117110136348821) (lf 7896125293534955274286) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 9530114062) (lf 1548443) (lf 1548443)) (lf 15906676933) (lf 3228021)) (node (node (lf 10551960982613777399830) (lf 963882476215304264) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 1062968269382451222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 70926084202605) (lf 1335350))) (node (node (node (lf 1409392645) (lf 7084360458003596869660) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 1062939682415673380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330671253) (lf 8560081973902582349860) (lf 121510330671253) (lf 121510330671253)) (lf 17181819070)) (node (node (lf 1171595) (lf 117658348077086) (lf 1171595) (lf 1171595)) (node (lf 134702591025317) (lf 792708306576998408) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008927826794610844) (lf 9445615772429915291704) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3506491)) (node (node (lf 118208171548823) (lf 7896071253637961613364) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559197) (lf 129752305074196) (lf 12953559197) (lf 12953559197)) (lf 16040911015) (lf 963877532842246168)) (node (node (lf 125905692565637) (lf 131955623329876) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 14496874534) (lf 57729259987013) (lf 57729259987013)) (lf 132507192107241) (lf 954875284275494988))) (node (node (node (lf 2617319431) (lf 8855355975473992138780) (lf 2617319431) (lf 2617319431)) (node (lf 97318524477583) (lf 118760410406980) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748119) (lf 8560081975002093977638) (lf 119311441748119) (lf 119311441748119)) (lf 3195139)) (node (node (lf 9530605704) (lf 11543167020) (lf 9530605704) (lf 9530605704)) (node (lf 93696104703966975552176150) (lf 8707754990291166740488) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 17181712600) (lf 1153029265336959044) (lf 17181712600) (lf 17181712600)) (lf 3391821)) (node (node (lf 84122774184073) (lf 954868679756480566) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564847) (lf 90170020102166) (lf 1564847) (lf 1564847)) (lf 110016382146554406048989228) (lf 963877533244899358)) (node (node (lf 7046750245) (lf 738675560435449868) (lf 7046750245) (lf 7046750245)) (node (lf 44535388921869) (lf 108863999754296) (lf 44535388921869) (lf 44535388921869)) (lf 16577880243) (lf 16107044931))) (node (node (node (lf 9740205143286557491204) (lf 7895990176750040891422) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7583703087) (lf 972859992011096072) (lf 7583703087) (lf 7583703087)) (node (lf 15101272277) (lf 8707908129171172032550) (lf 15101272277) (lf 15101272277)) (lf 3277077)) (node (node (lf 46731190509573) (lf 7084360467899201519662) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526425) (lf 9395896332) (lf 12953526425) (lf 12953526425)) (node (lf 1925315) (lf 140751984918608) (lf 1925315) (lf 1925315)) (lf 3375457)) (node (node (lf 1286299) (lf 918839882200711232) (lf 1286299) (lf 1286299)) (node (lf 9445602264933595545776) (lf 6789149499130388987926) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1957999) (lf 1080959579020197934)) (node (node (lf 7046897673) (lf 85222083919892) (lf 7046897673) (lf 7046897673)) (node (lf 13624729743) (lf 127556637229126) (lf 13624729743) (lf 13624729743)) (lf 16577880279) (lf 864774695634255896)))) (node (node (node (node (lf 1335431) (lf 7895918118056491204636) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 15570526312) (lf 97318390292621) (lf 97318390292621)) (node (lf 16309182611) (lf 135255903092846) (lf 16309182611) (lf 16309182611)) (lf 17248886969)) (node (node (lf 11611119757) (lf 918821190503039006) (lf 11611119757) (lf 11611119757)) (node (lf 16308920467) (lf 8560027915313891016712) (lf 16308920467) (lf 16308920467)) (node (lf 1810525) (lf 1071975470382039088) (lf 1810525) (lf 1810525)) (lf 3359023)) (node (node (lf 7822230220957885309074) (lf 8265105211006091182126) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466539) (lf 140747018862606) (lf 1466539) (lf 1466539)) (lf 15369543845) (lf 3449251)) (node (node (lf 104464276209814) (lf 14227767368) (lf 104464276209814) (lf 104464276209814)) (node (lf 125907840311429) (lf 96768029491236) (lf 125907840311429) (lf 125907840311429)) (lf 62129856913457) (lf 918839888039215168))) (node (node (node (lf 10000343173) (lf 8855247889082935050268) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 882796796832153638) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117540287063797563540) (lf 8560118002699601379364) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 211114890494048)) (node (node (lf 1302671) (lf 7084333445201925619756) (lf 1302671) (lf 1302671)) (node (lf 9002857885867424759956) (lf 9445525674049088651272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843297) (lf 118759604486200) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 963857191877664914) (lf 963869282075738164) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 864795044384964764) (lf 9445480644649884631060) (lf 864795044384964764) (lf 864795044384964764)) (lf 1908841) (lf 13087473688)) (node (node (lf 1026915284114751620) (lf 131956428636256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 135251071254566) (lf 57729259986953) (lf 57729259986953)) (lf 141303419363505) (lf 13691805772))) (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 129752774836304) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116066455) (lf 9445525690541763067942) (lf 135804116066455) (lf 135804116066455)) (lf 3350935)) (node (node (lf 1543675923) (lf 105564659515436) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 1152996279988125704) (lf 3825655861) (lf 3825655861)) (node (lf 827427) (lf 8707908145663846449220) (lf 827427) (lf 827427)) (lf 3375445)) (node (node (lf 101715094446217) (lf 117653516124214) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806208975238779568176) (lf 107762206408726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 132507057873069) (lf 783720904101576748)) (node (node (lf 3825524745) (lf 85221547048972) (lf 3825524745) (lf 3825524745)) (node (lf 59928551661581) (lf 129754720993336) (lf 59928551661581) (lf 59928551661581)) (lf 1675403390463148084) (lf 85772107743256))) (node (node (node (lf 1006739467) (lf 7084360459103108497438) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446957) (lf 91268592222216) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008925627905638552) (lf 828759093828583472) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3522841)) (node (node (lf 99516071190675) (lf 95662343897134) (lf 99516071190675) (lf 99516071190675)) (node (lf 499755) (lf 140746884644876) (lf 499755) (lf 499755)) (node (lf 8929278100447367282850) (lf 1071984269159415912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490145)) (node (node (lf 1286173) (lf 12885491776) (lf 1286173) (lf 1286173)) (node (lf 1153027620096901296) (lf 8707655918795945803798) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16175194343) (lf 98966985687092)) (node (node (lf 11745468587) (lf 10403102742) (lf 11745468587) (lf 11745468587)) (node (lf 13557612686) (lf 1769552) (lf 13557612686) (lf 13557612686)) (lf 17249001717) (lf 7527136356769936703512)))) (node (node (node (node (lf 1597579) (lf 6641602571436743295004) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 16510050422) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308438262509879364) (lf 6494001601647080685604) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1153056760913395896)) (node (node (lf 112710479093893) (lf 10603790366) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412517) (lf 6789149491433807593480) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820701) (lf 9445795912016963928112) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 1237015) (lf 131953073193006) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 8707538824106122330132) (lf 4362575925) (lf 4362575925)) (lf 7047274535) (lf 3383707)) (node (node (lf 1368227) (lf 16107044936) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 127554355527716) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129722695729) (lf 12886237248))) (node (node (node (lf 11074117765) (lf 963856087936057372) (lf 11074117765) (lf 11074117765)) (node (lf 91276186993368266130636814) (lf 828759098861748272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9003002018649834291348) (lf 972886382169604132) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17248952545)) (node (node (lf 10671480967) (lf 95669054717996) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 972878683709046792) (lf 31339772698647) (lf 31339772698647)) (node (lf 12987084341976450695248) (lf 1062968271664152632) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3547567)) (node (node (lf 1253401) (lf 112162266251316) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 7305739396888977145876) (lf 4362592287) (lf 4362592287)) (lf 131957033582820) (lf 107212853280796)) (node (node (lf 95668720124038) (lf 747682759421771784) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729796874249) (lf 108863462883376) (lf 57729796874249) (lf 57729796874249)) (lf 141303419314353) (lf 14228676692))) (node (node (node (lf 10134610055) (lf 6641602572536254922782) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 81372987424776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108004270018969750) (lf 8707691956389057855526) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178761)) (node (node (lf 12013723795) (lf 8855355984270085161004) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 8707908112678497615880) (lf 3825655833) (lf 3825655833)) (node (lf 1990885) (lf 1044953874094161990) (lf 1990885) (lf 1990885)) (lf 3408215)) (node (node (lf 828746454143238280) (lf 13690830902) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806492703664705568816) (lf 127553416003606) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 132507057627309) (lf 918828892922937388)) (node (node (lf 3288637449) (lf 1098963530625744908) (lf 3288637449) (lf 3288637449)) (node (lf 130306960629901) (lf 13153992772) (lf 130306960629901) (lf 130306960629901)) (lf 16443547861) (lf 7527046284777389129752))) (node (node (node (lf 1155085) (lf 864777994169139230) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 108860778528776) (lf 132503030849709) (lf 132503030849709)) (node (lf 1007709) (lf 8781478938181588418608) (lf 1007709) (lf 1007709)) (lf 3473693)) (node (node (lf 86321931657349) (lf 7527136368864564609070) (lf 86321931657349) (lf 86321931657349)) (node (lf 516139) (lf 6789194529629104635916) (lf 516139) (lf 516139)) (lf 7315693605) (lf 3244397)) (node (node (lf 10478164998020038606860) (lf 112163071557696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 680003) (lf 828744800177422358) (lf 680003) (lf 680003)) (lf 1958123) (lf 1080962877555081268)) (node (node (lf 8633859947400709554314) (lf 1153003976569872406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 17180917840) (lf 53331750395977) (lf 53331750395977)) (lf 17249001689) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 7084333436405832597532) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 828752501791981604) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 8707610890496253411364) (lf 117112149942421) (lf 117112149942421)) (lf 17248936127)) (node (node (lf 1171471) (lf 112160789856286) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 9445480638052814864392) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101304989) (lf 972885284000137272) (lf 15101304989) (lf 15101304989)) (lf 3522871)) (node (node (lf 47832447049751) (lf 12080037940) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 108861583835156) (lf 4094074909) (lf 4094074909)) (lf 15638257863) (lf 107212584697880)) (node (node (lf 3557138469) (lf 123158993305676) (lf 3557138469) (lf 3557138469)) (node (lf 15503909063) (lf 140748495257636) (lf 15503909063) (lf 15503909063)) (lf 70926084153393) (lf 131954482479176))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 1044931880975925296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12617996332616565440534) (lf 9445777891021384646692) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 17248952513)) (node (node (lf 11879440525) (lf 8855247897879028072492) (lf 11879440525) (lf 11879440525)) (node (lf 65424633159703) (lf 972885280778911752) (lf 65424633159703) (lf 65424633159703)) (node (lf 140752589652184) (lf 9445624786226239815748) (lf 140752589652184) (lf 140752589652184)) (lf 3293509)) (node (node (lf 31337759285257) (lf 123157382692916) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575599) (lf 9445561709443177447444) (lf 12953575599) (lf 12953575599)) (lf 16040943787) (lf 1080971123422527516)) (node (node (lf 1035923583015338118) (lf 118757658787848) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1925323) (lf 129754184122416) (lf 1925323) (lf 1925323)) (lf 1153054011731804336) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 8855211861385427648542) (lf 13355901063) (lf 13355901063)) (node (lf 3288719405) (lf 8707529810309797806088) (lf 3288719405) (lf 3288719405)) (node (lf 119311441764505) (lf 972886382303821862) (lf 119311441764505) (lf 119311441764505)) (lf 3195149)) (node (node (lf 46731190509587) (lf 117659287601196) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543129) (lf 91268860657676) (lf 4362543129) (lf 4362543129)) (node (lf 1990887) (lf 129756868477008) (lf 1990887) (lf 1990887)) (lf 3359067)) (node (node (lf 972878684850667656) (lf 14362001462) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 141300197728441) (lf 140747555733526) (lf 141300197728441) (lf 141300197728441)) (lf 8855504637150434525356) (lf 13087637548)) (node (node (lf 7046733833) (lf 9933119508) (lf 7046733833) (lf 7046733833)) (node (lf 1062970472097464460) (lf 135253084520516) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1103514964915290292) (lf 810731499434704920))) (node (node (node (lf 10537246859) (lf 1080950779504148510) (lf 10537246859) (lf 10537246859)) (node (lf 12953460909) (lf 129751499767816) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608356753915930) (lf 7305793455477668479024) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473695)) (node (node (lf 117108257235077) (lf 105564793733166) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124558540946620442) (lf 118756651696140) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16443580645) (lf 3285391)) (node (node (lf 990895282651873420) (lf 117660629778496) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1728707) (lf 9445561710542689075222) (lf 1728707) (lf 1728707)) (lf 16040911023) (lf 105564055535670)) (node (node (lf 59926672416781) (lf 12349300792) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513271052884082760) (lf 17181638784) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 16577667257) (lf 116558433779736))))))
set_option maxRecDepth 524288 in
private def p23315 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c34b46a58e2a1a92326c7150c991b1e38a86c68d4f1c5c35346998e2e1a6232fc7130cbd1916388864488ff1b8c23f46a78dbe11fa352c6e108fd0bfe35382fe8d471a9417f464d8d460bfa000c64d0001192e32580008c8b19140004df989ca15726dcc1671b71146602685189bef116c6d044df80be137a327c37b0c9d06ce0ca81b28377065c0dd444786fe111a324c3790c91356e19f8d5a9a870de46a14d5786f2355a6fac05d0379355602f8d5481b705ac06d41f7833207da0dcc197037105e60b3817882f7059c0bd418182ce06020d8c195036106b60ca81ac835f06540d7439386f20e4a1ccc37907310e8e1bd83a28523066c148441186fe10420d5c195035506360b4818c872b0de41ca439186f20e4269cc05d1a71113e294844e9be701746d64db180b236c26f8c0611a5d1afe1bc86be9bdf10142284ded82420072115c051029601b2112c225060a08aa6f5c48307e137a606e815a9bcf02c4064444986f611243274de589060fba6f1c6e9096537860a8802f1bb5377e1dc83de9bbb00cc3864ddb80a601b26ecc48708b1375e0cb852b037134e60cb8d388da31c543684dd59a2e0d3a213c3bf0ab5107e213841e87130dc41c441bf80ba06fa6e9c515073902d605a801c9ba316046ac4dcf893a37226ddc14f1b7536ce02f8db2889f0dec02f844f0745373625084309b9716b429b4dc9877212326e3c1ff09ea0f3c6da4dc582a236ea1cbc501072d370e31b84c4872f10941cb46a18e2e1a8417f4dc1868618e41b5455f89fa14ec2d3855e899313241ce4d27832e349a6dfc46502b510de0a3806c886710cc24084369b7b0c941104dbb805e01b26dcc4a302f536de1dc83f09b6b14e42a34db38a3e35526d8c2471aa5146628c839c9b5f1794277470b8e221c2a35dc6bb00cd352e0a48d4a872f0de41cb46cd8ce619ea35dc6cd0d750e5e01e83969b5b14840de4dab8692063a6d4c0030022142c2118396842f1094086420f842e083c18a4d7d86f635f26d3c40508a91ad61bc86b48e1b0534331c05100d9193e2948055074513ae386866289bf13ac26f864e9b4b0014001812a9b47000c09642b58bd604ba158c2b506060ac26d0c49b0981349e0308d269b3f03ec25184309b3b15c43104d31868e34c26cdc92d1b330c5c18c88c082672f2c09f8b22825f04cc006812e9b2f365c6cc8b9703b62f326ccc1df03ce2e426cbca7d14e607745364d9594ae2a0414e8a6c9b27065401b81aa9b230cdc2558d628fcf0b7416782d90fcd363e1dc83ee9b1b2c8c5e5813b16a91596068810a8ac3159426a85608d1b1c0c34641b38a1e06ca20fc41f091902ce059801c9b1703440964d898c82131a690c5071a41361e06881109a2b05a468a848c837f065c29581be9b0b120c1f6469b86f2126c24e8398868b1c3c34d40bb868a02ea0bfc16702fd360e20385ca9b0306640f8801c8e130cfc1b2439d86e60e7237fc6ff0e111b960cb852709dd111e06c8447082106ee293805303751b3638986588d831b9436646578d821c4432b46d38e1e1b4a6bfc3791afb00cc1cb4d7b866a0d426bcc31b06a50e1e1b883869aef1c443604d759aea35dc5d481c1172d35de0ec81cd171935d65c78bbd038e2e826b9c48509160f6a6b8c04f1adf01541f74d6d80c20fba6b5c37109e20ec41c34d698692189a6b1cd630969359e0b2833b0232061a6b2c4b71ac70d546b0c6ef0de21aca0c7c169031d357e1a186269abb11041b7c6510cf904561df85770c4e0c2c2a0410f821e001408a436d86de0c041b64649807a0e4a323c0010c92191a6adc2731a3919ae387866a9ab30d1c3144d578a020e420dec197037935561bd864e9aa7065c29081ba9aa312841ef4d4f86f6147c1d14d4d807a04426a5c0d1026106de0cb81b69a930de41cb4d4786f2065401f801c9a8b10142464d438a0e0f541c84d418942123235fc50f007e0e52343c6e50d7d193e22583a281a7034c18a42458c9e1a1a03ac16d00e909061228241062934fe24e8d3d87720f6a33cc0130269041608286789a7706fc293852b0c5134e629581bc9a6f065c0df4d3581ae04aa699c0d102550646196817c820b1c5c37340f5820a03d400e40ff81e203fc00e417d894605f205dc16901760642692c1671a4934c62c086269a5f065c29681be9a5b0c9c1b546bd81d61af4333c6ff0ccd1bde38686f69a5712741ed4d298e261aea693c52d03791b5638b86d48db719cc374468b8e2a1a2a36cc6f10db5194632886d89a4b1294193817e86b312941ac4d238d761c4c37a4d218a76157268fc1ef04a51c060cf8b90821304241c684368ca7194c3804d1d864a0d9267bc2e119ed346e0cc819b062934660e38b9c9a070ccc6814d178d5a19ce38a86729a2b03640c746958e2a1a52689c37d06fe1232688c4030881343e04c81a30451343618d88409a1707bc19483149a130cac07c83569a0f05fc0bd832b022123be19a833311dd341611e82fd0589340e14482c48d6b142c1cb46558caa1ad2349c7030d251a3e38b868e9a03034400e4cff82d2064267ec405086133ee3558cf98e2e19e2340c6f10d0133de191836486b3059c04d832d02fd05f60b380fb02f90d5e0b3817c85d70d6417583568977058c24a831b02e912e60b284ab066e061a238c4bb08e212e267ac3bf07d9) (q (ReplayFast.packedGroup 6 0x26dc1d98a3093ab34dc29085ba937b26f40e58a2f1a6e14840f28a48939f273c78b89d4939f07ec0ff8a268eb30c1c1898227091612144e78a411396292c1ef8a1d040205ac0b68759079e3c6c51c4a4b860e0c4c1138a3582d605b478c49cf946a0c1c18982271496122c24283df139e27240e081cd138e38944e949cf82d605b40ff8759139e0f346a38a3103822e4a78dc379003a136c1ca4f19835e065426c801c948b0cdc1a9475982d605b43ab87590039273e4e783cd079227324e7c9cf079e291278acf150382075c4db4f159436072c4da4a4f949e07640e68a1a949f28940e08a32946b0c1c1898227149605ac0b68a351e2a00740ca8a4e9e2b0c1c1898227149628d478a8a4f8382289a525c48b02d612140b68197003a0de426c83e11e32275452581af144d292e1bc8a4b03f61d641e58a4e9e331214245837907c23c640fe875e9e3313641bc8f1903fe1d641e781af14413c660d789c69e2f07f44e34f1589b206ba789c2a703593c4603c81768aa715342a984ee9e1f141c282842c9e1b0ccc1608353068a1aba785c4951cd13c260fa82569e0f0de41be83d89e0b049c0c64f03812e0602780c48708a93bfe0c4820b820a12d2103c20b05de081a773c45f1dcd37666ec83f495670e941d98ab29dfb02ac1d083f29df71184260441b8806106a775c31904c23baa77cca91187a074c60f4ef789ca177a1e2c47b078a106277ac34704b317ac312425584b20c2c12a4ef38246119422a4ef181f636e2768c32b1da13bbe31885eb1b393bb62f58dd09dd707b41044ee98c6e3b8e2b98ee29dcf03ec2174ee588da3b32771c3470c4d3b86048817a9dbf11b474b4edd868618ec1704edb881a036a76cc3a11b1d3b5e1738eba85c30c8c17083689dab01640db4ed3867e09e41b24ed181f205e2767c509035d33de19f8cf69d9b127c2604ec9893e3b22765c32306d13b2631d84c49d8f0b8c1b44ec580ba06da761c50903593b0623684c69d7f127c2624e578936395a75ec6351a613aee1938368847b1a3c11e4d258122349213dc33f04f60daa67bc27919ed3ae60f6826304113ade24f8dc29d6b0ee41ec4eb388da1302758c49f1d5f18cc2624e9b87823a6a756c5550a9e13ba755c49b08ce1302738c63f1ce137061408dc09d530cb4047817901da03dc729848300d200746c08e87018201d2753c49d09813a7e0458e9e9d4b07bc13a80b10b020d1c12b4ea38c56131a750c2d904e20d4274fc08100393a7631984c69d37029c03a4e998a0e352274bc63d098d3a5608084309d270d1433e4e918a160e52747c52703713a2e1968e8a9d1b07146234e8b893e394a743c08f02f23a1c1134e89868618d419282e706d13a1e11080f71d0b14240d84e5f864a09cc72f4e83880a114a740c39f09dd0b0e0da82c29cff0a0473ec63f1cf70b9c1b64e7988c6130273bc101055d39d606e82ae9ce7127c4204e7185c60db2737c3431cdb18d41b54e6b80be34ca351c289036a1a8c34982389cd303840ba4e67861e088a732c30b0445398e08383569cc309e472fc33f06d539763208e589cb70a243504e5988ce126c2614e5788b6130a72ac03100d9394e047817e8cd319cc3344e51844207cc2ad4e4f807606aa726c5030359392e0d681ab09a6000c69b4e498a06391e01881ae9a03015c6804389882a0e22127c059049d391601b81ae9c8714340d64e3b8a1e38ea71bc03b1c6d390600181b09c7f00ec28682a9036138f601c83928a7f143c01f839883ef14fc0fb4e3b807e352271cc445091910962128648885700f421543e787ce123271bc5031c6b0a940d84e3387761502151c0610379090629081b8842308440de84d303620a8412081b68423084415181aa8caf083418a45198086146432b80669c630554036465d8cba01f2386c0310e1938be369847e9c5b134c0d74e2b81260f72714c12301b5389e0298dac9c4b140c0d74e238942377a710c50f0361387e18582269c3b143c0d74e1b806206aa70cc0f90e070cac1f1c4a506ad0f761ee848307c51b2e1dc83ec8d9303440598d8a849f093c38143ff80520f2c1ff44c9896a1a9437443ff87fe1b2c3648d291aee132270bc48707e1385624583ee9c270e6c1f94e1189ba156a691cd230a65383e1a0836a9ad70f246b54e0d893a12fa4a7c6730975224e24e83d88c3700a430d438989f20e2243cc879112604644a74879823a046c43c464b8c96028a705c0331c1314041ca4e078aea34da702c32706ad380e29381bc8e271c4c6178c19039a308a325c4eb0c95380624383da837709240dd46b58a0e377a215c42b0d6937fe02a8d4e9bfb146c1f946df8dbe0fca264c4c9070d37ee27e8dc78b4e14da69dc5250745186e1e58d6a8b8b18742e2861a9a0f121c1f74d0380fe007238bc64306d91c5624f817a8e271c4c61381c918391c4e0e881e3182d1c466f584c08e1f0924381c5271a6d1bc661b83a518691bbe1a48cfe8a5b14b41d146e382ce341a370c1971a751b7e28d8dca834316246e34109894204220bac16302e906160b28184831305940c44193832606820bbc16302ed05c60b1817082e7058c0b9438586e20e1235bc2cd1a05062e0b2818a830f05940c3469f8d6e1a7a341c6b70d0519be35b866e8d531bc4377466d8de219b232dc6a90cb51a2638186888d2f) (ReplayFast.packedGroup 6 0x33c6eb822d01461984275865f0c8e1b0c03e84d113860f0c35f8a48808f0e1450989f1147628fc02381df0a2a28741ce8509043e1b140d089cb0cb6000c010806711aa04e44f244fb89f6079c0f28a3689f7274451f438589f614746fd8385043e06840c989b30b4e153c02c80611399169e2fe84fb89f60c3428d862889f70e1410f81a10006389427e81b10022065418884890b4e0a9c27d45a789fa0e1410f81a1000606c4008819313660654189830d062212242a780590372095c29d84ef0baa172a2a7c54f0fae28a22a7c1cb039e28da27dc5cb09de153c40c421f806e087a1c2c193070a26e44da819303aa26ec30989be870b0e1450e89c70c26288a1c2c1db03ae28dc3098a3c848f3c545148a1d038a26e200fca11003e091c27d838513f207144fd438589fa08542d98a310709091e0c981ad137d007e50881ad0326007c51389be803f28443438509042a169c78981ad145e00fc01d801f0326235c12389bf13e627640218a51148e27a45298a0502721aec4e44687941606b43438a5091af05ac244816900ba34e446b468783be27e22d3c1930b4e26c43438a32936326ec4e289c08b4f064c51789b700061c3c50a41ad83260c1c18885a7141e14245178215007606b41578607136e091c4d849b793aa27044db81d1137526c62458a0f145e000c4d845a78326169c30989fe8b4f122c2428a2f042a00dc01f83db0b4d27fe24589ff048e26c42458d6d13fd169e2d38560943702c40634a158916091c1f84217807a085a4ffca1513fe2702507ca0f1417064c4d949d593aa282a507ca0f0c2613ec50f81db039e286a50fca2d038a287a507c9f903be283a519ca4303be287a343c1e70d0d285650a8a33038a289250ac1d303be286a505ca4303a628b24ffc9b7038e26d24eac1e7039e28ca4e2c1dd03ce26d2343c9c103b6289227dc5b309f5087e284821f035d13ee29088188327271434389fb0a42064c1c2c5b31031064e34389fb00a6064c4fe81a109f60e12343c19313fe07240e18686938b064c4ff8a0f03ba078c343c9f909aa27f20c9c19302aa282a342c0bd0182068227dc21f13a913560188a2e832728d400f8033006200b40178a4b09ca135426e8a4f03f2153c4e289f9140213ec5038a1503261a14343861b0a6e283a50ac9dd090a1224149829d142a177c305842e949f28d40168a4e949728d40168a4b149f169c2458033090a00b41ed8560949728d4001802d034200cc245848504fe0a0c1ed8a35005e00c418383110ab6141415982e89483043415944f782d605b427b4a3982d605b427384e9003928d6036848b1ae128c626e855c945f085476749c387520e724d8c70f07e1091e12380590e1e122c51845a78916169c4e189b1145e091c518cdf107d928be4d889c30b6603044d98a27941e074c4fd49b19386169c4d84a2199f60d4a4d8c1a100b626c2509ca3f075e28ea502c3b5148d278634686b0938727842d3c9c30b4e16a40d0848b140a26cc6b689e6940b122c6b749c38b52169c0d08059009e270a10bc16b02ce085a4f3c9e71452079451949e78396074c51f49e189160fc23ebc1e114591e7627e851b1b8d157e2f5845089ef136426d801c8343068427b824f019113de0d08313061a26c427b8d2e870b27e40ea89fe834303344fe81a10f3a0e144d88a4f09fa1f5c6ff8eef0a6d0e161c289e107d628121c2c9fd06260c1c3ce82210342122c2af84db09d20fc41c28a4e8abf03342af89e382d605b41bc80330039157e4fe8313060e1e7411081a1091612141ed8a4f0abe0fc24f0c39b0f3a27f44d88a4f034214ec18383130f3a088427e838493af13a42b1479d940e05b40b58d47091612141ed8195019a00c400e89d7138a05b40b58195006200746a38a0107960e943ce49d786f628124eac03114690e162d3855c81bf34a432380df0709270e4e189fd1382072c51949d183c2290a4e7c4fd1c2214da4e6c48b07e927261c489e8938f075c0f08a1e938727f40f289b29363122c1f648d7826a349c22840478092011c51d8d27145123560f381df146e38d450e48b18b62156a40cc4fd0a6d1f5e245851b0a3e0fb23acc4dd0ac509160b58169026906864fe81a1142101f6037807c83430c1c18982270eb2068445889b3048a00cc5008485091600cc1f0802f006207fc1e787d713c2279c2ce88d70382278c2938e068faf00cc018802f1362059c40c806b0fae038407188bb0bb623524d8c16710320c1c242831109120acc21a88bb01d22352122c9b1006600c401789cf138e07644e982450c0e2742122c9c3138e27341838485062212244eb82b3086a09124dec1d7144922c603180cc8df7175415741a186260c340d084f78162095a122c415053a22f20d0c1a1048a13dc37d46fd89563bfa37dc9b51e2a079469b8521144913de12281a11e2a075c0ec8d370a422702122c9c5090a122c3ac803307c20c1c18982270342284c4e780330b12091451083cf1162235c11889d51435091601981d9038209141e78a491aa628ba122c1c109ee00bc2c48539003e059c40c854711ae1bf4122806b13aa064c3eb80e113c506865098485091605b40b58d4707c21d64018801f060e0c4c11381a11362072c4e48d370a4207944e941a18b1207fc4de83cf09ea068445888d70df608c4343838713aa))) (q (ReplayFast.packedGroup 6 0x11746d34eb98bc21ada46bc11b028119de75c867711ad0a5614a82029e8f33ec4e84e818c6a1892126ce810ce901ce12680729e8b08847a1c509047d00de01b89b69b07174c6c1423f806206c211dc23f05ee08ea7a0c31f092e03a40ba4f3f86660d4a4e8c33b13a13a4e33981749c4300fc71046978cea1a5c14f47eb823e12b41628e93030d1f8e3f1891d05ba1faa3f1c2d7059e1f8a781cf03123a0b644a54f03859e0b4c49445d78bae13ba2e8c2cf18b1173e7818bcc899b174426685ce9e7b0c641024f3b80060432582c2af00760ab2286c0f90a1a3b4212dc58104b51fce582894b05ae1fca1fac2d71699096e1fa825a9e73140c27f82b0914b047408c88a49e6f0efc6a249d99d260b022bdc57b13b1094602e82509e6b128467e4f33806a00dc1584f31894235120fbca7d14de071c536407380e607da4f0c9e11e5928fe252832b147d3cbe206848c9e5b0c641aa4f2b8cfa3a0633581409c8b0fc41f983bf1d0114362868e4505551436155850d055d3ca634082fe9e4f00bc0864f2598de31dc2c68c72841319dc1044f238c56122a78bc3431e2d3c860f6820299fb117467e4f1f868618d41704f1d89420f6278dc67704053c660ee8c46950f2a5c54381dd15353c5e31c8b089cc7398c5398ba303a62f3278ac16102ae119409a4f119a2e0d4a343c403095a1a1a334c66902893a3624b8f1087eb349c1fa4c27824a0632544ca89184e3a345554a899512074c0ef8c169e27125c18d8f1181c605d2781c1c717450d9e7328366955f2abc62781c518552a2654481c715293bce004801b02193bc61a083689dd707840f281cb18a9175620585e70baa289a773cead0a8213ba754c58104b5153e256854e9d2b063c02b8cfe884f0fbc6c78426953f0c3c1104a9395262a7a734c1b512c10b1e1e982c70c4d399e73381db039e2e32733ca6f038629b2731ce6303a2073c53e4e639752079c5374e538d3219c2719c4651ad938760ee8b8c9c0f11940af4dfb9d1e37d66eb86229bdb014c0de4c8f991e322c2c28c8c9bb30e0420c4dc782320b12083c4a3020d2b667478ad89b5f01746ec4d9f813635c62528dde9adb375c6f881b700ba115a56ccdf11daa0fca549ca93038e2b626aec63116112c1658282d30fd5341614580d105552c1616a89628a972c144b145499ad213ac0c78cff0ace178408b809f1a09132e2a584cb0a9135662ed81010561351e71d83dc8adf0ca42b782aa949f0d245274d2f99f21aac68fc2d3069d34562ab8224848b35a42b4824493c327847754237846e11e40c446e186921b82688cc43048231ca685c5e11b392c262b88626960b06d448a452b8336287213bc27703de0d1c2b982a704ae14ac68f4b038ae635a2574c48f1a1108de0b28cf90d1e08dc3504adf86120c041574a53824a37b2528c1ed0409293e0598cfe93ff026c4ff423d83da08f2526c1a5016f176415840b3816e02ca525c11f095a0d3c67d81869493117c2028d9e81730cf40c440b5817202d2523c16b0516342a521c1a301fa0ac251fc1031e0528f60da8ba28d1b3bac33bc68d0ced28ee2518d12946f017469b4a3581e6040c00e4a339a2e0d52516ccfb03111b86370805919fd20060da82d318851f46400811f0fa128a6077801c92bb063c68a813090fb1fac4ae811b10f9289e14685ca944b0ab41578a23807606ba336c66d0d65287e2f58d588a830efc2a04a1d8516007215ec5d90c2908f611e8670846f08dc15e818493ff12940c0425784a627fc12b4a1595d2071c56f4a1397e22e4c0e38ba4941f2c1458181c71611282e19b833310f9281601b8e2493e70cd44f949ff80b206f24fdcd1705d527d6318848a93e70ccc47849f1862a346c0f984ee93db28846b3465799f60d3a150c3290542195a009c0130261279e02981b693cb18ac69849db869218a2083c107030127662bf84ee93ab18c469849d383e638ca4dcc32b1371274608f84ad030d2736080843293970b7c175456f861e08a22b5c56b0ade13ba23ac6e51d510ffe1d283fe878b11d41e246b587721ad24e4c3410b4d271e2548d10938b103477949c3880a3b9a4e0c31f1cd126fe19088d6937b12746ef438980560e224ddc32d1ca526e62518e62936f140c0d849b5807e3872296c0610a5906ce01f81b29363124c1fd84b691af126478848d58932375478847d78a5211341d146b58d6a0f6a372c08f1da11b160488ef08d87046425c46bb8952125425a46879aba061a342c2d305d51986195817c8cb712b408d81868c8f02bc06345a784fe0daa2a7c09f031113ee0578cfe89d70d2431244d18bb63a52245c5711ad1107e1948e6705590f4e2be85e90c410e762f58616870b17ac31042f5807a107c74c42c9894a05fa163c57709dd0a9e1a385730c450a962f48dae848b0d246b486250ada36ba116c3d307aa12320d0c2c905ea0b1a0a3cdff0a0235f470580a389420ee46a2407d80a203440a381308093017c2258244808f013c34240218126156a00fca11003e0e1450589e7008e087c0d08061070a282c023821f0342279c02c8020808f011c51f81df1439011e0f289bc8043282c24583f50a760e14188848913ce149c27d8df5008e07940eb8a4d13b627d451283730092142410f81a113a60044001802100de1b940d881af054a0a9c0fc89ed0b96) (q (ReplayFast.packedGroup 6 0x327c5e58ab707523f4c6554bcb930a22ec0348965037a314c0da8d31122d22ee40482df17950d9e28084fd0a6a140c2fe85f10bf617d41b3444f9726337c6738c890386161c63081bb19c10d9e227836711a63f247eb8930889f22ec2274c3587fa0fe44cf48bb91763f242638a8d07fa169a546cb931596076c65748bb86ce131c1b68fc901860f7454683fd1726337c6608caf19c62bfc14c83cf040222ea546c8e3127e267c0cf880587f22e4a227c367098e23944d78a8d134e3c744d083f7089e20145c98fc7033e2502227c4c7135e2a344d38f1d13420fdc1b388e5089e20240328aca951b0d9c4728fd5089e20240328ab705ba3f244a0444f9f92057c4a0844f033e30dc54683a918693f561b388e51faa3f1c4a08fd7833e2e527eac80906da030c1ee8fc9134225041c182dd193d3f4e227815e900b10cc017806d001a0db40618fc902160c9c4024fd1890e120c2164fcf9f9e2a4455d81c315393f3e7e781db039e307a7e7cc31038a315a7e6c1e103b630a278ec4a1085a121c78e4fcb894210b21b3c27f06cd33ae5c98ceb053232d261dcc3b03b632e279dc00d1e750d9e19283669f930c8c7cc83689f8f3e641704fc58db612ca7e1c1190676082a7e0c46d1b113efe36681869f7b2704366865a9f7709bc7964fb984de0d427dbc3470c453ed60cf8b929f5f0c7c0ba4d5380b2354a720c1b9036e134c7204f0b86363eba0c5c33b0315272619289c886270c7c78542278626007c2a18307044d037e1b880de8d470ce43514e87865a3a1a364c0570d91235619088d49e230c6c7884fb3815e032a568cabf07622b427d8c32102ed3ebe19088ce9f5b0f7411288691c753eae23283a29ab30b946ac400b8016000c04e4f119e2205da714c0ef1c513ea619b865a9af30cdc6bc4fa78a5a0fca7d2c05f07453e8e54784b69dcf34e422841f389de07cc7734fa1863635927cfc4d307453e76243848308613e6e19081749f330c2418082ac9f2f322c0e98c4495cf0f3c5734f8f832a3e3a384c3230e113e5624a8840820f0cac0834f9380ca050a7c3c3b519812a6e71d821307b92a667c38a98952b2a6c54a4f91863605da7c7c19904453e365d98a71039e2e827c5ca71177a074c5d04f898a86007a714c40d1c51142e35f83910c92142c15844ff89fe140c1564f87839607946314a9995320734568410382060e4a7c2c5011a913e0e248897a9f030c644304f7f99f63cb2775c4950926124442141038656040c01c817895373bac54d81cd03c62a5a54dceeb1536072455c41bf837e1142046c08d0039275e26d89d69c8f14247234e29851638a23acc4d30eb13df619b835485531afc1544f7b892a124c42445cf8b9e2e42154c42f055210b27bcc9db0692113c0c749f1865227c27bbc495092221327bac3010c513dce4a689d112fd28a601a8a289ee319cc4df4f6f87ee225a283c507072130be0178a2900d9010607e8040983b0c6c18c881c951f04140c3420b8956082c0c34a2d866e28b2543ca8f185e30740e381df150d30be54781e703a22a1a60eca8b03a63062547ca8f183a070c0ed8a86983b31540e28ab8951f30bc60e81cf151d3db67b68f6f038e077c54c4f6f951a074c60d4f6d98722b440e28c62952b3db46218c4703ce2a527b6cf6d155607445504f6d83a6073c6394f6b85163daa226c44d07cd3dae07780da9ed3070c5c74f678926227a7acc49312ed3c161958167143b346c50e8314859302441644eff896e3bc608281889cd30cd4796886085870ce41614e0f892612444cc4d4b811e033268bc4ab066e3bfa5a3c4a90879004e00580129387128c4dd45cb8902172a4b0cf410d9a27422ebc0af1e09061619e81650309062e256811f0315174e2e985d690d30ee40498d508fd726fc68b8f2c8fc702bc3774677860218922e3c0790a8a19da2d3c93f0686169c69886a1068637ec2e3862504b21f8c17387eb059e258a3f5cd311bf6152c5d147e38bc21f8c09787d110d2099c3f58b4d06ba2d2a3f5c5e106d217f43e8812f16921fac5ab8ec3038e2d1a454c33d0cb5171e69889131abe1a84454833d068618942f0856712c2171c167828905861a74349890f11c2169e19285a6921f097c48749a984fe34b2487c1ed047123c64da8ec311d3364c1ee420f841e383a350c34109f5061667c86990d42061411982c090fb364c72781788fd71f443f58b5f16ae164c5ac486991d221a44788f65121d1f463e8887c927b0cec7ac48a58946270a402c4a302fd035e06b83148fa322943e847eb900a24f44b088a913520a2416887ea8b8f39a44894095812a0a4607b8178841f13ac1938ef10692063c74a86ef1ad2059c06b831500e6083c0bc82591a95064e0c9822881af035c2e382909ecb0a243f5c33b0fd53d8e0db89e700ba055a7b0c383198d3d7625280f71eb939de2ed8e7693ff0cb44ff4a3d859e28f27afc6b50ab93d7604b817a9e9b3d3449f4f5b8bce17b4756422f845e0b02613c0b3184e00727acc67d068a371a7abc1ed063a1932707c3271c1d371e14482d11b8d0a5e345864d052e08127aac99f11c615144d74f53859a195a7a8c11f1695021e04382289e9317ac7a442c585a20b1272dc3391cb51a5e18f80e10d2e27027a7c303044d3c3614482cd1e193d3616689629e970b6c78889c09e93) (ReplayFast.packedGroup 6 0x156c393cbd715ce2fca38fc0bd1f461e7a38dc0931a7d171e19085c68abf0c9c769860f1cc111061938364802300443e1437f822e348a095c13f162900463f1801080373ea467d8a448023157c220872f0abe0dec00d801106f204ac1bf878b0de218343d28b51169e0e9c5ab44418abe1104670801b002204ac1bf871b0f3600442af801b02560dfc3c58ce10e661c7a391c31b18591c7e008855f003604ac5af471b8e521c8c38d871f0e4e18b41388f470d090dfe1bd837f0bd61162399c62d0f9111063a686351a62157c397844106761d82220c4ab15f2178431a834304b21ef433e83450ca2335c3ba811b0882271c239877d1f7a371c399878102ce28ea3bac7831b8e1dd23decd670cb61e0a3b2c49506362f2a39ecfc51e81157e378855f19c20dec1bc846b0fc61cf43b287471dc21d343de879b0f921e94562862d066e2f545f0820b087617dc5ef47658e7a11ac25787648f6f047c343476586f21edc3d287af094e0e0c679474786863b5a39ecce11c6a1f8c39e87a507fa1f2239ec46b0e7a157c1bd837d07da0fbc2c0809f0e8e12a425986e719f21d344e8876103111d1e3a3876509560cf477884b28e7b1254248873c9f8f18342fd84ea9daf18d476b4fa386f60de45f18bd7075229e2334ce8d01c619a22afc4650abd04160828fa89ee335841a94f1d9ee21ba2591c0e916453c1e1a482589dc3124c3d74761867a1d82527c0e5149d041608284b29d970cf47de4e81823a30b234bc2d7033e0a2434b4ce186f60df467049cd8bb611ac4e6414580ca051273ec383163939ce1428e709ccf06d45d54e3589ce13641be8379094a02441f089bb0ab9041e04881069c0312947704d41875229f21a0c3411d8d335e1718eca99a326fc3d3c6db08e11c963d380e30e4932ae54281c5176132260b3849f1a25320e2ef861c8de31bc43d24c6183b207046314c5f86160d9262ec2851cf92afe5e2834d1769130e24f84c28de32afc27084d906f60044004806d0de206c464182e518ba32ac0de81c918bd31760048011157e01b43788c8309b206c427082e518ba0e9465781bd0392318262ec4e100220de464f81bd03923172641c37b06f2320c6a08cbd19ae321e1d88cd09907002426c86f1035e13841bd83790a6e0a0c6418c868de30dec5f283791a82136427085370de22afc1be8379190603042d683f0990732241d28c829b830c946e04dd3874e2f62378c01109c20dec1bc8dd3074a1bc40e081bd18b9374e2708011172607040de8c609a83350466083a719b935061d583a519911e2e3c58119023a1d1a562c7b707061eba55fc37b06f2350455f8ac5074a2b2a6a0c37b06f235041d683b3197935061bd837919820ea46684d2389560cec7d14a07893a3c1a25eca07097a2fda2afc37b06fe157a679ca011a2512f625e8d1299d719d4369841899cf0c8c1b54ce3879a2f72670c57107d9186e30d83b11a451af60298dba89eb10541c4829b0d7909ee193827a805313d40144cb988d610ca1ffc9b501261afa026c04d07fd0f3e0268dd2805300a41e74c8d807638d261dc3c913410f3e1e78386986f17b422845ab8a3616ac29b44358942380421a4c3583ee077c0e98b8c830b0cdc18b8289069e06143554c2d81c609347464bd3864a0a041b54bcb866e12ac6b24af986863a02546c341031d293e08c8d6705a23caa502c3b91a8110de028802f086d20162ab88688b37070c627451d84262812227c5f50bfa2f4a1b3c44f1796293c28e83670a0617f42fd85f5151a0ff41fc89831c1a25da227c59b0a0213f422780c307b9113e5e5836712ee147452783f91796166c402825d09fa140c2fd85f5089d2016527851d06ce140427e85fd018620141ee8976900b0fe46598c9d079e030c57c459b9796293c28e836709fa140c2fe85f10bea201461a826d119e107c112892d012625dc1fc8ceb0b3632ca402cbcb149e14741b384fd0a0630b413681d5119e0894049880512ed30b62fa85fb09fa14746488c8d0b3232225e5c51d09fa17f42fa8271185a2f2c61b8c3505a6231a61bcbcb0a3a13f428185fd0be217d420f8271186a0b64169891e986b31f463a859918dd2f2e6168a4f0a3a140427e85030bfa17ec2fa8bcb186a32e46708c3b04ea30dc6f88fce986f30dc2cc8a8c99c30b4c4b18e0d12ae0fe45464cb98c5a30da61ac5f50bf617f428184fd0a0214745278c2d179638ac0618c35098e32e4169896304e20ff42274cb99972267c1fc8c9d079e2be265cc3fd0c5a32d265bce6717222e8c0e28a72987732ac64f83a9156d30de61d8ad497972f2c26388e2986b030c26383dd186a2fca37fc6ff099930b628185fb172a14741388a4f0a0213f429a85fd0bf617d461681db186e33cc56a8c9103f2030c26383dd17963d5261bc5f50bf617f427e851d04e230b40ed850314f6113c2cc8bfa985b32e465b8599195d2f2e1fe862d19cd293e1b3896f12a217d42fd85f10bfa140c28e8a4f05b22f2c3168cb89797265416c85eb0982265424d8e73131e03a459d8c2d13262f2c08b811f1b56225a527c4db09b2254449882d30bd60ac44c98c370ff603bc07e8c2d1796047c5278896986f04746168bcb96f234e403e8c53038a2ada45dca33097514762fa85fb0bfa14d42808367130a147445d82d312c922ee4c288bb132e)))) (q (q (ReplayFast.packedGroup 6 0x2cb63d58499063613a426d8199032a05dc03b822904420a0c2ad4b2b95ce0ca44fc8749066e1ee43a0831b03320654049822104ba1e1c575cd2f13a12b9e595875d15d61d043198ae70f0e1cac199846d0fd638343d54b2b8c562cac760872a965718ac573c1370eba2bac3dc8741001e0064098878715ce04745a54aeb84de09843e28ee90ed52b9e3c382d506661d7412e88d515221eaa570c2df0e552a065ba82bf193107fe14e877883f707ec57581ff15ba07f45704a718956359a52cc261069d27e60b489f884a715cc12949fd8bfe13aa4fcc3491a3514ce4fc89fd0a662daa4fec2bf15ce310a4fccc7b15ce2dca2cdc197032a30ac2cd8c7c848f0d0c123436b86d61d721afc2e306c9091e123835f0f17001c007806c86bf29643c5835f1cf51e2e3ae878b0332066c18a819513f207f44fe4a6f800e00640a7810a94b30db431f8195032e30d426c436b8f8a15143d54247848e29641b54a6d836a2d9a52cc3270646296473d87790e8203843954a59800e006473d810b0eba065c0ca8779033e2cb459581cb14b10dae1b58247832e06640cd819514da091c18a4a6d86be065c0ca8cb694af306c0e68c3886f7065c0ca837a8f432a840e28c428f17065c003800f0f161e845d08d61038a0b9c0368a708f43065c003800f038207540eb8a6f17460b9c036478b832a065c6ba84e9000e003c5c68b99171e072c3c58a6d1cf601b23b9c19903360c947c78f890629177e0cb8195196e06540cb81f70c262e540cb819503ee184c5d381c514f5105608886411d7e04446e38e5d0e560064003810b09b613b42ef87a109b6001c007806500da352420a471d9b1a1c720a2c61303ed04460888eab1b8e1de4395874101c205143d941119b8e001c00c8ecd08ce044470087ab0ef2371c39584db000e0e643d980e5163a0e0c3d04415832a29d452b8d95150210543b94cc3832e06540fb4c3589c6136c29b41f7986a07dc5d481c5172d1e4676f846d09c6136c00385371f821e543c685311d4e36843c783950f220fe41c18cc29b8f1de423680070032130424d849f0f66044c59187408e3b371c38e4da38c663c1a0a2c72b0e821de47a086750cd6368c0a287a09cc312b408d8c2e9c8b0b3c16c877e9b8f0ab43bc872b1b8e006400382ad02161d040708b1a9c6b0c7c7a54dc79b8e0b443954dc78ef20ab600380190336065415682ab0bb604326b0cd611b0128b651682ea83f707fc5cc81fb177d07fe10081ff171d368e395877905b61e5a6c0c197032a2e445d181c1176535860cb81951ed22e82162c28905892c4e1668f6494cb015c02f8de494b7296c5328b77027e2c4a52dcd6114b604f459c4d61827604e455a4a219442061a689c9cd0d7e3562681c33504c21faa680c63319e711842634ce18236082a66bc4a9155932ae6b084b49913115424084be98ab0b6c617463b8c760d0c31243d187060f42626cd3111e530be19b8c279e56061a5b2c11b0d0d2c562be857709dd2b9e15d82b7189914ce5b982b916c901c62ad855d043634f201ac51509e20e9c299400980e200d40044ac599fe0c040bf453b8a7614942774aad892212d2548c49d09892a3e2558a8f09652a2e316820a8a4f0efc2bb83f08493149c12481b88013002468049f1801227c20f9c00903e514ae004852a943b002450e4a7380123c12514c0091451294e0048c2e946b002451a45d38012174a51dc009184d281e0048a52929f00247ad457b801215ea3e4c0091c8915ae004856a858f002416340b5801202d2059c009016509160048244854b002415247c380123ab207fc00901fd154e004855281eb002407a47bd80123a7a23ac00908e91b2600486c88f6300246c044ef801213ba00ec00900391ebe0198055074635f405183948f5302fc0bf47a780660e4a3d2c2cd1e7d1e7e49b88c10a8a25023cdc60105591e2e27e85b10ab91e0e7ab86ac8f03127c3bec16701221df4700401b85b6006a0b9c0e302e51df61dc82f587be0bd469e4775861e0c14155420786ce14da046c19f040d020e004808301191d8600480891a051d7e5a68a7302722c6a3a6c0051b451cfe7c5873f14fa072c5d4473f83ca0734537473b85b209ac175473788762f92399c3171d411ca64a786e88e4b0c5c16d83528e37046469147138e2630a461881e115211c4e3898abb03ae31d2389cfcd03aa2ab2378ca93038a077c634465799562e7a26cc71309b207540ec81c118a9136626c81c31e31139e058825489c3306461181cb1515136662181c718e50f1620180e3078a1a9a25ec1b516910df632b8fa886f730ac61f81cd18410de63d3831280133384004401180ee0322004c0090021005e1e583c915d500260048c89002e0de439f873b07f21cda00bc017140d0de6378800906fa11b4644837b06f21e941fc84670e4a3bcc58e83a5163d0df63d4879f08ce11b43948c8906f21ec477980e31cf9005e27384d90a86156c24e801f1a25002638d84bd00120df41bc801700223224270889301391c7e19b8fba8e3712f427384d90ab9138627384d90aba1c6c24e84e117e51c6e27384d90aba0df41bc8d1307c22844270c7c90ebe15143d744bd80221c7c37883790e36139c27084d90ab612f45f985930a6e2fc2397c33506a91c7e008837d06f60fbc1bc871b0e3e1ea427384d906f2) (q (ReplayFast.packedGroup 6 0x2d74724804f00862ebc71b815117a20adc3f482df0392250c13f8bc0809f2ff40228a83009e2e74018806117d6015428f8fab00d901860118bdf074a2fd2027c61317a2010c0e18bae808b326427980439c4e2a0c5fa804517a2013c0a38b2900462f7c7138a8317ea0ecc0228bd103b62e740f0802b1b6214745868aed008601bc1e580670cb234a432f838700f6133c06f40459c4e2a0c6f98b5d008a008c5ef83b303c2051c594802b00ce1964694838900c107867138a83028e2ca409c8df316b9051e29081471bda2a0a0a3cbf500462f7c01283b31be62d740228147173a38dc71f8bd1182604f427c80670cb234a41c383c90796302c10f8aec828f076c64c40618c12304a027c1e11781008e011804f180a0e5c5fe403d8a0200f41ca405983ca1c3c5e0404f8046013c5e88059173a077c0e38a830d7a2eba02cc50f1919013e011803d03ce07740e88a83173a2ebc615850f1c7604040d84023828e30140278bc100462f440f381dd03a22a0c5ce8baf0066143c0d7827513cd00fe28a806117d5008e5fe804f1782051c6028b29142e0f3c5d783ff1506144c0118b9d007e349c1088beb00b201741d78b0d16ba092409c85188a270f3c5d78bfd07fe2a0c0a381df18090ffe01981551bb50f3e0a38c051a3200fc0278bc1145e143c0d78147180a074c5418d7f10d21afa151cd2703a62eba030c5170a262ebc60780610e1d075e5fa83cf1619013e0a38c0507fe2e7401f81d705462c34027842397fa078c2a341d783ae2a0a151c2a3173a0ffe0a381d918090a8e04f825d07fe03220ebc14703ca30120a3ca1705462f042118beb028e2a0c6978a17028e2a0c0308d5303ae2e72211c2a31782140429c851b084600cc7058d490786104c7138baf03822e74724823f0a6e1e740fc82930bb6160c6058c130997133426586f70e0d108e21182a3019514e62118e128547108c2808a1705462a0c0a386de85472ca42118bfd17ea2c3401182a317d60eb46fe85010c2614dc5e885ad18f6146628c8c0e8547147c3098bd1039e0a8c5d744f3839e2eba211cb290846015c027805916ba2a0c5d78139019e008c64a8b9d03962f045fe8003136e0a4c71281f9145e302c6d4860d1c761afc60d8c13182a104c1e18c0f09e6161c0758db50dee1992211cd15173a00fc5fe8e3b0d7e108c6098539178236b45d781c903962a0c2a3ce3117a114e61e18413145e306c712860d136e302c60781f9182a0a4c27985390b0e151c37f86f89aa700fc6a78e09014638ea697c1cb175d345664a8baf0162354a64ccc6917a132560e08bc1018207145414c7b827e2ff41cb8b2898d3184c5fe4c438c0e304a203c407140930e60028003026130ae0188dda9837146c2818dca980705ac3de82268db70c4c36d86ba96770c6c6b14ab7967604e455b49e184c227825d6c6e51d0d2a5e12e8a968cef19dc20a401b862e006a0b9c49702e50d0619183408eb70a0c3ad43cf87560f3a11fc503047d274e2a889d28a930ce42a44297863a0a5a4aece9512b9037e01580de93c30cd44f041f38ad607ca54dc21515352e9e18b8f0c89a311ac26841039372040a5cdc2e51ced09163188244972b028c70a816d02d60e84041801d071a35ca5b9c3430c6a0962597c5e115f12c3e6ac89b513991de67b884b48eb7024c68a472b860213ea156c75b161e2dcc192825d03320654110808f055a1caa18ac19903360d0c18a42ad84ba0c9401083251cfe0b8c156472b8ed61d043bc825d064a065c0038019004239fc31f872b021603843c381b5165d2dce5878b6b8f2e09943b54b0f9d4a1d6e12e82470eaa09c4132875b04a61d3a118c197176206545cf8231046a2f0c58780c1038a2a12596c11f16bd2cae0888796804313a426d8199032a08840108f8e8c3f065c5d8861f17592c4e1d183f286f7065c1bd8b13189e071c64a4b13838207646344afb832e06543078d74952f065c0ca84e10382075c54b47738ee6091a57bc3371ea6274257ac5e1162522ee18d80e91175094e0cb819904a52b7616688d4942b065c0ca8a1515b92bce18d88ba95e3121c1f284508edf39143b882d30edd2b9e0cb819515e22bd40e18af684370c040cc8195043608a406187b28f73065c0ca8bad1736071c601421b84361ee427484e30c3e0c3426d83f31bd6031c3d7807094830c6c24c8174824f0634271800f018e0fcc1d18007001e049c03647b981821ece0cb819503ee183c65b4253868e094a3a4c19b032a0ca415541fd83fa1d0418d87b30ef23d0433986ad16d60d4c166878683fb04443df81fd0c561d0431687b90f661de43e28a4109161d22520c9610f0d07f631581fd0c5a17ac6ce87c483fb1efc088cae708c22cb45208ae70e820d2c0038195002a0444156830706522dcc5b5875d165618ac70687ab013a275c03c878705aa2bec46a81fd15e52cae3ae8b6b06362e541aa87eb0d5a1eac33980a316552e56135875c96e729043954b6b86661e1a596c2cb0e820c6c3c38333165a0d3c1388e970f892cb652087410d5a19cc6d08b2b8f663c4c3954a4195ce118c74e46778c6611b4595867714812cae0038019032a11b4233810d1655290615680070032066c0ca84670c162902595c5ff0be60ac2573c34b02221ee43a08ae7065227e43a48b2b165a19c467c89d10f0d) (ReplayFast.packedGroup 6 0x1c27184db03321dc43c88793009a16ac29b878d0b62088c3aa819f17260fdc3c783b907e202f40e2404d809e1dbc02641118032013c0cb8195002a1364003819b0f350066180804f0ee61e5a00ac007009e2bea007c26b0559001e027800706da001c173878b0bbd001e3cb8147003209ac1568193082a04440038199001e00541a38a728327013c0c9414796d600660eb801903c2077c1728415028d07860278d608033013c003800f00320434036804c821b2b840f0877e8033075c0278197000e003c00c819503be051c6dd8a890c263684260849f0219051e0eb804f032e003c0ca81471b3a17f46dd8a8883c30b5c39041df809e065c00781951b762aba0ebc04f032e003c00c819503ae077c0f2814703ce0c0412c8135026213ac0f0814b0bfa2a220f0c04f032e065426c85f105621dbc61181e11661079e007801913f23bbc09a41e583be003c00c841503ca0b94098846109862caa0f2c415009e065c0cd819509b20aac15887490656181c0888e0d009e001c00a809d03ce2b9a0efc195032e013c6ba804f032e077c30985fb03c9077e0278197032a309462281c303be31c20f0c195056207fc0f041e58a661e1a0f0c04f032e312c0e18c7883bf138c26d85370bfa36720ebc04f06f6166c3098c90838b013c0ca81fa8327094c0a3417f809e06640ca8dbd048d044e77c811318ce071456b411383be071c54e407186560b22030c31715ed01661868626809f13a426d804f00c201642ae827f03ad016603085a905060164027862b09d2136c2b183d50772003c5848d9d00ce0fb418687d707cd018602c84db000e01840388d4900ce02fc711407180b2136c003839480c301c4027814704f209fc030875d022607843e24113809e01c40a384e3001e044c6ef80bf1b1e2dcc1d1411380b2136c00384a11a9101c602c804f0c56136c003869b0989016602c828300e2013c31584e309b6001c0078019033615c45848d9d09163bbc2dc8301026a17c42fd85fd144a0e8c6c283f307da030405f8fd102be05fc089871c802f005c572405980e201641ee80c30bbd0166038804f03ae09e413f819306460c9c1ae875d03c21d9c3bb8785033e01620f0c7ab0ed6171c3a041d78c56051c2638ebf0ced064e13f836b14220c520a3c1470f7d01c60c9828304fe013c27484db00e2156c0a3849d0f7d064e0c980c3032e06544eb83d703ae01c627484db00e1064e27484db03c203040c9856283c313a426d8197032a15740ebc5b303ed06ee03c868d137d064e27484db1a7a37ac2d4855c81bf024425280af158901ee0488d70809f013c27484db03ae079406180df04fe0d841ad855d00f6377c1b58a111a35037e0f280c301be064c0dd40df809e075c06f81e1037507f6393801719c506ee0f280c1009e06ec14341e18436066c27184db09da27c427184db032e06543b785370b9d037e0f280c30182075c02784e309b6065c00384ed033606541b1860f01be06ec0f082870326346c4f8821914de181420a8611142607f43d78de51a0e363c218839883fb38ac21981fd0401064e0cc8195060e064a100c7950f260fec3c740df86c606ec0f080df050d07861ad81e083cb1ecc0eb41e184360a1a0ebc04f032e065461a8127973e301c0e38bb0809f09f43b5804f032e06545d88b9f0462071c60885ad180d013e09381e1050a0a0c13e825d032e06542d785b50b6e37ac70b83f303ae030c6ef8a150f72284c50781e503ce084412482a3009e08d41e68b8d04021d5a151c74f0fd61d8a124c335066e1d12108c27d0e721cc41e6804e83cf1d5439a80790f1d079627184db032e001c0078019032a059c0bf817b0f5e0cac6e281e70dc610b430281e483cf065c0ca814f03cb1dbc2e741d78b6e330a093c4fb03c206540eb80c3024e159c2d785ad0c3e2e7c0e38c0683a71bc45498c2103a630fa0f0c0c103af065c0ca86570b6e07da0ddc19703320d1c75441478f2e18b43e240df82ce0cb468d407b890a346a033c5711b6d01860b38327062901660cb8195036a0b3c60c404f832e06545cc8bab1616071c11a8c010b5a3022026c197032a138454b87a0806b174c01a403b936a00ec2194045880a11741cf8c36807f1cfc3078bc3150a072c5d84035894603d467e40319a4e3b9a015ce8f1bae1882014c0cf00961912012c04b00de192a011c02317be00ac602802507622fd2012c02915062fd40158c0503be2e740e98baf03ca2f04012858d0b2a303c6058059000628ba012c04517d600ac60281e5178200c40118bdf004a13c430d803515da1bd401f8d291ad6302a022c02b0546301201fc02b180a077c10f8b9c806300ac01f8c04805301145f58029175e00ac602802317be00c45ce81d9009a2f02018c04517d600a45d7805300563014018804f08462f02027c02b180a008c5ef804d8376030c0608c0f15da2c345fa858d009901160148d27175d010e0178437003a035422a4029805630140218b9d006207445e8802917d60154036815517f900a60118bdf00862e740158c05039a2f0426a8c0b008a2bb401486b91aee03040eb40458056301406181cd1781010e01581c7180900ae0218baf00562e7463481c317a100ae5fe8613008a2a0c5fe870d16ba018459480cf00462f7c015804f17a204ec27a8c4280c301145418bfd0e1a))) (q (ReplayFast.packedGroup 6 0x3f2a03ac48300e913e618b87a489d304a427444f58922124c44c44f3859e0a24278c1b505810bbe0da85d084730bbc11c44ef880a128426844ed8742115a274c1230029138e09c8b3e89c300341d1421b8636086a14ac68b062e0cd40f682951ead136e2b28b1a899f0c7c0bb44c989ae37e2261c4691b4102561968094890b2e8c1208bcc87c338841f040d581aa353223fc54513c1037e06d80148053037c014402581be0092000c0df000111d619b833510cd10f602d85be886310745024017802e1c9a217c0e101c624e2216c4671c1904c6523813088471254427441585aa27b21ffc6c312bd0446318811087af18d472f43d5868618d476343cf82322a3a1e4cc591c8230ca129c63504a50efe1938e6c872f18d473d422f8cf619f43268345045d0dc649e8d66832718942f2819285f70b9452642eb84d20cd46b241f38c6e04466ce85710bca0f4c08881f30a6a16e2163c6331a6100ee0d58e4300750a4637389b084f7190c13d42739e3a26c2124c27305c61c220d4c1fb052102de0d480b681bf1f8c3a580df072e125417d84ab058e09241698788858f0e5c255878905d60b1a17dc3bf058e0efc1b883c905f61d2a1e4c39709520b1a1dfc3970c5a0efc1cb862d0f8e1eec254878905d627d43a543c188d60b944e68d590bb6143c30b81471a2615a44e989b4877f3bbc3e343998bda179c00c437780ee150c6ef437586662b721b9c31b023e12b4510430788be1284183436b865a0d860478180812f021404b801485e71cac0be42f181f238a476881fb025201a40ac40f7868618e41b540df8e8603dc06f82c78f762dcc3cc40df8f763bbc3e385eb01be1f0431682c7095608c46e887b50eda124413482f105e6364218ac0dd07c50a962b6838482db028c108816d02d6280405582a483fb02c410840f78e8607f418a836101ee03b43a580b30ddd0d863a58361011201fc17c43618e5605e218ac4ad05f71e24175c37706e60baa17cc1c51b5507f60fe872c85e30ddc1ba8165099109261bb8375096a092437382f305e21a9a0fec1fd023a1e22124c37706ea1de417c82fb099107f61cb831504921d0c0fe874b0c56094a124c31504920e5c3a181fd0c560dcc1bb84a9087e1b7434f87990f6a1d2c4dc84eb0ef63ae43c44315872e0dcc1bb84a9087e194437584b5092609243a181fd0f6a1d2c3d683610ddd07f61b98377095210fc36e866f0d06059418a818705f607f42478743030e0cf419887991c0a03740a082cb088209e43b6436181520d821cbc0df0f810e260198e98870f01547cf8d7c86f7015469d43718d421e62129c341041d0926124825286d70a14696425381be0ddc1b987c10e9612a41298aad0dce1b5421f8363822e36aa129c0df0f8212441b8837706e618ac27585e1168e1b5c36e86d10d3e1064072877b06821e6431687c716061db43c4811d05aa06860da81a08493037c1bb837502ca12b408d82490dba1944341818705f611fc24887c081bf0dac06f863b06860dec12985ff1d75094e3a183870f760d8c2568389092e037c1b8837706e618ec2f0843d0dae1b44129872d08323b74074877a86c71d2c1b1839706e62f8a1cbc0df0c821e8c262849d0f5a0fe406f8f170f8d0e2606f8e5d0f690e1e230837b9b12037a1b7c3bb00310dae32080df81be1e620fec37706e607f21b1c6ef07d63de21b0c0a5009e3802183c3b91a8a10140b6816b060e04a41d08e82860f03fc00a838d085d0a961c6801481bf037c759849d060d037e06f8eab05490bae08f89d106de10fa06fc0df093e3bec1b040df85d6037c3d643078f5a0bae1838e9705d61f1a1b0c72d0f760c543a5430788ce0c1a1aec3930722000c7cf430785d60c1c3e3435b9c5e1062183c3070c7a0dc41e18bf7098a2f846a18e3d181a0f3457743078c5611b42338ebf05490bae18382eb0c563afa175c307058e127c31982eb0e5a11b426142eb8c661e2416a8d310eda09a417586ab19f2274477d87ba862b12b4124836f1f510c1e74e8307026e119c15243079d3a11b439642c78fc61d2a15bc31b05b637544e042ad8db21aca152c7430f6a1cb41b883770547125c0718ceb1e2507f60fe86d7087d094e25682490dba1a0c0b281fd05f6196a124c37706e6046c21f424798c2295a122c2690c5a1d9211ac9c11ca60b12118c0450946059c22e840508a20e846a283bf0782001a0fec37506ee1a9202dc05b1a9d005e0fe801684470c647dc421b946605da0fac1f500e900d6282853d0031001e00380348087001c0214219800e300a108c0071729002600380088403001c29d41ff800e2c520fdc0070ec1020e003808283e7001c0f941e7800e28a20f2c00714a507860038a3483bf001c2e941d7800e28ea0e2c007140d066e003894e8333001c2bd4197800e1f220cac0070ad5064e00382c6816b001c05a40b3800e02ca0bfc0070489051e00382a48223001c3e1410d800e278a07fc00701fd03d60038552809f001c07a404d800e1ef2010c00708e9007600386c88033001c2774015800e0072007c3470371001e027800715f6003c003804f002a0434123863f064a008200ac04f1b01003e0278015000e18ac00c800f1ac100660278197032a005426c800709d2136c00c804d048e05fc7c78093116101360888019009e065c0ca801509b2) (q (ReplayFast.packedGroup 6 0x9bc42a401d865a023c00e41ef84d2206a0e5c63104ed049e04f823a815b1f8c0e583d50fc6124c05681ef0d1a3af419383430c6a064c57c836710fa00ac09341ef8fc602b411881ef092625fc25484b50dd219cc31c883e83df02b424982311e2e07bc25484b50dd219cc1bc877f0e863af4412420d885e20b4072884a83df124c45389ad095626c437486730e86213a00ecdab0dde30e400e81788397124c3464131867213c2056c3bf07aa0ca4249823104a225fc25484b50dd619ac4a6811d1b56004c61c80ad04ea1b8416b81430282018c06e81310396074e106877483970d240b48e95143904c61a48169054204c4275844f03a504c6308860f1ed902b61a481cb03de02b409841cb8dc2124c4bf84a9096a1bac3358363129a0b5c0a180630ba22a547e38c710396314a2e8c0630e3613ac2ff85d08e37018c308860f15323e5a128c2311d4a04443c6849304a20fec4be43bf84620efc38d878b0e423a943c6478b8e362524390888706761e2a390c08f065a36ac4e18c390e411e2e4a48493110e04643c4c73512d51c6e249878b12fd0b1618982c50672207a1ebc919062620ca1dfc3d7077d1be61928e6e877f1be41a1827f077d1be611887891b821be43508379892612a425a86e90ce61c6c1fd83788df3124c3bf86f88f1337043c486a1114d1e3e3bf888c8f1712a425a86e90ce61e2a3c6c493111a1dfc47f478b925a0c4c41f471b902227044394667909e270449d42fd8952199c25a429f862e09ac0cf8f3d05fa0a7a278c2d709e10946443871b12910236136808c8263094409847898926257c08c8d2307f626b23c3c95f1f86229a3c2c9b912f51dfe19e8ce08ee30ff423842db85b61dc23bdc333066e21ea3bbcf591f862512383c31b092a12ac19b84b50ef21c1c105477387fa259a3b8c2d512351dbe18c84148cef009c33b42f78a8a09bc17b476d8a8a26123b5c26f0fd50bde18c87eb05ee08223b3c04503bd1d8e136819f18511d861fb83fb11291d7633788ac8eaf220416a8f811e7d1d5640989bf10c108c677682308e9f205c38f882e8e972ab44d3473981c61ce23a4c4ab149d1d1637386e919f219cc6b389c1123d1d0e4e089bf11811a9633986a48e8309e419f80b10aea3c2406480cb005a027239fc339036a243a118cb7304611cc639889be8e7b151442947398232309a104c9bf00f2082239ac3f7151d1cc633983f71bc51cb64c78f4112611cae1fb8bee8e530b5c0d0472787fa2622390cd8702f11c76475831310451be624987dd1f8623d2378c2cb02850de63e9887506f2204a371c5450fb51a6e2a2886084631b8c34d82310c5a3bbc4d0459b86322362118c6f10b361b8c37c87e31dde17ac1188e0f0e1e3f0c4ab470f913a0ff4447470782761ca2378ceef0d361b8c37886ff8c5a2682378c69b0dc61f8c37886f90d72166c4c483fd113a12ac20a89548df31b8c3fe437386760dca0d4c00503511b8e1e186e2878318c41e04587862e161a152c63105490f5619183d48a930d242a44185859a061237bc33714411bd619b8a8a820b12b408246f1866a0cdc43246258d561892371c59b1dde1b7e1fd86d987ee265a364c335066e21aa35ec2d512ad1ae618d88488d4f125418d87788c370b5430d46a58dd212d234dc9770b360fdc4b7468d911a1a167e1894c8b37166c342868d0c5a3bbc48b468d91fe1a162cd87e30d0a0cd4316868d0d363bbc4d0896509260f3a34dceef115908e619a8265036a08e41a7468d9dde2022342c7e30fee3d64446833d151e04644a6466f84e2272a32fc2d51101166e32f866f09561a142cd84b70dce33e43ee86c311e91a16337865f0d0a1ff42f5868d1ef608c4707468d895612dc3738cf90d86255a342c65f0cde1a1425584930cce12da342c7ed0956124c25b86f30caa3bbc40482690d0919de06780248cdf1f8c436865f0fc61f4c23886678de61954312465f8cbe1962332c7ef1ace251232fcf59095612dc3738cf90fee359c4a640018cce000232cc7e31119193640689c110dd192e3158f068c8b038c579463f84c21f6231cc9bf138222e2312c2651395187e19a82611e59186e18d8f3e8c0b038c492407599fe0c2c03a8ac48c0717542ec8018837f37c40df8452839b2fc45d281cd177106fe6f881be89c7138c5bf45f18a0a0aca123c30f01b61ec20e3c247184a31140e38c8a839f2aa463881cf1889081e2f682068b9f173c2f881d11c3917c65cb81c3175104ce0998a7a8bdf134c70840d382d6034a2f3ce510449177e24987fc8bbb37c476a8e8f036e375c6d745d38b8a320a2e8cc9115aa072c63245b1894a026c6cf85af9d3234f22d6c4810a7239ac228459b892624222c6cdf10c1a17d42908a3708ad161e18f883e8acb125439e402f805e15922bdc947128a0e0c4a1456b8652343a287c5dd0a1d017e202845100be369a2adc495107d156624a84911075154e71d8224810f048c09484e90f62021a1c7c38f0aa60e9c6a0455397ce0ed453b438f97aa2f6c1d78a748133146c04c83eb07ba274c1c780188a8f05ac79742299c763a64114453d80ae34ca29dc4ab1dfd147e28f88a48a73120422a451f9d22292228dc5590aa200621f0ce8507c114663018611055d145e2f785f9055d14561f38452834f069c1124513873e17b422b450f8716) (ReplayFast.packedGroup 6 0x1ff431583d70fb63afc16387cf0b8e1f721ebc7f7077e201c404862b07ae09a475287dc87af1ff440483e907ae0fe43fd43d78fba3a2c3e7831b03061fb43fe84151cae0f5c23087ff1b4a13043fd839309020e0c0df81b518b510563f6833315d6200a1f4c1830fda09d477a8803025e3d421dfc807077e0f1e3f187d2877f20243fe83c70ac21b8c1df43c7830620243fb87ed06661ff474587cf09320c6c75287dd04d20d5435586ad19f219cc4e88177100601dc31983d704b2395c6d287fb06020c2c1e387fe861f179c18785f086c318cc6b48da3093e0d821ebc63308c217ac64443c787f208a47b043bf8c6630321b8c5610dc61fec1fc8bf284a7093400e8013015a0f144ab825307aa24da129c3c504a6227c2558b2f06e10936009862b091609321b0c3490dde0fa44ae424d846202b40098f17133612a400e862b113e110c1df8360803b004c056801d049a0f1637f8976849b004c315848b003a08c40978013015a266c221824c86c33ea4332424d849a2d3416dc6bd12ed09365aa862b07ad0076009862b05b60d0416d8dab022e3dec056824d123620d416e801c85b70d0c009862b015a08c44cd82db05c6339c13c8dfb025e110c4ab863912110b6e11880ad13363dec1e3811d049b212449b823985a2007612689c080270b6c056823106b608e4195836106560d2400e8dab1d2a1bbc0098c390a5629cc0f080731ad2145c4ed4361933612a41e2877b12ae0b5444f8fc3082a3984247859b01ba0d8211cc2391ef60d6c05683630de619541e388490c3625da1e3c0ad12ad08e61ad80ad046221143f1823886b70f5416dc7e3046204bc056899b126e110c1ad83c50ef60b6c1e34443823a046c43d43c78952006c18b8f670ef10f163bb888286b718d45af42ad855a20a40728842855b03840718932847325cc383889a815b1f8c05641a18c5a26b2056c231015a068411c862d135a124c45686d9020908e6056862b091608e2124c2d506f108e61ad80ad034218ac11882390962044412483c510c2197c6ce8d310c9a1784436888107360de408e82ad08850f1611880ad0c5606841ad8239022209242588fa902360efe33e86511b3a1784221839b0c99092645388df1a6224444af82d50d8633ec1bc4239892608e412484a9020a12cc43086f30632195432f8881066609ac1a7437986320cd452c423989260924254810509661b9c37586f303961a3c36a866b0caa21b444082d506f2037408e832d011e060425188a3138e1784310856704710d6e05681a10c5608c4245862b09260924088835b102604141fb884086b7124c1ad83f7161236741848301056a225c7d4811b0cf62d5433985f30bfe290473a874286b712a4249810509663c7443042498926229c19b83be83431f8c0d0423587960f1c1ad41638ce2058c33a41a1834208d4056862b092608c4124897f111a046c1e283fb151e0cf469888fe878b08d40d08985049302b431582310492229c33386830ac21a6c09783c511011a0e1a189a88ccf092445643c5823a2d62124c0ad092608c412483fb078a046c547833d067618ac69888f4878b0d0c3158d2d135209e42b088df122237ec4af85451ccd09261938343015a18ac11889ad023604bc57c83c506d1068611a81a1111a08c411a81a112fe124c08d824907f62a3c2e8c33b1299092611a89850343092411880ad0ba212a424981a10d061d520d0c5d10c56199c1ea81a08d3f159c39f4667823612a41a1862b092612cc54786e9067a19cc33389bf0e8622dc13c8ce68ccf34c44124249846202b42e884a909260f5412486670d0719cc37487610965199e43a831310250926254862b0926046c12481a189520fec333867d068a19ec33989651a620b5c08d871d15f217840d046679ace196c19e8c4c84932a3c259833d067620e43a2824911e917461a188a70cce1744249884f11be01e47d84667914e18ac249827f19ce10bc3668666849b03841264235815a18ac245823487af17fc6ce4235815a18ac6988231015a08d41eb84a901ee18ac1628b091b3a193419885e10736110c36e86830d3e196c43b872910c50f5e07b83d68c9b2c241808d9d0ae20fcc67a8d85028e14d43d485be846b02b43158231025e08d473983d7058a2d5458485711b3a0c2418081110bfe17cc2fd8f99160a3b3c2dc43d78926221c4a4811906761e2211ac231015a3c5c11a42c5823a046c43b42358c5625fc69884a90c56124c32684b307ee2c246ce83310bc20b14406886f046a21da162c11b0cb619ec33e8673068a0f5c16289208d1b097c790464d8dce1ba467c86730c9a196c19e881f1382239a31cc2d714d90f162ff8b5486f3235c1bc814082c71b4c0b183c48ba319c467c842f94e2257a1ffc19f14a108d608e8234877f257c08c8735132502b611880ad077e10bc2e887e30d661aa4249836307fd17463f18231015a0efc21784930ba20d8c3738cf91f521d5a2e8c9ad11be1c7c453442f93ea18c42498b0913aa0cc421786b30d520d8c3c3442f892610bc670886109e3187c436442f91be187c48843bf8fc602b4249823102220efc25484b50dce1bcc67c86551f521d721dfc111077e0ffe4d689b10956229a1dfc8a70dce33e41ff4379823a22021b1c4a909690a8618c827787f609bc5e5425199f20ffc453423b90d6))))) (q (q (q (ReplayFast.packedGroup 6 0x146a029c3b9094235446908d3c803f0a240da89d1023e2762007c93f05b21f8c02989af062e049c007825d11560cdc1a886ab0d5a1ac467c86730ca605c400f89a51e820ffa00fc3b9012612844348d3d132a150c1c08531003e05b42d1848d1356159c2a78e1682e3003c0b884a50ef905c612e800f00a6049c455885102e20b0c48a4171862e0cdc1a886ad0ce63d044d284a111c605940b8807707720dce6ef8d3d0d6a0e04690855d07da05b46db84dd07e5049e49f862b04ba0dcc2008dab1ad213ac08b85670bc2238c4b182750d6e24542a5869d0d26049c377440186e6003c12e88e3115609d448a8963066e01844d5847907ff0d64428437380a618ac0fc82dd9a620a1a029c93f130618c41ff828311c6067c16c82dd00a50dbe1ee8d5107160dba029c00f05060dcc0298c3287ff0b641418d9905ba09f412e854313e60d44356868b11c60ffc48a42dd8506238c0cf82dd001e0a0c2a183731726160c1e1862f0e321b0420042dd9e0609f4141825d1306238c48a8d99033e07b4102868b0d5a0de20e6c005000604d206bc1b5174d01ce03980d6822b0304377400f8fc6003a046c2850399003e0078635001e0a142d3400f822a023416e800f04ea15847aa8421179d003e00784850a3a045404680c3048204dc1748cb6890b045404682dd026e003c24282750ac23d541748bce890b023409b80c3050e084c1748d96885318c429381471b39014e2b88428801f0454046800f05ba014c24282751eaa2f3a242c053022a023416e84e70a5e152c24244e780a6045404682dd001e2f3c5718bcd179216541e6899c88ef2b44565405380a6045623b85b7001e14d408a8d9c88ef003c2b886310b7110a631885b9006b17f4310400f806a003c141805388420232007c0350ac21d642d4827d0b6a003c0298421826e0ba2007c00f1be9014e0ca85610b6a16a43ac8385084215842d9805287e702ac1d140539d8607da01ac035050617bc40c8035050617bc02942dd85ba0b7c494405384ea08541f98d3700a6365a1f9c2150b9d00d62b087590b5209f42da8035070a1fcc0dc812f0fa2152c5b340358ac216d42d48759006a0fcc1c2846b02c2108603480c116250fce2b0827d0eb206e41f985051dee158a1f9c5611d8616d42d985a90c2a187454380c108920fca01ac5610b6a16a402c85b304fa1d6423b846b0c3a17142148421006a123223bcec30eb2139c31184770a0a17cc2e944778c3a06e423b44e79d861d6400784770c3a14142e9447782a22a1a22cc5dd17410f461e8827104ca244a1e8c8fb04ce26020f3c53f002d042e001810a831b13a422c40db80ba057a059c1c50902063c0c68309015202cc0f380da805300a432e438d80d607121bbc27d0aea139a1b9c1b311d10a566398e4d1845080e1c683da81cf3cf41bb8202804b033c073802482e319cc7d8817108ee0a52161c0b10b0236da14fc3f907a1031610d806b01890236046899e843713ec6d5830b024204940e2804d1d3503166d580af0242049402680c483d7126410d408d811a260a0bdc0bf1bd502360ca808d135e3a9430d8271066e07ac315891502f6258c2a580ed10a20c6c11e86ab19f200ac4e88ba313560b9423c893e81db0cb40108095011e05e4076822383e2005405580c683d70cdc138891502f6258c2a581eb0d561a64111885106e626ac23c8e33127e096e1728ba2844726ec372893f05120b0c16085e1022e047c4d584650a7107ae6bd8733063624fc3728850811b26bc2f88d310be202ec45588e3032a02342f8417b85a6258a046cf550c560cdc04680b10b0205ea0ddc069002905ee49f81bb1bd63422046c26f06320a4c78182230d5a1a2c34a808d053e067c03b807901ba0814428817b03d6120c1a380b104b517c648a82690be215847aa83d3050e152c0dc8c488be324540ca8f550c5617c449f860b12c5186e3f188aa8c170b947aa856105a62f3a0ddc183037517c618b826913e6238c4b181ed059a17c4356868b033e3cf22f8c22306a209a445945e9805620022f3c0ef01fa005211bccf9046d11e618d82cd069e1aac3568cf90ce63d044d284791e9106ee4c18f5510a206ec2f38d30837717a447081bb122517a647185c71229179e3158a0b11c61dac4d741f183e23a6a2e5c45f1bdd11e608b818708f206122e0c64119e515ce31e8e9708c2131428bcdab015e29941f8cdeb1a76379213dc27b0c7e1fd213dc26904c61f5212bc573054e17a412b41f3825e2dd20e6c6350b4d045608a8146832b073440381f3032a09ea140c05b07e106561408643098e145c5e987170c2617fc30583090b7e13142e5819484f707cc40381cd0b8209ec3a045c18c860a142638e710e2e184c2df85c11d1e3b0c6ba459b85a60b643ef45178a6a15542e0423d866a099468f41f3900e07340f98807039a3ba411e44b388c23a5a11ec807039a12cc3fb87db0fba1ff419a82610c6e3adc6b486ef0f9e159c04f823d137d12ce40381cd0fee1f6c3ee87fd0fa60cdc1308eb70fda1f3c258c2d311a9128e03c8f1b137d122e19a82cd05121e0c1bc441584c201821f4c26f00c10f5e05780c8877f1f2c3f880e90fc10dc66538afd079632d20e6c807077e190440487fd06e220243fe827f1cbe0db426386130ff62b641fc81cc877f0f1c1df88071012) (q (ReplayFast.packedGroup 6 0x244057c0dd1f0625ec0578d3c87ff0cf432d8cf90dce1aac3bf8cd71f06187c46e43cf87420e744dc8108874322b4316888c873b0f7c1b186f30caa39a4446401987aa0062186c5130a6d025e05580a7012d0bd61fe8840848b3a6c27441fb96e600620ddc27f012603340f8816d80d606ea004c00902bd03ce1dc84a102da08440518547070202ac0418d7280330f043f1801903f603cc4bf8245114e0bd40888c1d11be213c4df86730d5a08f44af42f585ea1b9446f82f51da23424249831904c23644315864d0ae237ac0bd843c85eb02b4401424583f603cc4cd422d84c212c20fdc01901e6075e31883b900ce15c46ce83d301560fb42f28d4f01ea16e20aec4a500f602442d740f39dde0062042c6310b51011624a881280330f043f18019010a26b431585d501e6175431585eb04b20e141868331014622b44c28965008a214c0ae89a70956202416a8738808b01140c0c4ab10120b5408c86c3184e33e406e86ab13fe0de447240858c5a25fc31585d5010a03ce11882e501e60e12042c5d50c5a18ac12c8385111a2534186833101463e0c04287f702bb0b94079c1d7073902161e783fd12dd01162328084803300644d6801907821f8c02288a702ba25fc079884e82bb25fc08386e51da201dc23f41078026200a079c24507f60ff44c3404580320f043f188a7067a25fc134851d0656041c51f83e301e616c404884a502ce0ee403d83db09921044116401987821f8c00c8985008a22b40c082651ef612ac655815c812f01ac00a40458fc60f0400c8985115a01c40228f77012e024c0fd815d04ba032404f8d1683f712ac35986a90e95025e19a80971c520b9423284ef1eee0bd204bc04503f6025c0f741fb89560cd41ff415d866a0d5418d8852812f1c1c13d401987821f8c00c815d012e06047bd823108ca0b942f58d130a1607ec18d8d0d0d72213441c83fd0706348c64f82bb199907ee7bd826917960fec3934097830209a419a88130636025c1aa418185e208c20aec5d502ba0604714846505e2021c2558269066a30741aa86ab19f2062425c809f022e36dc6c783a1010617ac0ff85390d6906060ae804500e23ddc134833509560a5437a87cf023220e20aec15d010e026404bc6b30d521dc444b40859c520cac2528a3f01f20604042809709d213b20aec04500e2228c13483350fa6191440941098922228a04cc61f10c100661e087e3111a02647ac823108ca0b94714833d095617ac28284b70dce1bb467c8653030e045c28984570742006402681f10bce0054035815c803317ac23282e50ac200642b385770c06186429782670b4900662f5846505ca1754314830906020c2c2a08603003213fc30c40998fc622342f580451f06042417284650a1d021e2ea846505ca38a40228329013215f42bb81ff0c06146c0d28a43010e07ea04cc09303e20ee46db8efd07da00541cf809885eb17ac1dc85d504161bf408b809f0a2614e422a8db71db2149c301848903fe020c30c82f51e71143e4b7894d07fa348c67282bb195d04262da80458bd617542ed840508ba0114051810900be143c51c80188b6b3e0c34287f68b67024c112451d89560a54427450587f61dca23fc8df08fe266a1efc3df04d2098442f43df9116098c42c43c1820a23b21a4c1f70c1e195a082c3d5020907ee17285eb0c323c0429c83df07b23ccc7c24105820a1f8c0fd886d11fe0cdc28e862b0a0a0f042d483491219147608286e5104a12543f1886d0b66245c31885a90a3916ce08286e5104a0c6c24a87e310da0cdc255876911ea09c41698af31e2228b433b86f683f7041458781050fc621b447f890d066e07ec31585050b520d261a489108b530b94152839d070a15a62b4860283f71f8c0fd886d11fe209445b85a3866e12ac1358294873b11941ce41fb820a1f8c43688ff121a0cdc178891103f618ac2828349869223d20fdc1fb11fd0bc623282f083f7168c3f1886d020a07ec28ec911066e082c08f88f48693047c18acd0b0d0d07ee19b84ab1c5203e43308ed10dca168c03f808903f622dc27480690632055c1658778820b23b41ea81048287125437384b4820b1f8c2d487dd0a0a23fc43688f5049a046416a8a710cf619f4339866b062a209424a831b02ea037428e8349122204bc481810516aa2d340a183b70c262d5a18ac86d11fe23d416a8119095609341958315185d141628288fe8b531f743f185a9002621b41ac88ff066e12ac45b876f11e916a643688ff0e0e20922d1c4911219160618c826f092236422b1c81504de208a271c4e3027e04f458c44fb94d62af409d8a6083af17640ff41a99c4a32da092c4910f0902be2018dd880e70cbc0394075815e13ec6d58301024204940fd81a900ea075a1c6c4fb061636ac3238e9b0719153e49b80ad0fc9150e04985571a8e1d6a28ec7dd01c62432282c62d122d13ae2928fa489cf18b440441ef84c207ba26ec26104d2239205bc17f05ca02da242c2e5055511e62eb80af1b56049423c40b39a123b44044807f016511e66c784219a7636da203c2530ff9100624a883087ff30747bb8d6286fb0c643ed43498bb63cd214ac495167505a619b837c80e705a41a48d6909d61bbc0398daa82e30c9c43e40df80d6053c06f408d852a308c2978e1b1c962a52007c08d001e260a093c869080e) (ReplayFast.packedGroup 6 0xe7602288730836215c17b8870802300442ac87e3111a12ac25a86e90ce612bc23f839c895f20fc008c01108de004403387e304a6124435d8471096212bc264c46510b912c645083fd112112be7a086730d5a187c23282c310cd124637486f30ce619547a0873b10b5094e3f1881280231224255833700221224022882b102e3074248825289131f8c243c04510e911fe7a0897a88df3ddc21e4011892a004414a443d866e10d6255831705b21de2008c4b504ba1ba433980111f21106e022882f1056205c2c0880a87930b6452243c7901a3d04442439d808a24b2177c83905de20921c5c2cf036a0f221becfbb137e24d21a9c2d906a507be0f7856282d722b41fd889e813b07340058679013904d600987d2811305ac2048dc8808b022409a87e3024a3d9c70c804481130a4c0448019020a1f8c09a837d07aa12a425a86f30caa187c446437d826a0dbe3f18860826b04941b78ae902690dbe0928135161e3dda09ac37d026a0a4c044810506de00621becf1f02490dbe19e84a9041612d408f86f30caa187c4a64135852602240828019067a04d2178c2f1065725fc08f894c85e312ac3738cf9097217440c34089824a2c3c04442498de6195445682491f750a2e66b88a284930ccc44041358416047c4634089824a02ec12482e501f20cac76882f100fe0224286828b0a5601a409a8156862b27444a642fd87f63342124c0bb04922184124812519ee20747858f770956049425a86e70dd233e43398175118e03744e8819911bd092605d82491026275412480bb024a22b467b888d05ee0b0c44f42499eee09240928cf7107e0a4618c825284933ddc190824904a709ac6c84249895612d43748673137e049467b82c312ed066617285d508ca17ac50f857f0af206643018f390c3106a608f86f6826b04d4124805d035109266cb8e6300ba04d40de80051c59049609282931d4a014a092c125052627540294125824a0bf41488253079e092425485df10121f4c3ed87f70ffa0c64137833707f63592148c2931d7a014a02cc05905210bf603882fc80b333e402c42fd8526014c4f282fd10120bf41ea831510a61c1c4c24315824a22b217ec2fd07aa04943e987f70f9e1f6c137876507fa1fea17ec36f062a0f541be883f109e0bf440e437d87aa1254383868486df0f5418a8125114e204c44686bb06c71bcc32a866e862b0a4c776805285fb3ea413dccfb0e3d092612982311005082642789d11071080e74986e883f318444fe41818c0e0ac20bbc4e309f50506190849502e904ae647812b0b12163c676412b99e2165c6774125852602ec02941098642082207ac4950f9d026e25083b90156029c0418203002902660958a6680a70f5400c83c10fc6014c04c809b066a03d431587d30fda274408f8cf90d5604244dc87cf063608f2084c3150ffd03d602987e30032026407a8631087204bc59687ec81eb02641e3409b8fee02660298583003210e41e087e3049a0f0c04c809b0212104c2ed80f503f2155c092811b025e2d6c2658b58824b10e4132812f110204741418b4a81eb1f8c1e0801900a6026404d8109137218ac092801907820cd432d8cf90d5619ec339811b049a30742ed841308721f8c097814116aa2d6c24a84bb1f22133406e80770e0a10d4385838b083a05dc2a681470046289c2e180f50a2208f42f1412590c2220408e82d506f21abc44b866b1f25042619a81090cb619ec67c86730d56049408881411e26256c12488dc828320741248838824b0cd4084824d0c561c0c06e8e6105aa256c248865b0cfa19ac33d86d10249042612688a31102047416a81090e46204a084c70306b2037443081410cda0de204dc24d111a026c402810882ef35441dd84870bb6051c3108a270ada0dba084c24d13720cf408d855b0cb619f4335867b0ce6233c41f832102ea05dc06e80770bb610d44b789b500ca1bc4158409b911a0cf404c809b12f6196c33e866b0cf61b445b2883f0bc23e0c31580e30211026e446809b049904965b285e1021310e425788d708360b2c2e6846f0c2d026e195843c8133026c19a80990cb633e43124099813602644dc804505f9026604d824d02120d8c37486f30ce6195404c835911463c4c40940998132026e446877f024a156a029c01907821f8c029809b079e1fdc0c08809066a12a413482950f9d06063fb89b90fa620243ff84910dea02be08f87ec8137094c13d83a1067a196c67c86ab013618b40578853063608f44b240af8c5a0e8419e818081370e8432d867b0236094c04d855b07fe2a3a04dc6d11372026c25280af13fd09ee1be827b073a1dfc3838fa919f2214c373845788e20ff47ca439d895222b419a8269052a204a1bec27b0ab61e3a13dc35904a5014e00c83c10fc60df4029827b079e1fdc19a8c1d06aa1aac67c87d300b327443f6405386fa10e41ce83a1067a046c32d867b19f219cc35580530c5a23941bc82d512c9014e3158253107e156c785817502ee3a3406e807712f6176c21a8053025e01642188b5487ff25bc1fe8984873b0e7424a80450ab6207426e833d1efe3ea21cec77f07390df61ff837d079f139c3fb437d84f60f3c19e87f706fa26e43ff437d895212441be8d6287ff0f3c19e832b04a626e41ff84570c5a06060c0896488af094c21ec33d0cb619ec36884a507c6))) (q (ReplayFast.packedGroup 6 0x21d431a8e7b04f2220405c838b10d9000606788cf0002119407580cf0e5625ba000c0a10002033c0228175125a25ec07d8db91b26019a0bac0cf0fc622344bf8cd70dce33e418a415d895212ac44340a181d6033c050856102ba1db42328bfa82bb033c075876d01421584000804512fe057407d8db91b262e640ba819f125505760678985095202842b080cf01d61db46068493008a26c4374897b0da2100c0ae896e82eb0fec7da892c82bb24b41c18419082e0a7414d815d0c22183c2988cec82bb30c40d98ca281d7033c0508976819f05d40ae80eb019e234c24980451b3212ac1fb84b70de619541e44175808a033c460415d819e028446c40eb8fc62184067c0cf03ae033c3f1804510ea1cec35986a9112e0fdc23840cf819e028400080eb01421f8c0ae889e81d703ec4528db90072147a067c00102ea028402280cf0416124c108817d01d60c041828631127607f40f74211819e082c0008175008a0844249831904ee05f41808d5d0477245c4b28415128108461a3820b09260c640678277095600040ba804502fa0c140fe896503522502105c0a11336033c0008175014201140be83011aba24dc4d083e912ad033e3f188a70fc600040ba84a9014205f41808d5d1ece092406741fd8c6209f412b41ef94320594488848b12bd075e249829082eb05d4050815c82eb02843f1889f114e02843f184f5008a3dbc25484b70de60f1c43a40eb863203aa0aece0f052103ae4cd82771359039e14588a6819f05ac25b40b9833e21d2050c0250001019e0cf8631173d00967ae86c502b90006000809f004a019c05c80a1019e12ac3188b090662062433d88cf0ce626fc4bb40b980ce0094000809f0fc60284058823b095602e419e81890cf619cc0ba80010fc6009403380a1016208ec255809f01720cf424a85050a7502e647b88af04e623f2050c7e30002009403380a10171033e3f18025111902e6022888d013e02c4255892d12f63d0433888ff19f202e2037c3c11e8223e2033c83f004b019c00080250956027c19b818919f21aac6bc831b01620b6419b8cf90d560d5413283c0804b0dbc3f18067004a0004058886d1a06227a012c01100ce00043f1804501620094037885710aa0cd457980e910b602862508089013501be24480b10fc613c435686b30ce61aa47a088a301e61aec45340678002094c255809f066e062467c86ab0162207430f882480233bbc0eb40018022009c000402985123ca44e840278ae237ac70b846b0c6210a429a8f0f0b710006000898501ce0f0c0678067000201bc07584ab092a12d43748673008a1d4c45c88af099e3ebc19e80270dfa082c050802881d7019c255806f092a12d43748673002212847d880771bbe1ad4293855c819f01bc24a80670956000425a86e90ce6033c0758175919a26fc4ba40eb819e039e0378001119e0bf44bb40cf80220004033806f092a12ac25a81fd05e101be000883e80cf1f8c000888c809727444a84001809600447bd8067066e12ac25a86e90de619cc32a800102ea35e416c804506fa22fa000c067095612d437986550dd219cc19b820b1a2e104c09b8fbb0001019e3f18045053e094c033885f113a26fc33986ad09f221fa033c7e310c2094c02287e3053e0bdc39d86b30d521c3c238404b8022011425082c3019e0cdc0258067092a07bc411881b105e07b418c8f2d0d5a1a2c0cf80e680cf004403380ce8097104c02580eb00de115a075c4130096125423f40cf8fc60b0c01280110fc6121c18b80eb0de6033c32a872f10a903ae3f182530d76084445340cf8fc61bcc32a84f080df0cdc37986550e65019e2558413096a012c21e804507be22fa025c4ab096a1bcc32a86e90ce60cdc1058d17026e1c7c000c43d009601143a7875109763e4401380cf01d601bc0004011802225ec008865909561564033423b901a216444588830b8e218a033c4b50dd219cc022883f1e8224b2008c23b0022019c1e684c9083618c47778d9d11b62bd4461441b892a12ac3528f40879b168c033c0671dd60f34022843d102d06a616681a8879b12ac23f80671dd60f3425a439d895612d2150c271179505d621e8045105e20a415088168023004411d817507390f7e19b80450de619541ef8f2c82eb0c6c24a833709561a9c10584b50596045c37486731bd205d21efc26b04e222fa1cec39d04750f3637983c78caa1cea1cec7e308de106a11dc7e30476094c24384910d76228c7a0867313aa1ab4436861f1dde217214fc87310ae21c417b880a84770e7403387e3090e0b0c1298025092211c425880e915e6050619a886c804b0f7c11d40118fc601140088eeb004a0a7c1e384ab096a1ba43398140878f21bc1e386730dd2119435d8886853f009441f4141828223247a088b8828326fc0a0897101d2248a14bc5450da21b1c14b420584be07b4346820500ee0f340638e1b17250a5e14f838308f611f414b8416804b004401284af066e3bac21a44af9dd612ac022847f095e132602288c0895f12d43748673137e24da23fc0451061009601287e3090e094c24886bb11461f8c7a086730d5a2754436861f099100960088eeb08fe12ac19b8d17041610f477584b50de6195437486730fc6011420d837d052a12ec7c888bd0ea222fc134802488ff00441cec7e3073a094c248816b08e1) (q (ReplayFast.packedGroup 6 0x9c07b80b302860cdc00e8f7b015d050e008801d0fed03de00880f6826b047411c40ff8a520fca013c011026a11ac21c862b0ae20f4c01380ab014e03fc1d18cf507da077c7ce4135822203dc0598135066e18ac7bd8d9d0bc2050c0b889570f6e26620b8c4a902e2047c463873112a105c6547868707ee263a0a1c84d0f6e20e209ac0f7016618ac7bd8b091b3a0cc42f08135128a1edc4b8413588720cac547868707ee25a207bc62b1a6204443f180b301ee0f0444683351026227c430822d110103de4468813113e2184440886d04c20dd2059c0f7026a0244059814701f502ce05980f7026a34941e789e500a612a421c81430742046c0b8862d12f624b43a4894c82e3269c4a080e5130a31544a041439b56380461c8d86826b03dc059810513ca014c3158343041e26a40b885610a9e101c21c80ad10121f4c3ed86e3033e04bc3f6811f16c504161e280ad079d02ce012874701ee27941e28493026a26e405986e5020a0b9428583a1067a05fc316814282ff15841e2897b119e03144b7876d0706331209ac0f7078a279409a819105e611ac2b083a1050e00ec0b5862d047623920b5c92d119e1db40cf87631852097c47e413581ee0f1424989e50fc60e8409a862d0d92050e4cb83f7151e047c4b2413581ee1f8c1d083c50926279421c892d12f6100c4b78383026a233c047832d02f2037420c86cf0d3223fc195894d067a13ca09ac3c512f6059424984390c5623fc4c2832b129a07b419e8263052e1a4436b89c70bc21a7c31040f7802203da083c7ed0fba1f9420a87da81ef041c3f181d70fa606cc07b8337015f1ff43fd83f7015e2a3a07bc10701ee075c3fb410793ca10e43158571161204441058d9d07a60c046f8864f074602ac2148deb0a6a342443e81f681db0ddc05885751f4d02e637986550e4a0cd441240a38022016603380130462200c00980670ffa028c05c8067002612ac02c880881473c5c03380130fee019c09280130fca02e4255831700ce028c0d480130fd9035e03387f681731f8c0338134814708c408340a181260332043c4a104fe0c941738365061208241858093044206ec1dc800507c101be0ad815f00d203fa033c0671d120002033c0011d4a000403780a30142019c07681010956125447f897b07fe0cf42b2892d151e021c19540a38002051c037c0a100ce12ac0768001017201bc21c8019022203144bd8565125901be050800100de0444062406f81da019c25580a10172050c67c8495096e1ba4339806f067a028a062c50512ea0fdc4b640b98142019c076849501721414062894d06fe3d22062c0ed00ce028405c85050956125425b86e719f23dca05cc0a1038a2612051c32b030d028610080b900ce03b4050831b092a028c1348d908147028c3b8890281430004050810100ce03b418d8495122e09946c840b98002051c050c067038a028436f87271341028607684ab092a1d9425b81c5017203b42558495096e1b9c67c84b9022e0cdc6898f49034e028205cc26501471ba433984bb078203a44864067818a2234062800100ce09d4141825d01da02e406b84390145035e076831b10da0cd41aa86b30d52039a05cc00101da051c06b816b0171035e1178f49022e21d443680d71101051e04984a110d2022435a85510136051c6db857d03fe049c1888d828173050424a80b91f4103160bf800080cf00047528001018a22340fd8001018a03b40338543043603b443688ad066a09a414a421b8952028e00c886d115a228c43a833504d222ea033c0ed000207ec0498227018a028c08080b910da225c45683fd00cd07ee00080c503f62232104c329173507ee0768001018a07ec0e2886d02d622b4451833500ce09a42548af3003203a443a41fb81da000406281c510da05ac03384a90032229c43a8f491102045c06b41c582220002033c31b092a019c45641a786361bcc32a835282ff086c045838c824300846a541018aae21a42a140ed8002044407640a9850605fc3778dab015202942aa8121038a01340d340ed80023a2408080ed0001040641f885302020c5c129833703f63ddc7bd8249104a09a41aa86ab01e60822124c0010202094c0fd82491ef507ee17a83170541040642982530202124c1fd8831040207ec12b42019d4a0002080c83104a609340fd8001065209cc2478f771ef613440448101173621a42e4809b05f6109c1008db684e70bd412bc4ab096e1b9c104ccf90411093600088490493024c13a8de6845f13bc68940b781fa02da108c337069d082e318864c84070c8425141fd879e201a044c4a1011107ee21c81fa83e302ac76c41ef826e0d6a0ebc137049906ce2ef819480a70a4c029401985260062082c2930209004e09b8012815b0f0c0564081810207c200ec137003905d619c822e80cf18b417540439b8a010a000c00102ea019a0bec1b31c9e390c65c417588d618d45ff40fb877212841b9406780ce237407d8747000103ee03380fb0992106c40e40fb80ce0dba004c00902c103ae2558fbf1e81019e0008b7300cd033e25582030969019e0008c5d00021d1c03340b98952229a033c0670172000417383430c6a39ec13c8dfb09563ddc17784b50dce1ba467c86731e82268c4e8895a8173019c0228f770143247c49d89411262047c1fe8d2280cf000417387e3008a) (ReplayFast.packedGroup 6 0x3e1a022c0011196067c494403b8002265200fc0011e99006e000893e803300040cf88c4802700044c140078b4e000600c80a30002006400f4001800e00643f1806700a621d400c806700a6001c4a080190026001c1e0806700a6006c38384ab00b20cd400082690076366c1aa86ab19f2062404f8831094a02442938f5f00f500ee00c8707000e0224418401b8032019c3f24013800e000400c806700a624b2003c0190076004c16180070076006424a801b1c6a1f8c014401b8fc6001c01d800101c20c7c24a8019019e2232003c7e3003200ec00982c3000e00ec022801b0032004c02780f3109d013e7bb8019102602e41ce401b8032006c4094045800e000441f403b8fc6006405180070032019c02c80f5058600ec18b87cf0fba00a4404826906aa2bcc35680e90ce61ffc2678077010500ee000801901ad001e00c80590022006402c809101061f8c022804f00320164252809100ce001c0b38293058600ec01489ff0e4a025435585eb04a1013e0038045003210e400d88ad06c6039a022c01900b20244041804f003201640338293008a200c2f58094809f006402c8067000e0a4c3f180450586041c3e9404580320164252809100ce059c149803b06d5001e00c8059008a026c2f58167080a3cc422e845107760ef402f8007009e14947ba83e28137006402c8011008a17ac00c805900ce0a4c0448095894a02440b3807b007634f41f18d211ee9022600c835900b101163f1801900b202440228083828e004407d4045800200647c1815d096a1b9c67c8f73111900ee69e80d51b9100a619b8140803f0b0c02c40019d7a000409b8053003e1f8c1e0801903de34942008b73003221d43bf893a803f007c00c800103de34940148b73109d00a6189867119f22dcc35080ac803f006400086db03de349441286a109520064409833d0efe046c32d84731eee19f40448651013610fc1cd8d8e80031a8400080530fba1f4c3f28b731006007c3f640019d121a8431a8b7300760064000804500521f9201dc01900021f72014c01900021f4c00c8001025e0cf43ed88030fda07b418e811f13ee0594014401d839a06aa00cc08300322dcc00e8125127600ec04a88de8077007400c8b730076349442780831006049449d83130ce233e431589c9015b10bc4534095803a00645b9803b1a4a213c041880308461a5c4af408380320d0c5b9801d0c5639ec17382e104f224446fd895f147a24ea01dc01916e6007401d899b015a200a01dc01906862dcc00e862b18ba1d1c73d82e104ba09fc13c884f1222266c46f81ed02121e7c0f6819f0405006601d801d0c5602cc77a808300322504316892c810700ec00e80b30c960e84255862b04b20c040b885eb010618b404a80c5079e359c3a4867b01d6269a062c0950c5600ec00e80b31dea020c3168917062e09641808171060e0b244d381431e8219cc356823c812b18ac01d801d01663bd4041862d122e192c0b882cd07420c5c14484ab02ca0f144cb83f7012a050c2b289a71e92045c25c8a0902ea061204ac03b010618b400e80b3020a18ac32583a11dea245c232816502e202540bf8a0d0915020e01d801d0166192c1d084ab0c56096418081710bd6031404183cf1ace1d2433d897b01d719cc7a4845d00be0c4c69983e30285020e062803b0c560074059825906620c0432583a1070a17ac232830712f60b240a180eb022e14e422a840b081a07fc0f880830d69031601d862b003a02cc77a88ff0c9605c41448293074212ac0b2825906620e142f5810508ca03dc0a18587018a15944bd84051e92172c0df811707d6061c5048ba5160e1a0411982fe81ef00ec00e80b3020a18ac12c83011dea03dc04ac46504b20c2c2f589bb011e0254122853881ef0f142b0828710fa05aa059c1a112fd00ee3158d311dde00ec00e8803015a04d201dc03b003a0064777893a80773bbc01d80b31e460074488884f08ea03dc09ac011133503de00e80f70222237a07bc26111aa0b344af40b39e46007401d80251dde00644cd8475114e2444088895f11be07b41308317059a0de435586ad046e1a2c04f819f040900ee00e8eef12fd00764f2801d00a600ec48f803b087200743f1812f00a606443f2811d07820d0c3158dfb097900ee00e80b3007623d441287dd092a04d201dc03b03220d0c00e80b30c5637ec0be87ed107203dc440417d887204bc0da801f169204743e9401d8c5606441a182e11cf609fc00e83c10fc621d448f88c113a219fc6af86930d3d00760c8862b1cf609fc1a182e71bf60b8400e80b30076064c41288f510da22dc4b082cf033e05f448641938c560d0c1738e7b04fe0b8405981a70352231c2e3895703262be41b388f10b9d06a61738a3c834f204c00f883882fb05f45c8403b8d42064200ec1910c5639ec13f82e7003a1a841a182e1016606a40d988f30782069c45a82cf08d600ec38041b38c560d0c170801d115a250400f89648353208c4178965003e20420d3c86b11e60f044b0890a832300743f183a102e2274467c86ab023e0cec0598143092a2a3c0d3862d063606420d3c01d07fd007e167801e832308f448b417f919e18b4472417192ca18b44a64143907e18b442940f7892a3b2a00fc33d003d007678b801c81cb097c0da8c16815f0efc302802781c2039441d401d8022)))) (q (q (ReplayFast.packedGroup 6 0x5440ac81251d4e02e20acce9d0076019453d4157856634d40978a6519f9054e1a48cb682a3002474e846d001103fe07f80ad067a033a0a0c0d501b20b4c01b413f89061312095c483098104a629c8e78824f09c413680b282030404059826901ed048e009826901210486191835e8203098c13780ac81fb18047cc40f18a0e154a077c6410681036e6f680db0379032613c809081630b8c00340ab89a628c2050c49d1d69026604c8b1716fa04fc534409981322cf409c8aba813304f409d8a5e811f1d7c531813f1621022e04c8b78810f206c39e8846809b27744d9813913dd00de075831b0666292c02c402180c20ba2004c04d006e021c09080730652021c01080410102032c06680ab011600242f3852b055e14642f9815d0c41021e13a800f009a058a010cea5004101be29980d880430084026803702c601ca01bc041010201bc035816d1c5210340078037073e17b40c6406f8082381c2eb8041010204a4274812300d601bc00780fd1e2901be04084e900d6022c066404d864a09fc02080ee80870b940394041802a010417282e7024201ca00ac0150252052c091804d0082033200ac01500830b9400740158086010404080cd0196022c04780ab002a0864037846502b101be20680f102a6129c28a4043810205b40aa840d0bd6115201bc08100d613a46df808102da01ac2748041004201bc2538037081a01a410c804302a2114c0cd848d07ca16f42fa85ba806f1194040806b09d205b420684531a4e0104040806b09d201bc0b6840d08a6056c01084a700d20864246808707ca095401b406f88be01ba01bc141010205b405880a1006e1362058c207138900de040816d081a01ac27480690432008402080371e8608740588edb01e205442538453091a0f94095808881630c241b2810900022eca050c08102da103403584e900d208640108041019202847a180871db6091c7a74087881a021a050c08102da103403584e900d208640108041024e3b6c043c0f100860544253844d08a5010604080a100d201ac0b6808709ae1394147804109d23b6c1cc804280830204050816d010e103c02080b100d20a3c06f802500e60c94077c34306c9021e02080ef014201ac0588093004a134c0808d3d1a920c1c0438072824f0c0c54f40df8296037a080c0810772028403584810202024c02080b109a606c40128073064a08841738c5e82030e7c0c6852307d9028602080a081df024c11381270a36024c0b383dc8163010404980cd0102024c02083b900d605b40b580b101de3a641ed86cb09021e747b5814d17f200ec6e98c87197903be040809300820324055806b0a560822058c08102da024c02082270162102450240b18102024c02080c902da38a46ff80b11be204041dc838707b612047b5814d011203ec6318531007501060498081001e010407e80ef02da088a020c00f05ca01046c7800f08f20ca405580c102ae05c410a8d051e2905c600781d30652024c43483dd0ad608a20b1c01315b2036407d82d304b50106020821502c501060b8800f0652024c0408175018e05cc05580410bce14ac242417580d201ac060816d03ca14ac70b8f6b04560aaa0b9c4790126003c1948081018e02ac2f3814705ca3c540e98005045105c6007809301020fac063806902da38a469d416382c6024c040886907ba363c06380c902da0e1c714800e82c7058c0b5c0931f59059e71d85b282c702ac040800f0bce21a40498a9b05ca15ba0aec32905f607fc14682e50df5050e1c089cd00760e0c06b414180d234da09aca4101e904b62f580d913a20352000c00107a1003e000800e824b00040ca411780021f42084c0011e05041e0008f54820b00043f940ff8002282a07dc0010a9503de00088b281eb00044cf40eb80022142074c0011239039e000894a81b300044b140d78002269206ac0011355033e00088888173000440340b38002232a056c00111f5019e0338cfc80f300044c18079015a11844bf40ad8cb202b405c8984815b000403c898308da00040568633130502b600087f712de260c72c8a911d7e25ec4bb883f019e0fe41c1864917ad01e606a80ad00f225ea056c001022e260c06b897f098236ac073888d130a046c05987f680f300044b780ad107e260c06b8ea7098225dc07380790a2e0e0c4c28cc1170202cc53280010fee038c446898312fe362c09689e913d603640628dcf12ed039e000896f1306127424d897712f60fe41c180791981035e0008983096600044c1896f1d4e25dc4c283f917dd03560008da11305033e0718b2113be03160718497080612b40b28163046a05ca056c0011d62260a03cc0011306127424d853f0702127c41f897707220e4c71e8d570a0e134c0018033018a233c03c8b0114aa0edc05640c5844a09d469b8f6c8173000421c89831b8618dc2b88d9d1bd603fc6c240b380023b7c4c140ad998238f457f40a9863605a2051c31b1baa3c4a04dc3011c3d025602a83a28123000448a4089800226ba039c01300c3000404180730fc624fc4d588ab12c609c403040738002020c4d589af00e622ac00083370c6224fc00f89631eca0a2408f89d10bc219f415383450a960b02039c631015201ca041c46d1d3901ee39b802280cf3cdc3b34059800222aa029c00111c5013e23b804f19ba0ecc664404f876e) (q (ReplayFast.packedGroup 6 0x745b740e1813e01e206ec62b1a62027c09140cf819e00242c1862b013e01e4029826f13ca03640488079050e17a2067c583013e02de05781fc81630f54007409f8b0618ac058862b06da18ac00782e306460d0c1b44027826e009a041c13515662ac41d68c9a80cb01940084077871e0042025c383002100ee2c1801e8053067c00d4011802200ec03b804b005221040778e5d0e5901de03b8931016e012c01488410076270424c89890c823d04216898e80ef00ec03b864101f2225c4a8811900ee0b8c04180e8809702dc04f8931007619c467c80cf00960372067c0cf01c2027c49840e1807603760778896819f027c0c18b7300ee24bc171887901d1027e3388cf90106027c0258992816f01dc3fd409f80ee1fec01d864101060a4c03b80291082225c54684c712a230e40fc82d101c1020e01d864119e600ea03bcfc1007500a601d8ebf0c8200464b78083016e00ec00885830206240c4c480291d163b3446985610a8a278403b8715084a005a014c03b00221f8c44b8103120602dc4c482690052020c2c188411a1a171c24c81eb06aa234c03b86ab0d5a00cc67c86731482037404f849b09861fec15b865b1262264c096845b019d027e0088103120609a43f18029010602dc4c488410b8e234c01981eb00ee03c45dc83cb1769020e05b803b00221f8c081862b120600a404182691d7e396404f40b7807600443f18103093a04444208d0d016e18ac25f89030052020c72c846104d225440a187fa816f044468680b7066a004413483550d5a19cc420803b01e6263c74680830ff503ce00887e30076044468680b7066a09a41aa88970d5633e426180f30ff6196c4c941118f0200ea04fc09f024902de0818902802300ec75581110076004405b8d01132102de08880110076254405b8e8b1dca0d8446887f9112a0c6416a8168816f0444008898d00762544420831b016e04c2008c103007623bc4a886331dbe3adc4208d0d1dde050c00881248287040c16a80a3069e24044c586ab02d21a3c34c8549112104460818903132e098408888d28263020c3fc4103858e00ea07cca91024903b65408c4e81d3254409783f4816f047416a8c2c814b0b5c48c409f9082254416a80a3131d00c6056803080eb01747018d391f6e3b1200cc01901d1007e044863102c604c405c8089003e275400980751c3203d406c80fb05a6386407c82e502863d8c0818c5080eb024400980d900ea0b9407d82d304ca00dc06a8e33174501d637780a5016e0be200fc1630262022400f80b901aa2754009800f01220024029826101f638cc5d0401f81b2006c14481630026007c0078333026202e4044843900c201d402c811f01da057421c818b013e082c6ce864f019503b621c80ec82c704c405c8c5d011104c60a380891e2e04c20aec67d068a03ec160413182ba022403c80d906663bbc06a865b0cfa33e41a286ab0262099413580910396014a098c11905aa0ccc771834f01220bb409840e1826e05bc07084da82bb18c404440df80d2037a0acc5911715055e02980890ac2041c3b141518e9a01b20a2c14502a230a40f18c3c82a307740ea8c92828b31d465d81d9186102be00980af01aa022413882df0fc601640b4831900a63a940488145028f1f8c02c414580260cd405780d5011209c416f81690cb6046c176867d068a04c406c40af815e004c0448eed006609c407d8458815f004c0298319011209c416f87e300b20844358868902d2035401d80650a6207a477680fa804f02bc01388268283126c6a24135993a32a41d48ab4825b0ca4112830f044104560198d1c819f101415440ad89021302054c59b0fce1f82040cb5914fe04e4593405f96ae04e4592403380be0a0c13a8033010202a40078ad9015a045430980ce822b02a4019827515b2020400780ad0506284c01d83f9011102b61098215034a068c1ca8016815309d456c80330102017c0548e59098a11840738283015a051406740e7818237941bd8dea819f32dc2e780c31c16273c00b40ad842608540f340a980be02a430680c30c2209d456c80330102173c26a86bf002d02a602f861104ea2b64054860d150d02a602f803304ea2b6430880a90102084c10a80168153183435f8a868067017c0a8827501262b640548a911a7e26f4308860d0066085454340a981520572019c3b9018200cc6b7806c815309d456c809300be02a4056827506b2024c3f1805f04fe097407580cf10d212840d68d3d083a3722067c0ff00260b5c18d834f0d5a19cc78980d6815b09d456c809300be0364054ca91137a184410a860d0b9d020607a805f08c209fc0a8812505b61f8c13a825d025e020407a8e8b15b202b44a98835015221ea056c1510fc604bc040805f04ea09fc7458125019e04bc16d8b49015a06d44328821120e038c73040cf8886046444d40ad969206d423389048103054409287e304ea09fc47b8945110604640da8ad91691017e74e8159022a05640ae815104ea09fc4f3805f015a033c0738119036a2d240288da500d9017e13f827501fe05640a881050182030c007808102ba0ca412e814701d60c6c1a786ab0d5a33e43398f13026a037402c80d7025a05042ed805f1b4e39540ab414784fe05440828063028e03ac06b831b0cd102061948081137605e40f080551bc905760a880b882b3) (ReplayFast.packedGroup 6 0x90c068815a818f013c3248036816b3b94007409d824a003c23680bb006602d4061815f013a3b3400740b5824a003c23680c7016903460f2832f01a5031e00780e7098102d6092800b001e3b7c041846d0176057c02781cd01a202d406340bb801e15cc05d401585be005205dc00b0176020a043c087103a151442440c9801601e2036c06d14f102fe5f08bf7011a2fb2059ce3d0f4e0332052c0a501662f6c0468be6816703740578bd48163024405c88a901a902b66588c9d011e32a2053c7e300b2046406c407f8172006c06b80d901d60b4418f8e8100fd02965f18bd7011e2fc204dcacf013e335204cc0b90c6603e2042cd3d0d6a35fc066407181521f9c052406d97e200445eb401788ca0d72005c071001e01b4320813f0066170475f8a91098a039c00583ef049e02fc14284c708ce158400b89b51aae18ec2ff8a86802f005c4d0407180660a14036800f0c82131c23385c1152213142b089a11b0a05ec1ae8016801714941f583a30016031a036c00f0c822a4414280330ac21a8400786410c76004c7648eab07aa13140738fc1098e049415a810f0bfe296c04c859902ed007e4da8893043e34aa00ac0650cd1003e01d80b100f202c400a80f501b2025c169801500661584083801f0826003c172850b0096328a00ac00f07aa003c03687e300b23864075803300a60c8400a825d00f203647be86ab19f2274403f406d801e02e4042807100f202e400f801504ba03ac16f806c810b00cc029801f0192349407587e3092e038c02c8f9b0ce233e4454807f80260352036c9fb1e25007e0078033007602c406b8b0f012d005600a801e80c30c2c7a2809a8053018401481551d4e36843d34061814e021403f814b02aa053c6ff860908660b942fe806d00c225e441e8b23124d029e04280290296055405680550a5a0e8c269806b0982029c07381b1038d02b60568bf8810b00a40a581551d462ffc2fc8084815b2f940478bd8814f01a426080ad1ed605b405383f080ff00a40a7849f06ae0c0c38a815500fe02b406f402985ce00a2022c433080a37347054029801200a41728e1b001e03940598045171e09b44ea808881cb0b9400d82e5001e386c029819f04d62e3a014c2e513ce386c00780d900a600a4072809080230ed400840e18766004206ec3b10021033e1d78010816f0eb400840af8756004204fc3a90021023e1d38010811b0e94008408b876e0042042c4630251009e01383be80c30d2c030400d801a042a009cd011dda2dcc009806f8076002404b40138122004c777807a802701bc0098d99010a022c029801b03da2dcc3f180ff00de04241a886ab08ca35b4007805901f603640b28a2b1cb5022e0378b7305d204240078eef01120004046819d003201140488801036a3a3c0dc89e71a2231dc05585850e2501be777806e810b09ac13280f680df01bc1728d0116e6025a009cb73002501be680808b16e63bb400085eb010a1884314830100de0c2428c8eed01162dcc0418bba810b340404580891dda021403785d516e6020c0ff8f39011e004204bc0af0171022e0378631070a09640458ade810b2dcc68080131a0202140448b7300de06642328009020235b4041809110020362037ceed00dd023e00e81050a6231ca037c08f0c622dcc0418097013e17540ff808f00de34043188b73016e3a3c26c40b781121424000810518de31d42ca8c72813f025c0378d01011e18c40448b73010600040828f24812f1f8c037808f0c6217542f5860d012e18a4184830109fe065c29e830c812f18343008d010fc618c42ea8b730bd62bc40ff850109fa140c0418001083e16b408283d9020e31d2037cd01011e18c40448b730bd611940048101012e163404181cf086e01ba04bce2908ca17542f586190bb210ac0ff8197012e00da047c5d50bd60e1412c8309060207fc27f82bc81170a942b4408380660a1a03dc015011101d62818a2280db01ec5aa405180a20542027c1610266049201ac04f006a023a002c005001a01b2027cab7011501060418010806f013c0084035827604f452e402b802e26840158bbf17e61684600402b805616542cb8bb880572f6c5de8bf10b3a30ea00ec58300023a940934015813e01e40a385830c56027c00a80d9070a035408f801d019e0b2c3f1805304de0c6401b816903fa0b9400780f30056052c03a81cd03562a2200ec5830c5600cc04f8015070a033c00e81fd05ca01cc5d6830b0c4d00763158033002a0e143f18137025e045c00e802b8056167c0ac402b96e2162c5b6401d8c56005401a80ce802b033c2c1809f003a00ac00a80b6805718ac2c1809f003a036477a80010056159c06787e3050e01e402c80af01f60244029816503fa28ac0f6831905ca1a8c00d401d81e2037400e809f0b06033c3f180d905d2038401080d504e2016408f804101e7006c726805302ae067c700814916c103c604f858301e2033a00ec0cf003a160c04f80f185ca02da06ec09f0b0618ac01982dc803b0074067809f05d218ac00780dd01aa3bd471980fb01df311c074c53100210076067809f05d2160c00780d901ba1f8c21c80e10042016408f801d0b262db400481491c02041a00ec0d90b061f8c06e80e100b2047c00d80cf013e0ba421c8021001e0024029819f003a38040a48e4f16c1007600d856102ae))) (q (ReplayFast.packedGroup 6 0xd46ab40178002005c5638acd015e2b5a00bc017011602dc66d401799d2033c669401397d2000653f800101c22fca000ca110026006c00083b9004a10c471c803a8027005c0098cc500d201946678db317060074092813d0c26013a00bc01300ca284401e802f00e219246ab8ce9010e017c00b402f94220d7405d802f091a1074676403d8d7e00f429680bb022500f6241801300ca0e7c01e8d55007e109400b8d57168a04e45c4403d942233b46ab803d00cd004e0328ac115ae14040098391072a00bc0018d4f007e010a009c50114220ee4009806f0072352420e8f31008e16ac140406580ca2b0400d80910896024c2128081002d024e0488445142201ba048c52f1422024429686bf022501965ee80650116337c50880170126111403740939422005c048c4310077004c03780391a92135c26984e10821005e092803b002d005602a8014811f1f340478836810b2d4c0428b50811f047408c880e8113012c43d4085811a2d3a03fcbc9179a03745e2405b801637fc02d80ca80f7268402589a680030284000401f803e0002039c893000101c60a0800080df373c0004061827e000202eceaf0001016675f800080a72a4400040479c1a0002022c7150001010e2608000807f116c000403b88d2000201ac467000100ce2308000805f126c000402b8c820002012c49d00010076236800080373a740004019802a015400c401580023a9c00a8d3f003202f421040198002127469e80bd1b1d0056000849d001600546c780bd008e10c4042401580aa0e1c0868430802726f4000400d87ba00aa004c4c50001001e03880a88003001c00586f9000204dc00d40078076002408382c3000d00260038001026e00ec3f182c31a6237442b08013056a17dc08b8b86800f001c03c809100760224029826300f6002c31a8bc2800f001c0098053000204dc01d807b01121f8c02c827b0161001e0008137007601ec04487e300a63bb408b8147014612b406a4001817200040128009001a001c01d80890016041c2b0803301d2324a006c0011a4a049417383271da600ec6928009020e0032000c0130172002c1cb803f00020b9c02140018012001c01d800b002a00040398b0f01f6006469381b913ce06dc2698003035e3524047801d01390066003803b0112002c077401580160e5a006c0070076002c00681b9036e134c0558003035e0512006c0070076022400584d9152a391c0748c671926072465d4007802a001c0058241067e157c09080070a4206f402e8e27003200ec03d800d017200bc0538b5e805f18343078034803b076c5c74019800e148400a801905ce183406d4019802a002c73d4015800e0904009803e800f0074003823f07aa00ba003c03b005e011400a860f000d00560228019005e0c9400e803b0016045403080150126273a022c02f0016048417180fd06d900be0378018803700ec04b40198016006c06180c7003a392400580c3171e00ec03d801b089e026c05a8c7d1cf6182430982e3018201fc00c8045005e03b2061c03b011209b4029401b8036075400e8e4903922e3200dc01d1c92002c5c782cb016a00ec03d81c3189e1804625829900360c8c7cc8364813702d400e8e490076002c69281070ac2030c165836d088218042fa8f991816026c5c78c4905720062061c03b016a34942b08107003a392403d80c30192183c63581c11881032661881c118ad030e01d807b0016325c3078c74816b0074724800b007600cc5c7807b01860b2c0e18c4f0c1a02d2061c03b0066002c06180c78c1e2eca061c03b00f6030a01fc03b00f602243f1805900f2036406a84ad023e3a940518052803b00ec03d8153001600fc7c6808904ce002c00e80c70e120242063ce4d1ab6024200ec03b003a0222061c00b178503063f1800b022e07ca05dcd4f0006382205acc7103863112014c40305450086014802081470cdc13d8186813f002c1b6407185be01c2047caa3154a023c555409d98da2a840678c72813707240ea8c1e8133002c0664033824e0222007c00f1901008604d8cc6802b0c04732400f954e027c642400b801e3aac0078eb1019202640198c1d0042002c0098015134502660058013109d021e04580691aae33b2041ca7501ba29f2008c0110106038406e8ab88023327455a80111961020e558808b1941017e5f8805f016e112c5f3407581c22f6a005c0c90016008405d8033001e097403a8eab0c7a020c451808701320b7c051409986622c22043c8130107307416f816880eb003c75b800a806f00dc56940318c260602005c00f0c662a4406480330ac201d421c80bb004204dc09780310016046c12e8b591f5219ec3398c1d010e05a478982d512b500de05b8cd88017002c01b80759d62003a01bc0bb1025002e06480210066002c78580bb0062005445140319d56003a010c00f004211b404c4021801e3a9c01040298052023405b8ac280532b240708cbe8043003c092846d001e3b340108031001e0494014860f098d00a6007800b1dbe020c0148df7006e38f450d40218062049400582e5004201e2027c04f196501ae53f8bdd013e2fa2034c0e11995013e55d80e1194500c6092809d016a00cc0078edf0016020c2368df700d2057c02780c7006201d465b4069801e04ac00580330182030c035806903ea1c440b684e90496) (q (ReplayFast.packedGroup 5 0x1dc6a18008800f00040028613006a0e240524001801a00143098001006a001c3d380a4801b0004002861300ee00d40038e3d01310006008800f000a18443098033003a00d4006800106ba004c01d821700990006000806100da01cc2cc89a100163ecc02c807b135a269c42988ad14060312006c00b070e01540068d3b001202f46f5401389d600e2008c0050c22184c019803500222fdc60380dd01162f841c38a8480230014308861317ee301c0578bec801f00740928007804a00143088008800b0014003860d00a5001e0198043000e01dc2968005006a2a1c54a8a9b0772007a003c005008600cc00c4005808600ac00e8035024a00140098007001e004422480551b8a01fc09d8b1d00460aec16f857a8023004409e808314f1004e0028db30059001e003800f8066016c0024007800a00cc003852d001e2ddc06e8b7a801f003c5c281d116d1003e06e8b56800f010c5a740058026010c04280270c1a17ec00e8125008600cc01a802f008a001400780210016001c0318029011e00c479d8dc480630c6c01f803102762d0c1a68b328063314433482bf12b100a6021860d0066001c00e803518563784018820d05be011a010c0350236228c0148812801f004c6d540058066001401a89a30096266a002c01d024a00d408d811d000a02244514005804e010c306802f000a001e0208021069a003a002c027003a01142fd8607002600ac01a8005031e3c9c0118309087600f40038bc6808b009c3068058807f329409d8b40805f004c6d5801d024a00ac162802b006625fa013c0430149004e024803300fa002c024801d024a010c0158035007e004c306870d005e00c40228047004e0ab45e38371157e02345e4404796722cd40468b36807f002c024803f1772010c015801d006a0294590860d0e1a00bc05f8031008a011a01fc049008600ac00e8035014a00fc306870d005e02fc0188045069a009c58f808d163900be3068061005d012602180770c1a0084020802b001e0d3403c4047869a009a021c00b006a02cc012805c805700ac04f403989be0d740248db7088e00941f3402d805a377401a80990072352426b84471c7a002c065805709ee01ba016c02d00ee112c0058fb3008500b6005814d0cc600b41eb814d00a2112c0524043803a04ba01bc06d011601d2009c0370159003e0058013001d00fe0058bb9176e02345da4037806e023406e8cac807b0abc15883291c9100de65080af193500be05e83ee802f34ec2df4013802602340708aa480272a8c05b8c7e8003004c00080b717e500060008017159a00dc017860d15b500be3158053000201ac00b8acd006e) (ReplayFast.packedGroup 2 0x3600040198043000a184c3088003001a002c02a8016800700143098026800300143098033006a000400380031d320024006c06d006e020a004c095002a17ba001c033000a184400183a300a617ba003c001000a18443098035000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23315 : (runProg 6 (evenMask 217) (s23315,get4 s23315 0) p23315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h80 h84 h91 h100 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s23315 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5042,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R Z6310 u16 16) u80 80),Z1114,Z1114⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z7474 u16 16) u80 80),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u72 Z276 72),(R (R (R Z5256 u62 62) u91 91) u126 126),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1242,(R (R Z6790 u16 16) u80 80),Z1242,Z1242⟩,⟨(R u109 Z2314 109),(R Z7644 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3465⟩,⟨⟨Z501,(R Z5544 u100 100),Z501,Z501⟩,⟨(R u93 Z1484 93),(R Z7016 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2551 113),Z3829⟩,⟨⟨Z722,Z5743,Z722,Z722⟩,⟨Z1712,(R Z7355 u44 44),Z1712,Z1712⟩,(R u127 (R u103 Z2833 103) 127),(R Z4488 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5106,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1142,Z6362,Z1142,Z1142⟩,⟨Z2172,Z7500,Z2172,Z2172⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z314,Z5294,Z314,Z314⟩,⟨Z1335,Z6818,Z1335,Z1335⟩,⟨(R u109 Z2360 109),Z7691,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3589⟩,⟨⟨Z539,(R Z5598 u100 100),Z539,Z539⟩,⟨(R u29 Z1508 29),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2605 113),Z4078⟩,⟨⟨Z908,(R (R Z5812 u62 62) u126 126),Z908,Z908⟩,⟨(R u103 Z1809 103),(R (R Z7411 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2859,(R (R (R Z4582 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5155 u62 62) u100 100) u126 126),Z87,Z87⟩,⟨Z1175,Z6474,Z1175,Z1175⟩,⟨(R Z2212 u44 44),Z7560,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u72 Z385 72),(R (R Z5441 u62 62) u126 126),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1381,Z6843,Z1381,Z1381⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R Z7741 u44 44) u104 104),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3642⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5648 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1582 93),Z7255,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2731 u125 125),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R u20 Z990 20),Z6006,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7432 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2892 u104 104),(R (R Z4703 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5220 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,Z6763,Z1203,Z1203⟩,⟨(R u124 Z2274 124),(R (R Z7605 u44 44) u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3384⟩,⟨⟨Z471,Z5499,Z471,Z471⟩,⟨Z1451,(R (R Z6934 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u113 Z2513 113),(R (R Z7799 u44 44) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3735⟩,⟨⟨(R Z617 u80 80),(R Z5698 u91 91),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1647,Z7308,Z1647,Z1647⟩,(R Z2784 u126 126),(R Z4376 u91 91)⟩,⟨⟨(R u20 Z1006 20),Z6178,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1975,(R (R Z7452 u16 16) u80 80),Z1975,Z1975⟩,Z2999,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5052 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,(R (R (R Z6319 u16 16) u80 80) u104 104),Z1119,Z1119⟩,⟨(R u109 Z2116 109),(R (R Z7479 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u72 Z284 72),Z5263,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1255 29),Z6794,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2324 109),(R (R Z7660 u44 44) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3512⟩,⟨⟨Z505,(R (R Z5557 u62 62) u126 126),Z505,Z505⟩,⟨(R u93 Z1489 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2555 113),Z3847⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5759 u62 62) u100 100) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1736,Z7383,Z1736,Z1736⟩,Z2844,(R (R (R Z4507 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5118,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,Z6402,Z1146,Z1146⟩,⟨Z2181,Z7507,Z2181,Z2181⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u72 Z331 72),Z5303,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1353,(R Z6822 u44 44),Z1353,Z1353⟩,⟨(R u45 Z2383 45),(R Z7697 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3613⟩,⟨⟨Z547,Z5603,Z547,Z547⟩,⟨(R u93 Z1531 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2615 113),Z4108⟩,⟨⟨Z929,Z5853,Z929,Z929⟩,⟨Z1822,(R (R Z7417 u16 16) u80 80),Z1822,Z1822⟩,Z2870,Z4608⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5163 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,Z6546,Z1181,Z1181⟩,⟨Z2223,Z7573,Z2223,Z2223⟩,Z3320⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z5457,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1385,Z6855,Z1385,Z1385⟩,⟨(R u49 Z2490 49),(R Z7748 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3689⟩,⟨⟨Z594,(R Z5657 u91 91),Z594,Z594⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7294 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R Z2758 u62 62),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨(R u20 Z994 20),Z6050,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1936,(R (R (R Z7436 u16 16) u80 80) u104 104),Z1936,Z1936⟩,(R u113 Z2939 113),(R (R Z4716 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5230,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1210,Z6774,Z1210,Z1210⟩,⟨Z2281,Z7622,Z2281,Z2281⟩,Z3433⟩,⟨⟨Z478,Z5516,Z478,Z478⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R Z6940 u16 16) u80 80),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u113 Z2517 113),(R Z7803 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3759⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5710 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1655 u80 80),(R Z7324 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u127 Z2815 127),(R (R Z4413 u62 62) u126 126)⟩,⟨⟨(R u20 Z1014 20),(R Z6206 u44 44),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u103 Z2019 103),(R (R Z7456 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u127 (R u124 Z3030 124) 127),(R (R Z4992 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5069,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1132,(R (R Z6330 u16 16) u80 80),Z1132,Z1132⟩,⟨Z2133,(R (R Z7485 u16 16) u80 80),Z2133,Z2133⟩,(R u124 Z3097 124)⟩,⟨⟨(R u72 Z288 72),(R Z5270 u100 100),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1304 u91 91),Z6801,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2330 45),(R Z7672 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3538⟩,⟨⟨Z509,(R (R Z5575 u62 62) u126 126),Z509,Z509⟩,⟨(R u93 Z1494 93),(R (R Z7173 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2575,Z3866⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5775 u100 100),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1759 u100 100),(R (R Z7400 u16 16) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2849,Z4526⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5125 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,(R Z6418 u104 104),Z1155,Z1155⟩,⟨Z2185,Z7517,Z2185,Z2185⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z5422,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1357,Z6829,Z1357,Z1357⟩,⟨Z2443,(R Z7706 u104 104),Z2443,Z2443⟩,Z3617⟩,⟨⟨(R Z562 u91 91),(R (R (R Z5615 u62 62) u100 100) u126 126),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1553,Z7227,Z1553,Z1553⟩,(R u20 Z2647 20),Z4134⟩,⟨⟨(R Z933 u84 84),Z5954,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1830,(R (R Z7422 u16 16) u80 80),Z1830,Z1830⟩,Z2877,Z4660⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5185 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1195,(R Z6630 u44 44),Z1195,Z1195⟩,⟨(R Z2236 u111 111),Z7578,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3333⟩,⟨⟨(R u65 Z434 65),(R Z5469 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,(R Z6863 u44 44),Z1416,Z1416⟩,⟨(R u49 Z2498 49),(R (R Z7769 u44 44) u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3708⟩,⟨⟨Z606,(R (R (R (R Z5670 u62 62) u91 91) u100 100) u126 126),Z606,Z606⟩,⟨Z1628,(R (R Z7298 u16 16) u80 80),Z1628,Z1628⟩,Z2770,Z4317⟩,⟨⟨(R u20 Z998 20),(R Z6074 u44 44),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1945,(R (R Z7442 u16 16) u80 80),Z1945,Z1945⟩,(R (R Z2972 u60 60) u62 62),Z4932⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5238,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1219 20),(R (R Z6781 u16 16) u80 80),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u45 Z2297 45),(R Z7636 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3451⟩,⟨⟨Z489,(R Z5527 u91 91),Z489,Z489⟩,⟨(R u29 Z1471 29),Z6947,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2525 49),(R Z7823 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3763⟩,⟨⟨(R Z692 u16 16),Z5718,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7339,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 (R u103 Z2821 103) 127),Z4426⟩,⟨⟨(R u93 Z1076 93),Z6246,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R u124 Z3080 124),Z5005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5093,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1136,(R (R Z6347 u16 16) u80 80),Z1136,Z1136⟩,⟨(R Z2158 u44 44),Z7490,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u124 Z3102 124)⟩,⟨⟨Z292,Z5278,Z292,Z292⟩,⟨Z1322,(R Z6811 u44 44),Z1322,Z1322⟩,⟨(R u45 Z2338 45),Z7687,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3572⟩,⟨⟨Z518,(R Z5587 u91 91),Z518,Z518⟩,⟨(R u29 Z1502 29),Z7187,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2587 49),Z3891⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5800 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,(R (R Z7406 u16 16) u80 80),Z1763,Z1763⟩,Z2854,(R (R Z4547 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5136 u62 62) u91 91) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1170,Z6454,Z1170,Z1170⟩,⟨Z2189,(R Z7546 u44 44),Z2189,Z2189⟩,(R u127 Z3299 127)⟩,⟨⟨(R u103 Z345 103),Z5432,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1369,Z6833,Z1369,Z1369⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z7717 u44 44),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3632⟩,⟨⟨Z567,Z5632,Z567,Z567⟩,⟨(R u29 Z1564 29),(R Z7240 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2682 49),Z4154⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z5982,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z2887 u104 104),(R (R Z4686 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5211,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,Z6750,Z1199,Z1199⟩,⟨(R Z2241 u111 111),Z7587,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3352⟩,⟨⟨(R u65 Z447 65),(R (R Z5479 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1424 20),Z6873,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u113 Z2509 113),(R Z7777 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩,⟨⟨(R Z613 u80 80),(R Z5687 u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1632 u16 16),(R (R Z7302 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z2779,Z4336⟩,⟨⟨(R u20 Z1002 20),(R Z6142 u44 44),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1971 u104 104),(R (R (R Z7446 u16 16) u44 44) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u124 Z2987 124),Z4962⟩⟩,⟨⟨⟨Z267,(R (R Z5248 u91 91) u100 100),Z267,Z267⟩,⟨(R u72 Z1235 72),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u45 Z2304 45),Z7640,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3460⟩,⟨⟨Z497,Z5535,Z497,Z497⟩,⟨(R u29 Z1475 29),(R Z6984 u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2530 49),Z3814⟩,⟨⟨(R Z718 u80 80),Z5732,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7346 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2828 127),(R (R Z4462 u62 62) u126 126)⟩,⟨⟨Z1095,(R (R Z6294 u16 16) u80 80),Z1095,Z1095⟩,⟨Z2042,(R (R (R Z7468 u16 16) u44 44) u80 80),Z2042,Z2042⟩,(R u124 Z3085 124),(R Z5017 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5045 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1116,(R (R Z6311 u16 16) u80 80),Z1116,Z1116⟩,⟨(R u45 Z2084 45),(R (R Z7475 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u72 Z277 72),Z5259,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u72 Z1243 72),(R (R Z6791 u16 16) u80 80),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2315 109),(R Z7645 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3467⟩,⟨⟨Z502,(R (R (R Z5549 u62 62) u100 100) u126 126),Z502,Z502⟩,⟨(R u93 Z1485 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2552 113),Z3830⟩,⟨⟨Z724,(R (R Z5745 u62 62) u126 126),Z724,Z724⟩,⟨Z1723,Z7357,Z1723,Z1723⟩,Z2840,(R Z4492 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5111,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1143,(R Z6374 u44 44),Z1143,Z1143⟩,⟨Z2176,Z7501,Z2176,Z2176⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5296 u62 62) u126 126),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1344,Z6819,Z1344,Z1344⟩,⟨(R u109 Z2362 109),Z7692,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3591⟩,⟨⟨Z542,Z5599,Z542,Z542⟩,⟨(R u93 Z1527 93),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2612 113),Z4080⟩,⟨⟨Z926,(R (R Z5841 u62 62) u126 126),Z926,Z926⟩,⟨(R Z1815 u100 100),(R (R Z7412 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2862,(R (R (R Z4583 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5158,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1178,Z6510,Z1178,Z1178⟩,⟨(R Z2214 u44 44),Z7567,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3310⟩,⟨⟨(R u72 Z391 72),(R Z5447 u91 91),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1382,Z6847,Z1382,Z1382⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7742 u104 104),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3645⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5653 u91 91) u100 100),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7256,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2734,(R (R Z4183 u62 62) u126 126)⟩,⟨⟨(R u20 Z991 20),Z6034,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1924,(R (R Z7433 u16 16) u80 80),Z1924,Z1924⟩,(R u49 Z2895 49),(R (R Z4704 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,Z5224,Z141,Z141⟩,⟨Z1205,(R (R Z6764 u16 16) u80 80),Z1205,Z1205⟩,⟨Z2275,(R Z7612 u44 44),Z2275,Z2275⟩,Z3385⟩,⟨⟨Z472,(R (R Z5501 u62 62) u126 126),Z472,Z472⟩,⟨(R u124 Z1452 124),(R (R Z6935 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2514 113),(R (R Z7800 u44 44) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3737⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5700 u62 62) u91 91) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1650,Z7315,Z1650,Z1650⟩,(R Z2785 u126 126),Z4386⟩,⟨⟨(R u20 Z1007 20),Z6182,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1976 u104 104),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z3021 u60 60) u63 63),Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5060,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1121,Z1121⟩,⟨(R u109 Z2121 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u72 Z285 72),Z5264,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1286 93),Z6795,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2326 109),(R Z7667 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3528⟩,⟨⟨Z506,Z5568,Z506,Z506⟩,⟨(R u93 Z1490 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2556 113),Z3850⟩,⟨⟨Z750,(R Z5768 u100 100),Z750,Z750⟩,⟨Z1755,Z7384,Z1755,Z1755⟩,Z2845,(R (R (R Z4508 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5120,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1147,Z6403,Z1147,Z1147⟩,⟨Z2182,Z7511,Z2182,Z2182⟩,Z3264⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5305 u62 62) u126 126),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1354,Z6823,Z1354,Z1354⟩,⟨(R u45 Z2386 45),(R Z7698 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3614⟩,⟨⟨(R Z559 u91 91),Z5604,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1532 93),Z7202,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2616 113),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R Z930 u84 84),(R (R Z5855 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1824,(R (R Z7418 u16 16) u80 80),Z1824,Z1824⟩,Z2871,(R (R Z4614 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5172,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1183,Z6550,Z1183,Z1183⟩,⟨Z2224,Z7575,Z2224,Z2224⟩,Z3321⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z5459,(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1413,(R (R Z6856 u44 44) u104 104),Z1413,Z1413⟩,⟨(R u49 Z2491 49),(R Z7749 u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3690⟩,⟨⟨Z599,(R Z5658 u91 91),Z599,Z599⟩,⟨Z1606,(R (R Z7295 u16 16) u80 80),Z1606,Z1606⟩,(R Z2760 u62 62),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨(R u20 Z995 20),Z6054,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1937,(R (R (R Z7437 u16 16) u44 44) u80 80),Z1937,Z1937⟩,(R Z2942 u125 125),Z4910⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5231,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u20 Z1212 20),Z6778,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u124 Z2284 124),Z7626,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3434⟩,⟨⟨Z483,Z5517,Z483,Z483⟩,⟨(R u29 Z1468 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2518 113),(R Z7816 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3760⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5711 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1656 u80 80),Z7332,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u103 Z2816 103),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨Z1042,(R Z6207 u44 44),Z1042,Z1042⟩,⟨(R u103 Z2022 103),(R (R Z7459 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u127 (R u124 Z3031 124) 127),(R Z4997 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5071 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,(R (R Z6334 u16 16) u80 80),Z1133,Z1133⟩,⟨Z2136,(R (R Z7486 u16 16) u80 80),Z2136,Z2136⟩,(R u124 Z3098 124)⟩,⟨⟨(R u72 Z289 72),(R Z5271 u100 100),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1307,Z6805,Z1307,Z1307⟩,⟨(R u45 Z2331 45),Z7673,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3540⟩,⟨⟨Z510,Z5577,Z510,Z510⟩,⟨(R u93 Z1496 93),(R Z7180 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2576 49),Z3868⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5777 u62 62) u100 100) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1760 u100 100),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2851,Z4534⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5127 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,Z6426,Z1160,Z1160⟩,⟨Z2186,Z7521,Z2186,Z2186⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u103 Z341 103),Z5426,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1358,Z6830,Z1358,Z1358⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7707 u104 104),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3618⟩,⟨⟨(R Z563 u91 91),Z5618,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1554 29),Z7228,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2649 u60 60),(R Z4144 u91 91)⟩,⟨⟨Z934,(R (R Z5970 u16 16) u80 80),Z934,Z934⟩,⟨Z1831,(R (R Z7423 u16 16) u80 80),Z1831,Z1831⟩,Z2879,(R (R Z4666 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5188 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1196,(R Z6642 u44 44),Z1196,Z1196⟩,⟨(R Z2237 u111 111),(R Z7581 u44 44),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3335⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1418 20),(R Z6864 u44 44),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u113 Z2506 113),(R Z7771 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩,⟨⟨Z607,(R Z5674 u91 91),Z607,Z607⟩,⟨(R Z1629 u16 16),(R (R (R Z7299 u16 16) u80 80) u104 104),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2772,Z4325⟩,⟨⟨(R u20 Z999 20),Z6078,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1956,(R (R Z7443 u16 16) u80 80),Z1956,Z1956⟩,(R u124 Z2975 124),(R (R Z4935 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5243,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1229,(R (R Z6782 u16 16) u80 80),Z1229,Z1229⟩,⟨(R u45 Z2298 45),Z7637,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3452⟩,⟨⟨Z491,(R Z5528 u91 91),Z491,Z491⟩,⟨(R u29 Z1472 29),Z6948,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2527 49),(R Z7826 u44 44),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3764⟩,⟨⟨(R Z693 u16 16),Z5719,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7341,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2822 127),Z4442⟩,⟨⟨(R u93 Z1077 93),(R Z6266 u44 44),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,(R u124 Z3081 124),Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5098,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1137,Z6350,Z1137,Z1137⟩,⟨(R Z2159 u44 44),(R Z7494 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u124 Z3103 124)⟩,⟨⟨Z293,Z5279,Z293,Z293⟩,⟨Z1323,Z6812,Z1323,Z1323⟩,⟨(R u109 Z2356 109),Z7688,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3575⟩,⟨⟨Z519,(R Z5589 u91 91),Z519,Z519⟩,⟨(R u29 Z1503 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2602 113),Z4056⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5805 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R (R Z7407 u16 16) u80 80),Z1765,Z1765⟩,Z2855,(R (R Z4548 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5141,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1171,Z6458,Z1171,Z1171⟩,⟨Z2209,(R Z7551 u44 44),Z2209,Z2209⟩,(R u127 Z3300 127)⟩,⟨⟨(R u103 Z346 103),Z5434,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1370,Z6834,Z1370,Z1370⟩,⟨(R (R Z2461 u16 16) u44 44),Z7718,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3633⟩,⟨⟨Z568,(R (R Z5641 u62 62) u126 126),Z568,Z568⟩,⟨(R u29 Z1565 29),(R Z7241 u44 44),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2708 113),Z4156⟩,⟨⟨(R Z985 u84 84),Z5986,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1905 109),(R (R (R Z7427 u16 16) u44 44) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2889 u104 104),(R (R Z4687 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5215,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,(R Z6756 u104 104),Z1200,Z1200⟩,⟨Z2269,(R Z7589 u104 104),Z2269,Z2269⟩,Z3359⟩,⟨⟨Z455,Z5488,Z455,Z455⟩,⟨Z1425,Z6877,Z1425,Z1425⟩,⟨(R u113 Z2510 113),Z7782,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3722⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5691 u62 62) u91 91) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1641,(R (R Z7304 u16 16) u80 80),Z1641,Z1641⟩,(R Z2781 u126 126),Z4354⟩,⟨⟨(R u20 Z1003 20),Z6146,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1972 u104 104),(R (R Z7447 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u124 Z2988 124),(R (R Z4964 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5249 u91 91),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1236,(R (R (R Z6786 u16 16) u44 44) u80 80),Z1236,Z1236⟩,⟨(R u45 Z2306 45),Z7641,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3462⟩,⟨⟨Z498,Z5537,Z498,Z498⟩,⟨(R u29 Z1476 29),Z6987,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2532 49),Z3816⟩,⟨⟨(R Z719 u80 80),(R (R Z5736 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7347,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u103 Z2829 103),(R (R Z4463 u62 62) u126 126)⟩,⟨⟨Z1107,(R (R Z6298 u16 16) u80 80),Z1107,Z1107⟩,⟨Z2044,(R (R (R Z7469 u16 16) u44 44) u80 80),Z2044,Z2044⟩,(R u124 Z3086 124),(R (R (R Z5019 u62 62) u100 100) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5047,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1117,(R (R Z6314 u16 16) u80 80),Z1117,Z1117⟩,⟨(R u109 Z2110 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3091 124)⟩,⟨⟨Z282,Z5261,Z282,Z282⟩,⟨(R u72 Z1247 72),(R (R Z6792 u16 16) u80 80),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2317 109),(R Z7652 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3495⟩,⟨⟨Z503,Z5552,Z503,Z503⟩,⟨(R u93 Z1486 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2553 113),Z3842⟩,⟨⟨(R Z745 u16 16),(R (R Z5748 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1734,(R Z7371 u104 104),Z1734,Z1734⟩,Z2841,(R Z4498 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5113 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,Z6378,Z1144,Z1144⟩,⟨Z2177,(R Z7505 u44 44),Z2177,Z2177⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R u72 Z328 72),Z5298,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1347,Z6820,Z1347,Z1347⟩,⟨(R u109 Z2364 109),Z7695,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3594⟩,⟨⟨Z543,Z5601,Z543,Z543⟩,⟨(R u93 Z1528 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2613 113),Z4088⟩,⟨⟨Z927,(R (R Z5845 u62 62) u126 126),Z927,Z927⟩,⟨Z1819,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1819,Z1819⟩,Z2865,(R (R (R Z4584 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5159,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1179,(R Z6538 u104 104),Z1179,Z1179⟩,⟨Z2217,(R Z7571 u44 44),Z2217,Z2217⟩,Z3317⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z5449 u91 91),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1383,(R Z6849 u44 44),Z1383,Z1383⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z7743 u104 104),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3651⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5654 u91 91),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1593 93),Z7278,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2750,Z4198⟩,⟨⟨(R u20 Z992 20),(R (R Z6042 u16 16) u80 80),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1925,(R (R Z7434 u16 16) u80 80),Z1925,Z1925⟩,(R u113 Z2921 113),(R (R Z4714 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5226,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1206 20),(R Z6771 u104 104),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u124 Z2278 124),(R Z7617 u44 44),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3415⟩,⟨⟨Z475,(R (R Z5504 u62 62) u126 126),Z475,Z475⟩,⟨(R u124 Z1455 124),(R (R Z6936 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2515 113),(R (R Z7801 u44 44) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5703 u62 62) u91 91) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1653 u80 80),Z7320,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2786 u126 126),Z4400⟩,⟨⟨(R u20 Z1008 20),Z6186,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u103 Z2015 103),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u127 (R u124 Z3026 124) 127),(R (R Z4989 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5062,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1122,(R (R (R Z6323 u16 16) u44 44) u80 80),Z1122,Z1122⟩,⟨(R u109 Z2122 109),(R (R Z7482 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u72 Z286 72),(R (R Z5266 u62 62) u126 126),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1287 93),(R Z6799 u44 44),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7668 u44 44),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3531⟩,⟨⟨Z507,(R (R Z5570 u62 62) u126 126),Z507,Z507⟩,⟨(R u93 Z1491 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2557 113),Z3854⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5770 u100 100),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1756,(R (R Z7398 u16 16) u80 80),Z1756,Z1756⟩,Z2846,(R Z4514 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5121,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z6406,Z1148,Z1148⟩,⟨Z2183,(R Z7515 u44 44),Z2183,Z2183⟩,Z3284⟩,⟨⟨(R u72 Z334 72),(R (R Z5308 u62 62) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1355,Z6824,Z1355,Z1355⟩,⟨(R u45 Z2395 45),Z7699,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3615⟩,⟨⟨Z560,(R (R Z5606 u62 62) u126 126),Z560,Z560⟩,⟨(R u93 Z1534 93),Z7203,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2617 113),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨(R Z931 u84 84),(R (R Z5858 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1825,(R (R Z7419 u16 16) u80 80),Z1825,Z1825⟩,Z2873,(R (R Z4615 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5176 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,Z6578,Z1190,Z1190⟩,⟨Z2229,Z7576,Z2229,Z2229⟩,Z3323⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z5460,(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1414,(R Z6858 u104 104),Z1414,Z1414⟩,⟨(R u49 Z2492 49),(R Z7752 u44 44),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3694⟩,⟨⟨Z600,(R (R (R Z5661 u62 62) u91 91) u126 126),Z600,Z600⟩,⟨Z1624,(R (R Z7296 u16 16) u80 80),Z1624,Z1624⟩,Z2763,(R (R Z4248 u62 62) u126 126)⟩,⟨⟨(R u20 Z996 20),Z6062,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1940,(R (R Z7438 u16 16) u80 80),Z1940,Z1940⟩,Z2946,Z4915⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5233 u62 62) u126 126),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z1214 20),(R (R Z6779 u16 16) u80 80),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u124 Z2287 124),Z7634,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3437⟩,⟨⟨Z486,(R (R Z5519 u62 62) u126 126),Z486,Z486⟩,⟨(R u29 Z1469 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2519 113),(R Z7818 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3761⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5713 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1657 u80 80),Z7337,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u127 Z2818 127),(R (R Z4415 u62 62) u126 126)⟩,⟨⟨(R u29 Z1044 29),Z6210,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R Z7460 u16 16) u80 80),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,(R u124 Z3033 124),(R (R (R Z5000 u62 62) u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5088,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R (R Z6338 u16 16) u80 80),Z1134,Z1134⟩,⟨Z2156,(R (R Z7488 u16 16) u80 80),Z2156,Z2156⟩,(R u124 Z3100 124)⟩,⟨⟨Z290,(R Z5273 u100 100),Z290,Z290⟩,⟨Z1315,Z6806,Z1315,Z1315⟩,⟨(R u45 Z2333 45),Z7677,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3564⟩,⟨⟨Z511,(R (R Z5579 u62 62) u126 126),Z511,Z511⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7181 u44 44),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2578 49),Z3875⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5781 u62 62) u100 100) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1761 u100 100),(R (R (R Z7404 u16 16) u44 44) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2852,Z4538⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5129 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z6430,Z1167,Z1167⟩,⟨Z2187,(R Z7524 u44 44),Z2187,Z2187⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u103 Z342 103),Z5427,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1359,(R Z6831 u104 104),Z1359,Z1359⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z7711 u104 104),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3619⟩,⟨⟨(R Z564 u91 91),Z5621,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1555 29),Z7238,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u124 Z2665 124),Z4146⟩,⟨⟨(R u20 Z941 20),Z5974,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1834,(R (R Z7424 u16 16) u80 80),Z1834,Z1834⟩,Z2881,(R (R Z4667 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5208,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1197,(R Z6724 u44 44),Z1197,Z1197⟩,⟨(R Z2238 u111 111),Z7582,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3339⟩,⟨⟨(R u65 Z441 65),Z5474,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,(R Z6868 u44 44),Z1419,Z1419⟩,⟨(R u113 Z2507 113),(R Z7775 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩,⟨⟨Z611,(R Z5676 u91 91),Z611,Z611⟩,⟨(R Z1630 u16 16),(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,Z2773,Z4326⟩,⟨⟨(R u20 Z1000 20),Z6082,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1967,(R (R Z7444 u16 16) u80 80),Z1967,Z1967⟩,(R u124 Z2976 124),Z4955⟩⟩,⟨⟨⟨Z244,(R (R Z5245 u62 62) u126 126),Z244,Z244⟩,⟨(R u72 Z1230 72),(R (R Z6783 u16 16) u80 80),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u45 Z2299 45),Z7638,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3454⟩,⟨⟨Z492,(R (R (R Z5530 u62 62) u91 91) u126 126),Z492,Z492⟩,⟨(R u29 Z1473 29),Z6959,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2528 49),Z3794⟩,⟨⟨(R Z694 u16 16),Z5721,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7342,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u103 Z2823 103),Z4448⟩,⟨⟨(R u93 Z1082 93),Z6270,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u124 Z3083 124),Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5100 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1138,Z6354,Z1138,Z1138⟩,⟨Z2164,Z7495,Z2164,Z2164⟩,(R u124 Z3104 124)⟩,⟨⟨Z298,Z5281,Z298,Z298⟩,⟨Z1327,Z6813,Z1327,Z1327⟩,⟨(R u109 Z2357 109),(R Z7689 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3577⟩,⟨⟨Z522,(R Z5593 u91 91),Z522,Z522⟩,⟨(R u29 Z1505 29),(R (R Z7192 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2603 113),(R Z4074 u91 91)⟩,⟨⟨Z883,Z5807,Z883,Z883⟩,⟨(R Z1788 u39 39),(R (R Z7409 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2856,(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5142,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1172,(R Z6466 u44 44),Z1172,Z1172⟩,⟨(R Z2210 u44 44),Z7552,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u72 Z380 72),Z5436,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1374,Z6838,Z1374,Z1374⟩,⟨Z2473,(R Z7734 u44 44),Z2473,Z2473⟩,Z3637⟩,⟨⟨Z573,Z5643,Z573,Z573⟩,⟨(R u29 Z1567 29),Z7243,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2713 113),Z4164⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5990,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u109 Z1906 109),(R (R Z7428 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2890 u104 104),(R (R Z4688 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5216,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1201,(R Z6757 u44 44),Z1201,Z1201⟩,⟨(R u124 Z2271 124),(R Z7590 u44 44),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3372⟩,⟨⟨Z459,(R (R Z5492 u62 62) u126 126),Z459,Z459⟩,⟨(R u20 Z1427 20),(R (R Z6932 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u113 Z2511 113),(R (R Z7797 u44 44) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3724⟩,⟨⟨Z615,(R Z5693 u91 91),Z615,Z615⟩,⟨Z1643,(R (R Z7305 u16 16) u80 80),Z1643,Z1643⟩,(R Z2782 u126 126),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨(R u20 Z1004 20),(R (R Z6174 u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1973 u104 104),(R (R Z7448 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2992,(R (R Z4977 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5253 u91 91),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u72 Z1237 72),(R (R Z6787 u16 16) u80 80),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u45 Z2309 45),Z7642,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3463⟩,⟨⟨Z499,Z5538,Z499,Z499⟩,⟨(R u29 Z1477 29),Z6991,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2549 113),Z3817⟩,⟨⟨(R Z720 u80 80),Z5739,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7348,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 (R u103 Z2830 103) 127),(R (R Z4464 u62 62) u126 126)⟩,⟨⟨Z1108,(R (R Z6302 u16 16) u80 80),Z1108,Z1108⟩,⟨Z2047,(R (R (R Z7472 u16 16) u44 44) u80 80),Z2047,Z2047⟩,(R u124 Z3087 124),(R (R Z5027 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5049 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1118,Z1118⟩,⟨(R u109 Z2115 109),(R (R Z7478 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3092 124)⟩,⟨⟨Z283,Z5262,Z283,Z283⟩,⟨(R Z1249 u84 84),Z6793,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2322 109),(R Z7653 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩,⟨⟨Z504,Z5553,Z504,Z504⟩,⟨(R u93 Z1487 93),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2554 113),Z3845⟩,⟨⟨(R Z747 u16 16),(R Z5755 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1735,(R Z7378 u44 44),Z1735,Z1735⟩,Z2842,(R (R (R Z4506 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5116,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,Z6382,Z1145,Z1145⟩,⟨Z2180,Z7506,Z2180,Z2180⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5301 u62 62) u126 126),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1348,(R Z6821 u104 104),Z1348,Z1348⟩,⟨(R Z2381 u126 126),Z7696,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3595⟩,⟨⟨Z545,Z5602,Z545,Z545⟩,⟨(R u93 Z1529 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2614 113),Z4100⟩,⟨⟨Z928,(R (R Z5848 u62 62) u126 126),Z928,Z928⟩,⟨Z1821,(R (R (R Z7416 u16 16) u44 44) u80 80),Z1821,Z1821⟩,Z2867,Z4596⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5161,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1180,(R Z6542 u44 44),Z1180,Z1180⟩,⟨Z2219,Z7572,Z2219,Z2219⟩,Z3319⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R Z5452 u62 62) u91 91) u126 126),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1384,Z6851,Z1384,Z1384⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z7747 u104 104),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3672⟩,⟨⟨Z593,(R Z5656 u91 91),Z593,Z593⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7293 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,Z2757,Z4232⟩,⟨⟨(R u20 Z993 20),Z6046,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1928,(R (R Z7435 u16 16) u80 80),Z1928,Z1928⟩,(R u113 Z2934 113),(R (R Z4715 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5229,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u20 Z1208 20),(R Z6772 u44 44),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u124 Z2280 124),Z7618,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3417⟩,⟨⟨Z477,Z5510,Z477,Z477⟩,⟨(R u124 Z1458 124),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2516 113),(R (R Z7802 u44 44) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5708 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1654,Z7321,Z1654,Z1654⟩,Z2787,Z4406⟩,⟨⟨(R u20 Z1009 20),(R Z6202 u104 104),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z2016 103),(R (R Z7455 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z3028 124),(R Z4991 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5067,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1124,(R (R Z6326 u16 16) u80 80),Z1124,Z1124⟩,⟨(R u109 Z2128 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u72 Z287 72),(R Z5268 u100 100),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1299 93),Z6800,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2329,(R Z7669 u44 44),Z2329,Z2329⟩,Z3536⟩,⟨⟨Z508,Z5572,Z508,Z508⟩,⟨(R u93 Z1493 93),(R (R Z7081 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2558 113),Z3861⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (R Z5772 u62 62) u100 100) u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1757,(R (R Z7399 u16 16) u80 80),Z1757,Z1757⟩,Z2847,Z4518⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5123,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1149,Z6410,Z1149,Z1149⟩,⟨Z2184,Z7516,Z2184,Z2184⟩,(R (R (R Z3285 u60 60) u62 62) u63 63)⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z5420,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1356,Z6828,Z1356,Z1356⟩,⟨Z2435,(R (R Z7705 u44 44) u104 104),Z2435,Z2435⟩,Z3616⟩,⟨⟨(R Z561 u91 91),(R Z5611 u100 100),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R Z1552 u126 126),Z7226,(R Z1552 u126 126),(R Z1552 u126 126)⟩,Z2628,(R (R Z4116 u62 62) u126 126)⟩,⟨⟨(R Z932 u84 84),(R (R Z5864 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1828,(R (R Z7421 u16 16) u80 80),Z1828,Z1828⟩,Z2875,(R (R Z4616 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5181 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R Z6610 u104 104),Z1193,Z1193⟩,⟨Z2235,Z7577,Z2235,Z2235⟩,Z3328⟩,⟨⟨(R u1 Z408 1),(R (R Z5462 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1415 20),(R Z6862 u104 104),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u49 Z2494 49),Z7754,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3707⟩,⟨⟨Z605,(R (R Z5666 u91 91) u100 100),Z605,Z605⟩,⟨(R Z1627 u16 16),(R (R Z7297 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2764,Z4314⟩,⟨⟨(R u20 Z997 20),(R Z6070 u104 104),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1943,(R (R Z7439 u16 16) u80 80),Z1943,Z1943⟩,(R (R Z2969 u60 60) u62 62),(R (R Z4919 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5236,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1216,(R (R Z6780 u16 16) u80 80),Z1216,Z1216⟩,⟨(R Z2290 u100 100),(R Z7635 u104 104),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3439⟩,⟨⟨Z488,(R (R Z5522 u91 91) u100 100),Z488,Z488⟩,⟨(R u29 Z1470 29),(R (R Z6945 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2521 113),(R Z7819 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3762⟩,⟨⟨Z671,(R (R (R Z5715 u62 62) u100 100) u126 126),Z671,Z671⟩,⟨(R Z1658 u80 80),Z7338,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u103 Z2819 103),(R Z4422 u91 91)⟩,⟨⟨(R u93 Z1070 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u104 104),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R u124 Z3079 124),Z5003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5089,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R (R Z6342 u16 16) u80 80),Z1135,Z1135⟩,⟨(R Z2157 u44 44),Z7489,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u124 Z3101 124)⟩,⟨⟨Z291,(R (R (R Z5275 u62 62) u100 100) u126 126),Z291,Z291⟩,⟨Z1316,Z6807,Z1316,Z1316⟩,⟨(R u45 Z2336 45),Z7681,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3566⟩,⟨⟨Z512,(R (R Z5582 u62 62) u126 126),Z512,Z512⟩,⟨(R u29 Z1501 29),Z7183,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2579 49),Z3881⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5784 u62 62) u100 100) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1762 u100 100),(R (R Z7405 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2853,(R (R Z4546 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5132 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1169,Z6450,Z1169,Z1169⟩,⟨Z2188,(R Z7532 u44 44),Z2188,Z2188⟩,(R u127 Z3298 127)⟩,⟨⟨(R u103 Z344 103),(R (R Z5429 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1368,(R Z6832 u44 44),Z1368,Z1368⟩,⟨(R Z2459 u16 16),(R Z7713 u44 44),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3620⟩,⟨⟨Z565,(R (R Z5623 u62 62) u126 126),Z565,Z565⟩,⟨(R u29 Z1556 29),Z7239,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2677 u84 84) u100 100),(R Z4152 u100 100)⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5978,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1837,(R (R Z7425 u16 16) u80 80),Z1837,Z1837⟩,Z2884,(R (R Z4668 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5209,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1198,(R (R Z6749 u16 16) u80 80),Z1198,Z1198⟩,⟨(R Z2240 u111 111),Z7583,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3351⟩,⟨⟨(R u65 Z446 65),Z5477,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1421 20),Z6869,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u113 Z2508 113),(R Z7776 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3718⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5678 u62 62) u91 91) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1631 u16 16),(R (R Z7301 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2776,Z4334⟩,⟨⟨(R u20 Z1001 20),Z6090,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1970,(R (R (R Z7445 u16 16) u80 80) u104 104),Z1970,Z1970⟩,(R u124 Z2986 124),Z4957⟩⟩,⟨⟨⟨Z247,(R Z5247 u91 91),Z247,Z247⟩,⟨Z1231,(R (R Z6784 u16 16) u80 80),Z1231,Z1231⟩,⟨(R u45 Z2300 45),Z7639,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3455⟩,⟨⟨Z496,Z5533,Z496,Z496⟩,⟨(R u29 Z1474 29),Z6971,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2529 49),Z3813⟩,⟨⟨(R Z695 u16 16),(R (R Z5723 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7345 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 (R u103 Z2827 103) 127),Z4454⟩,⟨⟨Z1091,Z6291,Z1091,Z1091⟩,⟨Z2041,(R (R (R Z7467 u16 16) u80 80) u104 104),Z2041,Z2041⟩,(R u124 Z3084 124),(R (R Z5010 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5104,Z35,Z35⟩,⟨Z1140,Z6358,Z1140,Z1140⟩,⟨Z2171,Z7496,Z2171,Z2171⟩,(R u127 Z3246 127)⟩,⟨⟨Z300,(R (R Z5283 u62 62) u126 126),Z300,Z300⟩,⟨Z1328,Z6817,Z1328,Z1328⟩,⟨(R u109 Z2359 109),(R Z7690 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3579⟩,⟨⟨Z531,(R (R (R Z5596 u62 62) u91 91) u126 126),Z531,Z531⟩,⟨(R u29 Z1506 29),(R (R Z7193 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2604 113),(R Z4076 u91 91)⟩,⟨⟨(R u20 Z894 20),(R (R Z5809 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u103 Z1808 103),(R (R Z7410 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2858,(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5146 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1173,Z6470,Z1173,Z1173⟩,⟨(R Z2211 u44 44),Z7556,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u72 Z382 72),Z5439,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1380,(R Z6841 u44 44),Z1380,Z1380⟩,⟨(R (R Z2482 u104 104) u111 111),Z7740,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3639⟩,⟨⟨Z579,(R (R Z5645 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1581 93),Z7247,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2720 113),Z4176⟩,⟨⟨(R Z988 u91 91),(R Z6002 u44 44),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7429 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2891 u104 104),(R (R Z4702 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5218,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1202 20),Z6759,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2272,(R Z7598 u44 44),Z2272,Z2272⟩,Z3373⟩,⟨⟨Z466,(R (R Z5497 u62 62) u126 126),Z466,Z466⟩,⟨(R u20 Z1430 20),(R (R Z6933 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u113 Z2512 113),(R (R Z7798 u44 44) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3733⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5696 u62 62) u91 91) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1645,(R (R Z7306 u16 16) u80 80),Z1645,Z1645⟩,Z2783,(R (R Z4364 u62 62) u126 126)⟩,⟨⟨(R u20 Z1005 20),(R (R Z6175 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1974 u104 104),(R (R Z7451 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2997 u126 126),(R Z4979 u91 91)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z5254 u91 91),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u72 Z1241 72),(R (R Z6788 u16 16) u80 80),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u45 Z2312 45),Z7643,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3464⟩,⟨⟨Z500,(R (R Z5540 u62 62) u126 126),Z500,Z500⟩,⟨(R u29 Z1483 29),(R (R Z7009 u44 44) u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2550 113),Z3823⟩,⟨⟨(R Z721 u80 80),(R (R Z5741 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7352,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2831 127),(R Z4470 u91 91)⟩,⟨⟨Z1111,(R (R Z6306 u16 16) u80 80),Z1111,Z1111⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R (R Z7473 u16 16) u44 44) u80 80),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u124 Z3088 124),(R (R Z5040 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23315 ok23315)
